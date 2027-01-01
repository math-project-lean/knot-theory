import P040DG11ActualZeroBall
import P040DG11PositiveBallReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
open scoped Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG07 P040DG03 P040DG06 Coefficient DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y E4)
variable (ec : ∀ p, p ∈ (e p).source) {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)
variable {S : Type} [TopologicalSpace S] [T2Space S] (a b : C(S,Y))

namespace ActualTransverseChart
variable {Y e a b} {p : pairCoincidences Y a b}
variable (C : ActualTransverseChart Y e a b p)

theorem zeroBallDiagram_sourcePointClass (r : ℝ) (hr : 0<r) inside avoid :
    rationalizeSupport 4 {p.val} (C.zeroBallDiagram ec G r hr inside avoid).sourcePointClass =
      (integerToRationalRelativeH ({p.val}ᶜ) 4).hom
        ((PD05.actualPhysicalChartNormalizingIso 4 C.chart p.val C.point_source).inv.hom
          PD04.literalFourClass) := by
  let D := C.zeroBallDiagram ec G r hr inside avoid
  change rationalizeSupport 4 {p.val}
    (supportMap integralSingularCoefficients 4 _ _ D.param
      (pointParamPuncture _ _ D.param D.hits p) (positiveBallClass r hr)) = _
  rw [rationalizeSupport_natural]
  apply (DG01.actual_integral_pair_map_readback D.param
    (pointParamPuncture _ _ D.param D.hits p) 4
    ((literalRelativeHIso 4 _).hom.hom (positiveBallClass r hr))).trans
  apply congrArg (integerToRationalRelativeH ({p.val}ᶜ) 4).hom
  refine positiveBallParam_integral r hr C.chart p.val C.point_source D.param
    (pointParamPuncture _ _ D.param D.hits p) ?_ (ContinuousLinearEquiv.refl ℝ E4) (by
      change 0 < LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4)
      rw [LinearMap.det_id]
      norm_num) ?_
  · intro w
    exact C.chart.map_target (inside w.property).1
  · intro w
    change C.chart (C.chart.symm w) - C.chart p.val = (w:E4)
    rw [C.chart.right_inv (inside w.property).1,C.centered,sub_zero]

end ActualTransverseChart

/-- A derived finite collection. Every geometric, homotopy, and sign field
is proved from the supplied actual charts and the fixed normal box. -/
structure ActualZeroBallFamily
    (C : ∀ p : pairCoincidences Y a b, ActualTransverseChart Y e a b p) where
  finite : (pairCoincidences Y a b).Finite
  radius : pairCoincidences Y a b → ℝ
  radius_pos : ∀ p, 0<radius p
  inside : ∀ p, closedBall (0:E4) (radius p) ⊆
    ((C p).actualRegularCoordinates ec G).chart.target ∩
      ((C p).actualRegularCoordinates ec G).window
  avoids : ∀ p, ∀ v ∈ closedBall (0:E4) (radius p), v≠0 → ∀t:I,
    ((C p).actualRegularCoordinates ec G).derivative v + (t:ℝ) •
      (((C p).actualRegularCoordinates ec G).normal v -
        ((C p).actualRegularCoordinates ec G).derivative v) ≠ 0
  disjoint : ∀ p q, p≠q →
    Disjoint ((C p).chart.symm '' closedBall (0:E4) (radius p))
      ((C q).chart.symm '' closedBall (0:E4) (radius q))

noncomputable def actualZeroBallFamily
    (compact : IsCompact (pairCoincidences Y a b))
    (C : ∀ p : pairCoincidences Y a b, ActualTransverseChart Y e a b p) :
    ActualZeroBallFamily Y e ec G a b C :=
  Classical.choice (by
    obtain ⟨hf,r,hr,hi,ha,hd⟩ := compact_regular_closed_balls
      (pairCoincidences Y a b) compact (fun p => (C p).actualRegularCoordinates ec G)
    exact ⟨⟨hf,r,hr,hi,ha,hd⟩⟩)

namespace ActualZeroBallFamily
variable {Y e ec G a b}
variable {C : ∀ p : pairCoincidences Y a b, ActualTransverseChart Y e a b p}
variable (F : ActualZeroBallFamily Y e ec G a b C)

def diagram (p : pairCoincidences Y a b) :
    ZeroBallDiagram (pairCoincidences Y a b) (actualDiagonal (X:=Y))
      (orderedPairMap a b) (pairCoincidences_avoids Y a b) p :=
  (C p).zeroBallDiagram ec G (F.radius p) (F.radius_pos p)
    (fun v hv => F.inside p (ball_subset_closedBall hv))
    (fun v hv h0 t => F.avoids p v (ball_subset_closedBall hv) h0 t)

theorem diagram_fibre (p : pairCoincidences Y a b) :
    (F.diagram p).fibre = actualBoxNormalFiber Y e ec G (a p.val) := rfl

theorem diagram_sign (p : pairCoincidences Y a b) :
    (F.diagram p).sign =
      (SignType.sign (LinearMap.det (C p).derivative.toLinearMap):ℤ) :=
  (C p).zeroBallDiagram_sign ec G _ _ _ _

theorem diagram_sourcePointClass (p : pairCoincidences Y a b) :
    rationalizeSupport 4 {p.val} (F.diagram p).sourcePointClass =
      (integerToRationalRelativeH ({p.val}ᶜ) 4).hom
        ((PD05.actualPhysicalChartNormalizingIso 4 (C p).chart p.val (C p).point_source).inv.hom
          PD04.literalFourClass) :=
  (C p).zeroBallDiagram_sourcePointClass ec G _ _ _ _

end ActualZeroBallFamily
#print axioms actualZeroBallFamily
#print axioms ActualZeroBallFamily.diagram_sourcePointClass
#print axioms ActualZeroBallFamily.diagram_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

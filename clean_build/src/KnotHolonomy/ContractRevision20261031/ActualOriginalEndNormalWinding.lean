import KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
import KnotHolonomy.ContractRevision20261031.FixedRealLinearWindingAdapter

/-!
The original normal component of the literal end tube is written in the
actual (1,I) real orthonormal coordinates. Its derivative is the SAME
normal block conjugated by that fixed coordinate equivalence. Injectivity
and zero at the original axis are supplied internally.

The existing verified ComplexLinearLocalWinding error-radius and explicit
straight homotopy are then instantiated. This yields genuine based circle
winding +1 or -1 on a sufficiently small original tube circle. There is no
positive-orientation hypothesis, model knot replacement, or assumed
period. The map back through the actual adapted chart/end boundary is a
separate consumer; no final meridian character is claimed here.
SOURCE_ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalWinding
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open ActualOriginalEndTubeDerivative ActualOriginalEndNormalBlock FixedRealLinearWindingAdapter

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The actual original normal component, with only the fixed real (1,I)
coordinate change. The original tube, chart and their orientations stay. -/
def originalEndNormalComplexMap (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) (w : ℂ) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm (normalProjection
    (C.chart.symm (originalEndTube side z (Complex.orthonormalBasisOneI.repr w))))

def originalEndNormalComplexDerivative (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) : ℂ →L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((endNormalTransitionInFrame G C (originalEndTube (d:=d)) side z).comp
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Its circle is literally the original real tube circle, not a chosen
model meridian. Radius and the original real normal coordinates agree. -/
theorem originalEndNormalComplexMap_circle (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) (r : ℝ) (w : Circle) :
    originalEndNormalComplexMap G C side z (r • (w : ℂ))=
      Complex.orthonormalBasisOneI.repr.symm (normalProjection
        (C.chart.symm (originalEndTube side z (r • circleCoordinates w)))) := by
  simp only [originalEndNormalComplexMap,map_smul,circleCoordinates]

/-- Zero, smoothness, the precise derivative and its nonzero determinant
are all deduced from the same actual tube/chart data. -/
theorem originalEndNormalComplexMap_data (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d:=d) side z 0∈C.chart.target) :
    let f := originalEndNormalComplexMap G C side z
    let J := originalEndNormalComplexDerivative G C side z
    f 0=0 ∧ ContDiffAt ℝ ∞ f 0 ∧ HasFDerivAt f J 0 ∧ (realMatrix J).det ≠ 0 := by
  let E : ℂ ≃L[ℝ] Model 2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let f := originalEndNormalComplexMap G C side z
  let J := originalEndNormalComplexDerivative G C side z
  let T : Model 2 → Model 4 := fun v => C.chart.symm (originalEndTube side z v)
  let N := endNormalTransitionInFrame G C (originalEndTube (d:=d)) side z
  have hn : normalProjection (T 0)=0 := by
    apply actualNormalProjection_eq_zero_of_coords
    apply (C.surface_iff (T 0) (C.chart.map_target hp)).mp
    change C.chart (C.chart.symm (originalEndTube side z 0))∈range (Completion.surfaceMap d)
    rw [C.chart.right_inv hp]
    refine ⟨surfaceEndPoint side z,?_⟩
    cases side <;>
      simp only [surfaceEndPoint,originalEndTube,Bool.false_eq_true,ite_false,ite_true,
        tubeMap_zero,Completion.surfaceMap_innerEnd,Completion.surfaceMap_outerEnd]
  have hfzero : f 0=0 := by
    change E.symm (normalProjection (T (E 0)))=0
    rw [map_zero,hn,map_zero]
  have hfull := originalEndTubeChartMap_contDiffAt G C side z hz hp
  have hT : ContDiffAt ℝ ∞ T 0 := by
    have hh := hfull.comp (0 : Model 2)
      ((contDiff_const.prodMk contDiff_id).contDiffAt :
        ContDiffAt ℝ ∞ (fun v : Model 2 => (z,v)) 0)
    have he : (fun v : Model 2 => originalEndTubeChartMap G C side z hz (z,v))=T :=
      funext (originalEndTubeChartMap_fiber G C side z hz)
    change ContDiffAt ℝ ∞
      (fun v : Model 2 => originalEndTubeChartMap G C side z hz (z,v)) 0 at hh
    rw [he] at hh
    exact hh
  have hN : ContDiffAt ℝ ∞ (fun v => normalProjection (T v)) 0 :=
    normalProjection.contDiff.contDiffAt.comp 0 hT
  have hNE : ContDiffAt ℝ ∞ (fun v => normalProjection (T v)) (E 0) := by
    simpa only [map_zero] using hN
  have hfc : ContDiffAt ℝ ∞ f 0 :=
    E.symm.contDiff.contDiffAt.comp 0 (hNE.comp 0 E.contDiff.contDiffAt)
  have hdN : HasFDerivAt (fun v => normalProjection (T v)) N 0 :=
    normalProjection.hasFDerivAt.comp 0
      (hT.differentiableAt (by simp)).hasFDerivAt
  have hdNE : HasFDerivAt (fun v => normalProjection (T v)) N (E 0) := by
    simpa only [map_zero] using hdN
  have hdf : HasFDerivAt f J 0 :=
    E.symm.toContinuousLinearMap.hasFDerivAt.comp 0
      (hdNE.comp 0 E.toContinuousLinearMap.hasFDerivAt)
  have hJi : Injective J := E.symm.injective.comp
    ((originalEndNormalTransitionInFrame_injective G C side z hz hp).comp E.injective)
  exact ⟨hfzero,hfc,hdf,realMatrix_det_ne_zero_of_injective J hJi⟩

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

include hS in
/-- All radius, continuity, error and homotopy data are supplied internally
for the original arbitrary S. The resulting genuine circle class is the
positive generator or its inverse; no sign is assumed. -/
theorem exists_actualOriginalEndNormal_winding (side : Bool)
    (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint side z)
    let f := originalEndNormalComplexMap S.completion C side z
    let J := originalEndNormalComplexDerivative S.completion C side z
    ∃ hJ : (realMatrix J).det ≠ 0, ∃ R : ℝ, 0<R ∧
      ∃ (hc : ContinuousOn f (Metric.ball (0 : ℂ) R))
        (he : ∀ w : ℂ, ‖w‖<R → ‖f w-J w‖≤(linearGap J/2)*‖w‖),
        ∀ (r : ℝ) (hr : 0<r) (hrR : r<R),
          Nonempty ((derivativeCircleMap f J hJ R r hr hrR hc he).Homotopy
            (linearCircleMap J hJ r hr)) ∧
          (FundamentalGroup.mapOfEq
              (basedDirectionMap (derivativeCircleMap f J hJ R r hr hrR hc he))
              (basedDirectionMap_one _) positiveClass=positiveClass ∨
            FundamentalGroup.mapOfEq
              (basedDirectionMap (derivativeCircleMap f J hJ R r hr hrR hc he))
              (basedDirectionMap_one _) positiveClass=positiveClass⁻¹) := by
  let C := S.metricData.normalCharts (surfaceEndPoint side z)
  let f := originalEndNormalComplexMap S.completion C side z
  let J := originalEndNormalComplexDerivative S.completion C side z
  have hp : originalEndTube (d:=d) side z 0∈C.chart.target := by
    have he : originalEndTube (d:=d) side z 0=
        Completion.surfaceMap d (surfaceEndPoint side z) := by
      cases side <;>
        simp only [surfaceEndPoint,originalEndTube,Bool.false_eq_true,ite_false,ite_true,
          tubeMap_zero,Completion.surfaceMap_innerEnd,Completion.surfaceMap_outerEnd]
    rw [he]
    exact hS.metric.2.1.1 (surfaceEndPoint side z)
  have hd := originalEndNormalComplexMap_data S.completion C side z hz hp
  have hfzero : f 0=0 := hd.1
  have hfc : ContDiffAt ℝ ∞ f 0 := hd.2.1
  have hdf : HasFDerivAt f J 0 := hd.2.2.1
  have hJ : (realMatrix J).det ≠ 0 := hd.2.2.2
  obtain ⟨Re,hRe,he⟩ := exists_derivative_error_radius hdf hfzero hJ
  obtain ⟨V,hV,hCV⟩ := hfc.contDiffOn (m:=0) (by simp) (by simp)
  obtain ⟨Rc,hRc,hRcV⟩ := Metric.mem_nhds_iff.mp hV
  let R := min Re Rc
  have hR : 0<R := lt_min hRe hRc
  have hc : ContinuousOn f (Metric.ball (0 : ℂ) R) := hCV.continuousOn.mono (by
    intro w hw
    apply hRcV
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le (min_le_right Re Rc)))
  have herr (w : ℂ) (hw : ‖w‖<R) : ‖f w-J w‖≤(linearGap J/2)*‖w‖ :=
    he w (hw.trans_le (min_le_left Re Rc))
  refine ⟨hJ,R,hR,hc,herr,?_⟩
  intro r hr hrR
  refine ⟨⟨derivativeErrorCircleHomotopy f J hJ R r hr hrR hc herr⟩,?_⟩
  rcases lt_or_gt_of_ne hJ with hneg | hpos
  · exact Or.inr (negative_derivative_circle_winding f J hneg R r hr hrR hc herr)
  · exact Or.inl (positive_derivative_circle_winding f J hpos R r hr hrR hc herr)

#print axioms originalEndNormalComplexMap_circle
#print axioms originalEndNormalComplexMap_data
#print axioms exists_actualOriginalEndNormal_winding
end KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalWinding
end

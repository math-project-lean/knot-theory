import KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
import KnotHolonomy.ContractRevision20261020.NativeOriginalRegularPhysicalPayload

/-! Actual product-end ASD rows for the SAME original solution, regular
curvature, physical zero jet and canonical weak first jet.  The spatial
cyclic order is the one in the original native three-dimensional Hodge
operator.  These are covariant first-jet equalities; no independent time
derivative or gauge-fixing equation is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalProductEndASDRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts ASDAdjoint
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ImmersedCobordism
open NativeProductEndTangentBasis NativeCovariantCalculus NativeWeakCurvatureConstruction
open NativeOriginalContinuousCurvature NativeCanonicalSolutionCurvature
open NativeOriginalSolutionCurvature NativeOriginalRegularPhysicalPayload
open NativeReferenceFlatEnds PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeOriginalProductRowsMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
/-- The original physical ASD equation supplies each time/spatial row in
the actual product basis; its orientation is read from the original form. -/
theorem actualProductEndASD_curvature_row
    (F : ASDClosedGraph.TwoForm S.bundle) (z₀ : Circle) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val)
    (hF : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F
      (ASDGeometry.endPoint S.completion side p hp) = 0) (i : Fin 3) :
    let q := ASDGeometry.endPoint S.completion side p hp
    let e := actualProductEndFrame S.completion nu z₀ side p hp
    let sigma := actualProductEndOrientationSign S.completion nu z₀ side p hp
    F q ![e 0,e i.succ] + sigma •
      F q ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ] = 0 := by
  let q := ASDGeometry.endPoint S.completion side p hp
  let e := actualProductEndFrame S.completion nu z₀ side p hp
  let sigma := actualProductEndOrientationSign S.completion nu z₀ side p hp
  have hcoef (k : Fin 6) : actualTwoFormFrameCoefficient (F q) e k + sigma •
      actualTwoFormFrameCoefficient (F q) e (ASDGeometry.complementaryPair k) = 0 := by
    have h := congrArg (fun A => actualTwoFormFrameCoefficient A e k) hF
    change (1/2 : ℝ) • (actualTwoFormFrameCoefficient (F q) e k +
      actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) e k) = 0 at h
    have hh := congrFun (actualHodgeAt_productEndFrame S.completion nu z₀ side p hp
      S.metricData hS.metric ht (F q)) k
    rw [hh] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  fin_cases i
  · exact hcoef 0
  · exact hcoef 1
  · exact hcoef 2

/-- Exact linear part in the original canonical covariant first tensor.
The indices agree with `(time, patchedConeFrame 0,1,2)`. -/
def actualProductEndFirstJetRow
    (da : CovariantTensor S.bundle 2) (z₀ : Circle) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (i : Fin 3) : Fiber S.bundle (ASDGeometry.endPoint S.completion side p hp) :=
  let q := ASDGeometry.endPoint S.completion side p hp
  let e := actualProductEndFrame S.completion nu z₀ side p hp
  let sigma := actualProductEndOrientationSign S.completion nu z₀ side p hp
  da q ![e 0,e i.succ] - da q ![e i.succ,e 0] +
    sigma • (da q ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ] -
      da q ![e (coneHodgeSecond i).succ,e (coneHodgeFirst i).succ])

def actualProductEndQuadraticRow
    (a : CovariantTensor S.bundle 1) (z₀ : Circle) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (i : Fin 3) : Fiber S.bundle (ASDGeometry.endPoint S.completion side p hp) :=
  let q := ASDGeometry.endPoint S.completion side p hp
  let e := actualProductEndFrame S.completion nu z₀ side p hp
  let sigma := actualProductEndOrientationSign S.completion nu z₀ side p hp
  actualCommutator (S.bundle.Fiber q) (a q ![e 0]) (a q ![e i.succ]) +
    sigma • actualCommutator (S.bundle.Fiber q)
      (a q ![e (coneHodgeFirst i).succ]) (a q ![e (coneHodgeSecond i).succ])

include hS in
theorem actualProductEndASD_firstJet_row
    (a : CovariantTensor S.bundle 1) (da : CovariantTensor S.bundle 2)
    (Fref : ASDClosedGraph.TwoForm S.bundle) (z₀ : Circle) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val)
    (href : Fref (ASDGeometry.endPoint S.completion side p hp) = 0)
    (hF : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
      (actualWeakCurvature S.bundle a da Fref)
      (ASDGeometry.endPoint S.completion side p hp) = 0) (i : Fin 3) :
    actualProductEndFirstJetRow S da z₀ side p hp i +
      actualProductEndQuadraticRow S a z₀ side p hp i = 0 := by
  have h := actualProductEndASD_curvature_row S hS
    (actualWeakCurvature S.bundle a da Fref) z₀ side p hp ht hF i
  dsimp only at h
  simp only [actualWeakCurvature,ContinuousAlternatingMap.add_apply,href,
    ContinuousAlternatingMap.coe_zero,Pi.zero_apply,zero_add,antisymmetricDerivative_apply,
    connectionCommutator_apply,smul_add] at h
  unfold actualProductEndFirstJetRow actualProductEndQuadraticRow
  dsimp only
  convert h using 1 <;> abel

/-- On one full-measure physical set, every original end parametrization,
every native frame anchor and all three rows use exactly the same Freg,
zero jet and first jet of this one original solution. -/
theorem canonicalOriginalRegularCurvature_actual_product_end_rows
    (hAbelian : AbelianBoundary S) (u : S.Solution) :
    ∀ᵐ q ∂S.measure, ∀ (z₀ : Circle) (side : Bool)
      (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → q = ASDGeometry.endPoint S.completion side p hp → ∀ i : Fin 3,
      let F := canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint
        hS.volume S.order hS.order_admissible u
      let e := actualProductEndFrame S.completion nu z₀ side p hp
      let sigma := actualProductEndOrientationSign S.completion nu z₀ side p hp
      (F (ASDGeometry.endPoint S.completion side p hp) ![e 0,e i.succ] + sigma •
        F (ASDGeometry.endPoint S.completion side p hp)
          ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ] = 0) ∧
      actualProductEndFirstJetRow S
        (canonicalOriginalFirstTensor S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint hS.volume S.order
            (by have := hS.order_admissible; omega) u.val)
          z₀ side p hp i +
      actualProductEndQuadraticRow S
        (originalPhysicalRepresentative S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint S.order u.val) z₀ side p hp i = 0 := by
  let F := canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint
    hS.volume S.order hS.order_admissible u
  let F0 := canonicalOriginalSolutionCurvature S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint hS.volume S.order
      (by have := hS.order_admissible; omega) u
  let Fref := referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order u
  have hphysical := canonicalOriginalRegularCurvature_abelian_physical_payload S hS hAbelian u
  have hAE := canonicalOriginalRegularCurvature_ae S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint
    hS.volume S.order hS.order_admissible u
  filter_upwards [hphysical.2.1,hAE] with q hASD heq z₀ side p hp ht hq i
  subst q
  have href : Fref (ASDGeometry.endPoint S.completion side p hp) = 0 :=
    originalReferenceCurvature_flatEnd S.bundle S.boundary S.reference hS.ends Fref
      (referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order u) side (hAbelian side).1
      (ASDGeometry.endPoint S.completion side p hp) ⟨p,rfl⟩
      (by simpa only [ASDGeometry.endPoint,actualAttachedTime_openEnd_all] using ht)
  have h0 : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F0
      (ASDGeometry.endPoint S.completion side p hp) = 0 := by
    change F0 (ASDGeometry.endPoint S.completion side p hp) =
      F (ASDGeometry.endPoint S.completion side p hp) at heq
    simpa only [ASDClosedGraph.selfDualPart,heq] using hASD
  exact ⟨actualProductEndASD_curvature_row S hS F z₀ side p hp ht hASD i,
    actualProductEndASD_firstJet_row S hS _ _ Fref z₀ side p hp ht href h0 i⟩

#print axioms actualProductEndASD_curvature_row
#print axioms canonicalOriginalRegularCurvature_actual_product_end_rows

end KnotHolonomy.ContractRevision20261020.NativeOriginalProductEndASDRows

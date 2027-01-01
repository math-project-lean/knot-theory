import KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy

/-! The SAME E21 weak curvature on the actual original product end.
The native electric field is its literal time contraction in the SAME
HilbertSU2 fiber used by the original boundary Hessian. Actual ASD and
canonical weak first-jet rows, with the true orientation, are supplied
on a common full-measure physical set. No temporal gauge, evolution,
self-adjointness, spectral gap, or decay conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeReferenceFlatEnds
open KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261020.NativeProductEndElectricForm
open KnotHolonomy.ContractRevision20261020.NativeOriginalProductEndASDRows
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualRegularCurvatureEnergy
open KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
open KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndASDRows
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Literal genuine product-end rows for the SAME regular representative,
canonical physical perturbation, canonical weak derivative, and reference. -/
theorem actualWeakEnd_product_asd_rows
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, ∀ (z0 : Circle) (side : Bool)
      (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → q = ASDGeometry.endPoint S.completion side p hp → ∀ i : Fin 3,
      let F := actualRegularCurvature S hS u
      let e := actualProductEndFrame S.completion nu z0 side p hp
      let sigma := actualProductEndOrientationSign S.completion nu z0 side p hp
      (F (ASDGeometry.endPoint S.completion side p hp) ![e 0,e i.succ] + sigma •
        F (ASDGeometry.endPoint S.completion side p hp)
          ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ] = 0) ∧
      actualProductEndFirstJetRow S (canonicalDerivative S hS u.val) z0 side p hp i +
        actualProductEndQuadraticRow S (canonicalBackground S hS u.val) z0 side p hp i = 0 := by
  filter_upwards [actualRegularCurvature_asd S hS u,actualRegularCurvature_ae S hS u]
    with q hASD heq z0 side p hp ht hpoint i
  subst q
  have href : referenceCurvature S u (ASDGeometry.endPoint S.completion side p hp) = 0 :=
    originalReferenceCurvature_flatEnd S.bundle S.boundary S.reference hS.ends _
      (referenceCurvature_represents S u) side (hAbelian side).1
      (ASDGeometry.endPoint S.completion side p hp) ⟨p,rfl⟩
      (by simpa only [ASDGeometry.endPoint,actualAttachedTime_openEnd_all] using ht)
  have hcanon : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
      (actualCurvature S hS u) (ASDGeometry.endPoint S.completion side p hp) = 0 := by
    simpa only [ASDClosedGraph.selfDualPart,heq] using hASD
  exact ⟨actualProductEndASD_curvature_row S hS (actualRegularCurvature S hS u) z0 side p hp ht hASD i,
    actualProductEndASD_firstJet_row S hS (canonicalBackground S hS u.val)
      (canonicalDerivative S hS u.val) (referenceCurvature S u) z0 side p hp ht href hcanon i⟩

/-- The actual native electric contraction obeys the SAME spatial Hodge
ASD row in the exact Hilbert fiber of the original boundary operator. -/
theorem actualWeakEnd_electric_asd
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, ∀ (z0 : Circle) (side : Bool)
      (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → q = ASDGeometry.endPoint S.completion side p hp → ∀ i : Fin 3,
      let F := actualRegularCurvature S hS u
      let e := actualProductEndFrame S.completion nu z0 side p hp
      let sigma := actualProductEndOrientationSign S.completion nu z0 side p hp
      nativeProductEndElectricForm S.bundle F side p hp
        (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (ASDGeometry.endBoundaryPoint S.completion side p hp) i) +
        sigma • nativeProductEndHilbertFrame S.bundle side p hp
          (F (ASDGeometry.endPoint S.completion side p hp)
            ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ]) = 0 := by
  filter_upwards [actualWeakEnd_product_asd_rows S hS hAbelian u]
    with q hq z0 side p hp ht hpoint i
  have h := (hq z0 side p hp ht hpoint i).1
  dsimp only at h ⊢
  rw [nativeProductEndElectricForm_frame]
  have hh := congrArg (nativeProductEndHilbertFrame S.bundle side p hp) h
  simpa only [map_add,map_smul,map_zero] using hh

/-- The actual spatial quadratic term has its original SAME-a square
envelope. No equation for a projected kernel mode is assumed here. -/
theorem actualWeakEnd_quadratic_component_bound
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (i j : Fin 4) :
    let q := ASDGeometry.endPoint S.completion side p hp
    let e := actualProductEndFrame S.completion nu z0 side p hp
    ‖nativeProductEndHilbertFrame S.bundle side p hp
      (KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction.actualCommutator
        (S.bundle.Fiber q) (canonicalBackground S hS u.val q (fun _ => e i))
          (canonicalBackground S hS u.val q (fun _ => e j)))‖ ≤
      32 * actualWeakKernelEnvelope S hS u q := by
  have h := KnotHolonomy.ContractRevision20261020.NativeOriginalEndNonlinearIntegrability.actualProductEnd_quadratic_component_bound
    S hS (canonicalBackground S hS u.val) z0 side p hp ht i j
  dsimp only at h ⊢
  simpa only [actualWeakKernelEnvelope,actualWeakPerturbationNorm,
    nativeTensorCoefficient_norm_eq_original] using h

#print axioms actualWeakEnd_product_asd_rows
#print axioms actualWeakEnd_electric_asd
#print axioms actualWeakEnd_quadratic_component_bound
end KnotHolonomy.ContractRevision20261029.ActualWeakEndASDRows
end

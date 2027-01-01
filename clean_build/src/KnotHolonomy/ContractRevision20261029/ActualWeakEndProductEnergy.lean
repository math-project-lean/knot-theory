import KnotHolonomy.ContractRevision20261021.ActualRegularCurvatureEnergy
import KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionL1
import KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails
import KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
import KnotHolonomy.ContractRevision20261020.NativeOriginalEndNonlinearIntegrability
import Mathlib.MeasureTheory.Integral.Prod

/-! Original E21 weak solution data on the literal product ends. The SAME
canonical perturbation and actualRegularCurvature give true a² and aF
nonlinear envelopes, jointly integrable for the original patched-cone
product measure and integrable in original time after spatial integration.
All completed unweighted jets have the same time-energy control. These
are actual PDE forcing estimates, not a decay or axis-L1 assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualRegularCurvatureEnergy
open KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
open KnotHolonomy.ContractRevision20261029.WeakTransgressionScalarBounds
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionL1
open KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy
universe u

private theorem actualProductEnd_memLp_two_slices
    {K : Representative} (nu : ℝ) (side : Bool)
    {f : NativeEndProduct K side → ℝ}
    (hf : MemLp f 2 (nativeProductEndTailMeasure K nu side)) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      MemLp (fun x => f (x,t)) 2
        (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) nu) := by
  change MemLp f 2
    ((patchedConeMeasure (ASDGeometry.endKnot (K := K) side) nu).prod
      nativeEndTailTimeMeasure) at hf
  have hsq := hf.integrable_norm_pow (show (2 : ℕ) ≠ 0 by norm_num)
  filter_upwards [hf.aestronglyMeasurable.prodMk_right,hsq.prod_left_ae] with t hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualWeakEnd_memLp (z0 : Circle) (side : Bool)
    (f : ASDGeometry.Complement S.completion → ℝ) (p : ℝ≥0∞)
    (hf : MemLp f p S.measure) :
    MemLp (f ∘ nativeProductEndPoint S.completion side) p
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
  (hf.restrict _).comp_measurePreserving
    (nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
      hS.metric S.measure hS.volume z0 side)

include hS in
theorem actualWeakEnd_integrable (z0 : Circle) (side : Bool)
    (f : ASDGeometry.Complement S.completion → ℝ) (hf : Integrable f S.measure) :
    Integrable (f ∘ nativeProductEndPoint S.completion side)
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
  (nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side).integrable_comp_of_integrable hf.integrableOn

/-- Original metric norm of the SAME actual regular representative. -/
def actualWeakCurvatureNorm
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (fun p => (actualRegularCurvature S hS u p).toContinuousMultilinearMap) q‖

def actualWeakPerturbationNorm
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalBackground S hS u) q‖

/-- The true quadratic kernel-forcing envelope, before any kernel projection. -/
def actualWeakKernelEnvelope
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :=
  fun q => actualWeakPerturbationNorm S hS u.val q ^ 2

/-- The true SAME aF Bianchi-forcing envelope. -/
def actualWeakBianchiEnvelope
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :=
  fun q => actualWeakPerturbationNorm S hS u.val q * actualWeakCurvatureNorm S hS u q

theorem actualWeakCurvatureNorm_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    MemLp (actualWeakCurvatureNorm S hS u) 2 S.measure :=
  memLp_norm_two_of_integrable_sq_norm (actualRegularCurvatureScalarEnergy_integrable S hS hAbelian u)

theorem actualWeakKernelEnvelope_integrable
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (actualWeakKernelEnvelope S hS u) S.measure :=
  (canonicalBackground_memLp_two S hS u.val).integrable_norm_pow (by norm_num)

theorem actualWeakBianchiEnvelope_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (actualWeakBianchiEnvelope S hS u) S.measure :=
  (canonicalBackground_memLp_two S hS u.val).norm.integrable_mul
    (actualWeakCurvatureNorm_memLp_two S hS hAbelian u)

/-- Actual spatial components have the exact nonlinear envelope on the
retained product orthonormal frame. Only scalar intrinsic norm equality
is reused across the coefficient conventions, never vector measurability. -/
theorem actualWeakEnd_bianchi_component_bound
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (i j k : Fin 4) :
    let q := ASDGeometry.endPoint S.completion side p hp
    let e := actualProductEndFrame S.completion nu z0 side p hp
    ‖nativeProductEndHilbertFrame S.bundle side p hp
      (KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction.actualCommutator
        (S.bundle.Fiber q) (canonicalBackground S hS u.val q (fun _ => e i))
          (actualRegularCurvature S hS u q ![e j,e k]))‖ ≤
      128 * actualWeakBianchiEnvelope S hS u q := by
  have h := KnotHolonomy.ContractRevision20261020.NativeOriginalEndNonlinearIntegrability.actualProductEnd_bianchi_component_bound
    S hS (canonicalBackground S hS u.val) (actualRegularCurvature S hS u) z0 side p hp ht i j k
  dsimp only at h ⊢
  simp only [actualWeakBianchiEnvelope,actualWeakPerturbationNorm,actualWeakCurvatureNorm,
    nativeTensorCoefficient_norm_eq_original]
  simpa only [mul_assoc] using h

/-- Both genuine original nonlinear envelopes and all original jets are
integrable on the exact cone-product end. No scalar or vector end measure
is selected independently of the original MetricVolumeCondition. -/
theorem actualWeakEnd_product_envelopes
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (actualWeakKernelEnvelope S hS u ∘ nativeProductEndPoint S.completion side)
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    Integrable (actualWeakBianchiEnvelope S hS u ∘ nativeProductEndPoint S.completion side)
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    Integrable (actualConfigurationJetEnergy S u.val ∘ nativeProductEndPoint S.completion side)
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  exact ⟨actualWeakEnd_integrable S hS z0 side _ (actualWeakKernelEnvelope_integrable S hS u),
    actualWeakEnd_integrable S hS z0 side _ (actualWeakBianchiEnvelope_integrable S hS hAbelian u),
    actualWeakEnd_integrable S hS z0 side _ (actualConfigurationJetEnergy_integrable S u.val)⟩

/-- Time-integrability uses literal Lebesgue t>1, after integrating against
exactly the original patched-cone spatial measure. It is a consequence,
not an extra condition on the original Solution. -/
theorem actualWeakEnd_time_envelopes
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (fun t => ∫ x, actualWeakKernelEnvelope S hS u
      (nativeProductEndPoint S.completion side (x,t))
        ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure ∧
    Integrable (fun t => ∫ x, actualWeakBianchiEnvelope S hS u
      (nativeProductEndPoint S.completion side (x,t))
        ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure ∧
    Integrable (fun t => ∫ x, actualConfigurationJetEnergy S u.val
      (nativeProductEndPoint S.completion side (x,t))
        ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure := by
  obtain ⟨ha,haF,hj⟩ := actualWeakEnd_product_envelopes S hS hAbelian u z0 side
  exact ⟨ha.integral_prod_right,haF.integral_prod_right,hj.integral_prod_right⟩

/-- On one common full-measure set of original times, the SAME a and F
have spatial L2 and each actual nonlinear envelope is spatially L1. -/
theorem actualWeakEnd_spatial_slices
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      MemLp (fun x => actualWeakPerturbationNorm S hS u.val (nativeProductEndPoint S.completion side (x,t)))
        2 (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) ∧
      MemLp (fun x => actualWeakCurvatureNorm S hS u (nativeProductEndPoint S.completion side (x,t)))
        2 (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) ∧
      Integrable (fun x => actualWeakBianchiEnvelope S hS u (nativeProductEndPoint S.completion side (x,t)))
        (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) := by
  have ha := actualWeakEnd_memLp S hS z0 side _ _ (canonicalBackground_memLp_two S hS u.val).norm
  have hF := actualWeakEnd_memLp S hS z0 side _ _ (actualWeakCurvatureNorm_memLp_two S hS hAbelian u)
  have he := (actualWeakEnd_product_envelopes S hS hAbelian u z0 side).2.1
  filter_upwards [actualProductEnd_memLp_two_slices (nu : ℝ) side ha,
    actualProductEnd_memLp_two_slices (nu : ℝ) side hF,he.prod_left_ae] with t hat hFt het
  exact ⟨hat,hFt,het⟩

#print axioms actualWeakEnd_bianchi_component_bound
#print axioms actualWeakEnd_time_envelopes
#print axioms actualWeakEnd_spatial_slices
end KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy
end

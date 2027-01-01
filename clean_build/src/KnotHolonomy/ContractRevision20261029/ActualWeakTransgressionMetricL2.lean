import KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionMetricL1
import KnotHolonomy.ContractRevision20261021.GlobalJetLinftyCompletion

/-! The SAME actual physical relative three-form has a globally L2
intrinsic norm. The original order >= 4 supplies the already proved
canonical zero-jet L-infinity estimate; no new bound is an Input field.
This stronger local-control supplier is used for codimension-two axis
removal in the ORIGINAL uncovered normal coordinates. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionMetricL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureGlobalEnergy
open KnotHolonomy.ContractRevision20261021.GlobalJetLinftyCompletion
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionL1
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionMetricL1

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem canonicalBackground_memLp_top
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (canonicalBackground S hS u)) ⊤ S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact originalSobolev_canonical_global_memLp_top S hS 1 (S.order-1) 0
    (by have hm := hS.order_admissible; omega) u

theorem actualWeakTransgressionMajorant_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    MemLp (actualWeakTransgressionMajorant S hS u) 2 S.measure := by
  have ha := (canonicalBackground_memLp_top S hS u.val).norm
  have ha2 := (canonicalBackground_memLp_two S hS u.val).norm
  have hd := (canonicalDerivative_memLp_two S hS u.val).norm
  have hR := referenceCurvature_norm_memLp_two S hS hAbelian u
  have h1 : MemLp (fun q =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalBackground S hS u.val) q‖ *
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun p => (referenceCurvature S u p).toContinuousMultilinearMap) q‖) 2 S.measure := ha.mul hR
  have h2 : MemLp (fun q =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalBackground S hS u.val) q‖ *
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalDerivative S hS u.val) q‖)
      2 S.measure := ha.mul hd
  have h3 : MemLp (fun q =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalBackground S hS u.val) q‖ ^ 3)
      2 S.measure := by
    simpa only [pow_succ, pow_zero, one_mul, Pi.mul_apply, mul_assoc] using (ha.fun_mul (r := 2) (ha.fun_mul (r := 2) ha2) : MemLp (fun q =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalBackground S hS u.val) q‖ *
        (‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalBackground S hS u.val) q‖ *
        ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalBackground S hS u.val) q‖)) 2 S.measure)
  exact (h1.add h2).add h3

theorem actualWeakTransgressionMetricNorm_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    MemLp (actualWeakTransgressionMetricNorm S hS u) 2 S.measure := by
  apply ((actualWeakTransgressionMajorant_memLp_two S hS hAbelian u).const_mul 96).mono
    (actualWeakTransgressionMetricNorm_aestronglyMeasurable S hS u)
  exact Eventually.of_forall (fun q => by
    rw [Real.norm_of_nonneg (actualWeakTransgressionMetricNorm_nonneg S hS u q),
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (actualWeakTransgressionMajorant_nonneg S hS u q))]
    exact actualWeakTransgressionMetricNorm_bound S hS u q)

#print axioms canonicalBackground_memLp_top
#print axioms actualWeakTransgressionMetricNorm_memLp_two
end KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionMetricL2

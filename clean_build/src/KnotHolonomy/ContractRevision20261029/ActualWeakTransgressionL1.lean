import KnotHolonomy.ContractRevision20261029.WeakTransgressionScalarBounds
import KnotHolonomy.ContractRevision20261021.ActualCurvatureGlobalEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
An actual global L1 estimate for the three analytic products in the relative
Chern--Simons expression: |a| |Fref|, |a| |Da|, and |a|^3.  All quantities use
one fixed original weak solution's canonical zero/first jet and its SAME
represented reference curvature, in the original metric and measure.

The original L2 and L4 suppliers give the estimate; no L-infinity, stronger
order, decay, smooth representative, or integrability assumption is added.
This supplies an integrable scalar majorant and its literal attached-end
vanishing tail. Identifying the native three-form with this bound and proving
its weak exterior derivative/Stokes identity are separate remaining steps.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionL1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualSolutionASD
open KnotHolonomy.ContractRevision20261021.ActualCurvatureGlobalEnergy
open KnotHolonomy.ContractRevision20261021.ActualReferenceEnergy
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261029.WeakTransgressionScalarBounds

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Original zero-jet L2 membership; the fixed physical representative has
exactly the completed configuration's own zero-jet coefficient. -/
theorem canonicalBackground_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (canonicalBackground S hS u)) 2 S.measure := by
  rw [canonicalBackground_coefficients]
  exact Lp.eLpNorm_lt_top _

/-- The cubic term is globally integrable from L2 and L4, including the
original minimum order. No global L-infinity estimate is used. -/
theorem canonicalBackground_norm_cubic_integrable
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    Integrable (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (canonicalBackground S hS u) q‖ ^ 3) S.measure :=
  integrable_norm_cube_of_memLp_two_four
    (canonicalBackground_memLp_two S hS u)
    (canonicalBackground_memLp_four S hS u)

include hS in
/-- Scalar L2 of the very same reference norm. Only scalar squared-energy
measurability is used, so no old vector-coefficient Lp transfer is inferred. -/
theorem referenceCurvature_norm_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    MemLp (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (referenceCurvature S u p).toContinuousMultilinearMap) q‖) 2 S.measure :=
  memLp_norm_two_of_integrable_sq_norm
    (actualReferenceScalarEnergy_integrable_of_new_solution S hS hAbelian u)

/-- The genuine zero/first-jet product, in the original metric. -/
theorem canonicalBackground_derivative_product_integrable
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    Integrable (fun q =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (canonicalBackground S hS u) q‖ *
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (canonicalDerivative S hS u) q‖) S.measure := by
  exact (canonicalBackground_memLp_two S hS u).norm.integrable_mul
    (canonicalDerivative_memLp_two S hS u).norm

/-- The same weak perturbation times its own represented reference curvature. -/
theorem canonicalBackground_reference_product_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (fun q =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (canonicalBackground S hS u.val) q‖ *
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun p => (referenceCurvature S u p).toContinuousMultilinearMap) q‖) S.measure := by
  exact (canonicalBackground_memLp_two S hS u.val).norm.integrable_mul
    (referenceCurvature_norm_memLp_two S hS hAbelian u)

/-- The scalar envelope for the three original relative transgression
products. Its definition makes no choice of another field or representative. -/
def actualWeakTransgressionMajorant
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  let a := ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (canonicalBackground S hS u.val) q‖
  let da := ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (canonicalDerivative S hS u.val) q‖
  let fref := ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (fun p => (referenceCurvature S u p).toContinuousMultilinearMap) q‖
  a * fref + a * da + a ^ 3

theorem actualWeakTransgressionMajorant_nonneg
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) :
    0 ≤ actualWeakTransgressionMajorant S hS u q := by
  unfold actualWeakTransgressionMajorant
  positivity

/-- The needed L1 estimate follows from the original geometry and actual
solution; it is a theorem output, not a replacement Input field. -/
theorem actualWeakTransgressionMajorant_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (actualWeakTransgressionMajorant S hS u) S.measure := by
  exact ((canonicalBackground_reference_product_integrable S hS hAbelian u).add
    (canonicalBackground_derivative_product_integrable S hS u.val)).add
    (canonicalBackground_norm_cubic_integrable S hS u.val)

/-- The literal original attached-time tails of the three-product envelope
vanish. No exponential rate, surface trace, or Stokes identity is asserted. -/
theorem actualWeakTransgressionMajorant_tail_tendsto_zero
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Tendsto (fun n : ℕ => ∫ q in
      {q : ASDGeometry.Complement S.completion | (n : ℝ) < actualAttachedTime d q.val},
      actualWeakTransgressionMajorant S hS u q ∂S.measure) atTop (𝓝 0) := by
  let tails (n : ℕ) : Set (ASDGeometry.Complement S.completion) :=
    {q | (n : ℝ) < actualAttachedTime d q.val}
  have hm (n : ℕ) : MeasurableSet (tails n) := by
    have ht : Continuous (fun q : ASDGeometry.Complement S.completion =>
        actualAttachedTime d q.val) :=
      (actualAttachedTime_continuous d).comp continuous_subtype_val
    exact ht.borel_measurable measurableSet_Ioi
  have ha : Antitone tails := by
    intro n m hnm q hq
    exact lt_of_le_of_lt (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm) hq
  have hi : (⋂ n : ℕ, tails n) = ∅ := by
    ext q
    simp only [mem_iInter, tails, mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro hq
    obtain ⟨n, hn⟩ := exists_nat_gt (actualAttachedTime d q.val)
    exact (not_lt_of_ge hn.le) (hq n)
  have h := tendsto_setIntegral_of_antitone hm ha
    (show ∃ n : ℕ, IntegrableOn (actualWeakTransgressionMajorant S hS u) (tails n)
      S.measure from ⟨0, (actualWeakTransgressionMajorant_integrable S hS hAbelian u).integrableOn⟩)
  simpa only [hi, setIntegral_empty] using h

#print axioms canonicalBackground_memLp_two
#print axioms canonicalBackground_norm_cubic_integrable
#print axioms referenceCurvature_norm_memLp_two
#print axioms canonicalBackground_derivative_product_integrable
#print axioms canonicalBackground_reference_product_integrable
#print axioms actualWeakTransgressionMajorant_integrable
#print axioms actualWeakTransgressionMajorant_tail_tendsto_zero
end KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionL1
end

import KnotHolonomy.ProofExecution20261113.OriginalClosedSignedMultiplicityIsOneIntegerOnEveryOpenConvexTarget
import KnotHolonomy.ProofExecution20261113.OriginalSignedJacobianPushesForwardToAnIntegrableIntegerMultiplicity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000
open KnotHolonomy.ProofExecution20261113.OriginalClosedSignedMultiplicityIsOneIntegerOnEveryOpenConvexTarget
open KnotHolonomy.ProofExecution20261113.OriginalSignedJacobianPushesForwardToAnIntegrableIntegerMultiplicity
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOpenChartWithZeroBoundaryHasAnActualIntegerDegreeIntegral

theorem the_signed_jacobian_integral_on_an_arbitrary_open_domain_is_an_integer_times_the_volume_of_the_convex_target_when_the_boundary_term_vanishes :
  let E := Fin 3 → ℝ
    ∀ (O : Set E) (F : E → E), IsOpen O → ContDiffOn ℝ ∞ F O →
    let J := fun x => (fderiv ℝ F x).det
    IntegrableOn J O →
    ∀ (V : Set E), IsOpen V → MapsTo F O V →
    Convex ℝ V → V.Nonempty → volume V ≠ ⊤ →
    (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ v : E, (∫ x in O, J x * fderiv ℝ φ (F x) v) = 0) →
    ∃ n : ℤ, (∫ x in O, J x) = (n : ℝ) * (volume V).toReal := by
  intro E O F hO hF J hJ V hV hmap hconv hne _hfin hboundary
  obtain ⟨f, hf, hint, hoff, hpush⟩ :=
    each_smooth_map_of_open_three_charts_with_integrable_signed_jacobian_reads_a_single_integrable_integer_multiplicity
      O F hO hF hJ V hV hmap
  have hmass : (∫ x in O, J x) = ∫ y, f y := by
    simpa only [mul_one] using hpush (fun _ => 1) continuous_const
      ⟨1, fun _ => (abs_one : |(1 : ℝ)| = 1).le⟩
  have htest (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ V) (v : E) : (∫ y, f y * fderiv ℝ φ y v) = 0 := by
    let g := fun y => fderiv ℝ φ y v
    have hg : Continuous g := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C, hC⟩ := (hc.fderiv ℝ).isCompact.bddAbove_image hg.abs.continuousOn
    have hb (y : E) : |g y| ≤ max C 0 := by
      by_cases hy : y ∈ tsupport (fderiv ℝ φ)
      · exact (show |g y| ≤ C from hC ⟨y, hy, rfl⟩).trans (le_max_left _ _)
      have hz : fderiv ℝ φ y = 0 := by
        by_contra hn
        exact hy (subset_closure (show y ∈ support (fderiv ℝ φ) from hn))
      change |fderiv ℝ φ y v| ≤ _
      rw [hz, zero_apply, abs_zero]
      exact le_max_right _ _
    exact (hpush g hg ⟨max C 0, hb⟩).symm.trans (hboundary φ hφ hc hs v)
  obtain ⟨n, hn⟩ :=
    an_integrable_integer_multiplicity_annihilating_all_first_derivatives_is_a_single_integer_on_each_open_convex_target
      V f hV hconv hne hf hint htest
  refine ⟨n, ?_⟩
  calc
    (∫ x in O, J x) = ∫ y, f y := hmass
    _ = ∫ y in V, f y := (setIntegral_eq_integral_of_forall_compl_eq_zero hoff).symm
    _ = ∫ _y in V, (n : ℝ) := integral_congr_ae hn
    _ = (n : ℝ) * (volume V).toReal := by
      rewrite [setIntegral_const, smul_eq_mul, mul_comm]
      rfl

end KnotHolonomy.ProofExecution20261113.OriginalOpenChartWithZeroBoundaryHasAnActualIntegerDegreeIntegral

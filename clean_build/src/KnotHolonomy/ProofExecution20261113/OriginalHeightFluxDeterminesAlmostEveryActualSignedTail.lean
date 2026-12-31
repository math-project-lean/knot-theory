import KnotHolonomy.ProofExecution20261113.OriginalHeightTestsIntegrateTheActualSignedCurvatureTails

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
set_option maxRecDepth 4096
set_option maxHeartbeats 4500000
open KnotHolonomy.ProofExecution20261113.OriginalHeightTestsIntegrateTheActualSignedCurvatureTails

namespace KnotHolonomy.ProofExecution20261113.OriginalHeightFluxDeterminesAlmostEveryActualSignedTail

universe u

theorem the_actual_signed_tail_is_the_negative_of_its_outward_flux_at_almost_every_height :
  ∀ {P : Type u} [MeasurableSpace P] (μ : Measure P) [SigmaFinite μ]
    (h D : P → ℝ), Measurable h → Integrable D μ → (∫ p, D p ∂μ) = 0 →
    let tail := fun t : ℝ => ∫ p in {p | t ≤ h p}, D p ∂μ
    LocallyIntegrable tail volume ∧
    ∀ J : ℝ → ℝ, LocallyIntegrableOn J (Ioi 2) volume →
      (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 2 →
        let φ := fun t : ℝ => ∫ s in Ioi t, g s
        Integrable (fun t => g t * J t) volume ∧
        (∫ p, φ (h p) * D p ∂μ) = ∫ t, g t * J t) →
      ∀ᵐ t : ℝ, 2 < t → tail t = -J t := by
  intro P inst μ hμ h D hh hD hzero tail
  obtain ⟨hlocal, htest⟩ :=
    the_same_height_test_integrates_the_true_signed_tails_with_the_complementary_sign
      μ h D hh hD hzero
  refine ⟨hlocal, ?_⟩
  intro J hJ hflux
  have hsum : LocallyIntegrableOn (fun t => tail t + J t) (Ioi 2) volume :=
    (hlocal.locallyIntegrableOn (Ioi 2)).add hJ
  have hvan : ∀ᵐ t : ℝ, t ∈ Ioi (2 : ℝ) → tail t + J t = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi hsum
    intro g hg hc hs
    obtain ⟨_, hgt, ht⟩ := htest g hg.continuous hc
    obtain ⟨hgj, hj⟩ := hflux g hg hc hs
    have he : (∫ t, g t * J t) = -(∫ t, g t * tail t) := hj.symm.trans ht
    simp only [smul_eq_mul, mul_add]
    rw [integral_add hgt hgj, he, add_neg_cancel]
  filter_upwards [hvan] with t ht
  exact fun ht' => eq_neg_of_add_eq_zero_left (ht ht')

end KnotHolonomy.ProofExecution20261113.OriginalHeightFluxDeterminesAlmostEveryActualSignedTail

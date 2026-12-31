import KnotHolonomy.ProofExecution20261113.OriginalWeightedChartPushforwardBoundsItsExactLocalEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set MeasureTheory Filter
open scoped ENNReal NNReal
open KnotHolonomy.ProofExecution20261113.OriginalWeightedChartPushforwardBoundsItsExactLocalEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveCoverDensityTransfersItsActualOffAxisEnergy

universe u v

theorem the_original_positive_cover_transfers_its_actual_off_axis_energy :
  ∀ {X : Type u} {Z : Type v} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (μ₀ : Measure Z) (W : Set X) (Ω K : Set Z)
    (U : Set Z) (p : U → X) (ρ : Z → ℝ) (A : X → ℝ) (raw : Z → ℝ) (ν : ℕ),
    K ⊆ Ω → MeasurableSet K → Measurable ρ → (∀ z, 0 < ρ z) →
    Integrable A μ → (∀ x, 0 ≤ A x) →
    let η := (μ₀.restrict Ω).withDensity (fun z => ENNReal.ofReal (ρ z))
    (∃ q : Z → X, Measurable q ∧ Measure.map q η = μ.restrict W ∧
      ∀ᵐ z ∂η, ∃ hz : z ∈ U, q z = p ⟨z,hz⟩) →
    (∀ᵐ z ∂μ₀.restrict K, ∃ hz : z ∈ U, raw z = (ν : ℝ) * ρ z * A (p ⟨z,hz⟩)) →
    IntegrableOn raw K μ₀ ∧
    (∫ z in K, raw z ∂μ₀) ≤ (ν : ℝ) * ∫ x in W, A x ∂μ ∧
    (∫ z in K, raw z ∂μ₀) ≤ (ν : ℝ) * ∫ x, A x ∂μ ∧
    (K = Ω → (∫ z in K, raw z ∂μ₀) = (ν : ℝ) * ∫ x in W, A x ∂μ) := by
  intro X Z _ _ μ μ₀ W Ω K U p ρ A raw ν hsub hK hρ hpos hA hA0 η hext hraw
  obtain ⟨q, hq, hmap, hagree⟩ := hext
  have hΩ : ∀ᵐ z ∂μ₀.restrict Ω, ∃ hz : z ∈ U, q z = p ⟨z, hz⟩ := by
    unfold η at hagree
    rw [ae_withDensity_iff hρ.ennreal_ofReal] at hagree
    exact hagree.mono fun z hz => hz (ENNReal.ofReal_pos.mpr (hpos z)).ne'
  have hk : ∀ᵐ z ∂μ₀.restrict K, ∃ hz : z ∈ U, q z = p ⟨z, hz⟩ :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hΩ
  have heq : ∀ᵐ z ∂μ₀.restrict K, raw z = (ν : ℝ) * ρ z * A (q z) := by
    filter_upwards [hk, hraw] with z hqz hrz
    obtain ⟨hz, hp⟩ := hqz
    obtain ⟨_hz', hr⟩ := hrz
    rw [hp]
    exact hr
  obtain ⟨hi, _hlocal, hW, htotal, hfull⟩ :=
    the_weighted_chart_transfers_the_original_local_energy_with_exactly_one_degree_factor
      μ μ₀ W Ω K q ρ A raw ν hsub hK hq hρ (fun z => (hpos z).le) hA hA0 hmap heq
  exact ⟨hi, hW, htotal, hfull⟩

end KnotHolonomy.ProofExecution20261113.OriginalPositiveCoverDensityTransfersItsActualOffAxisEnergy

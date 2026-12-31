import KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalIntegralTransfersThroughOnlyTheSmallerWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000

open Set MeasureTheory
open scoped ENNReal BigOperators
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
local notation "E4" => AffineSpace4
open KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalIntegralTransfersThroughOnlyTheSmallerWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameIntegralNeedsNoHypothesisAwayFromTheDeckSaturation

universe u

/-- A point outside the deck saturation contributes no summand. -/
private theorem deck_sum_off_saturation
    (Γ : Type) [Fintype Γ] (A : Set E4) (O : Γ → E4 ≃ₜ E4)
    (l : E4 → ℝ) (hl : ∀ y, y ∉ A → l y = 0)
    (y : E4) (hout : ¬ ∃ δ, O δ y ∈ A) :
    (∑ δ, l (O δ y)) = 0 := by
  apply Finset.sum_eq_zero
  intro δ _
  exact hl (O δ y) (fun h => hout ⟨δ, h⟩)

/-- Within the small window the support implication forces the tested
value to vanish off the saturation. Outside it the indicator vanishes. -/
private theorem indicator_off_saturation
    {P Y : Type u} (W' : Set P) (ξ : P → Y) (Z : Y → ℝ)
    (x : P) (S : Prop) (hout : ¬ S)
    (hs : x ∈ W' → Z (ξ x) ≠ 0 → S) :
    W'.indicator (Z ∘ ξ) x = 0 := by
  by_cases hx : x ∈ W'
  · rw [Set.indicator_of_mem hx]
    change Z (ξ x) = 0
    by_contra hn
    exact hout (hs hx hn)
  · exact Set.indicator_of_notMem hx _

/-- The two pointwise implications suffice on a single conull set. -/
private theorem recover_indicator_row
    {P Y : Type u} (W' : Set P) (q : E4 → P) (ξ : P → Y) (Z : Y → ℝ)
    (Γ : Type) [Fintype Γ] (Ω A : Set E4) (O : Γ → E4 ≃ₜ E4)
    (l : E4 → ℝ) (hl : ∀ y, y ∉ A → l y = 0) (t : ℝ)
    (hrow : ∀ᵐ y ∂volume.restrict Ω,
      ((∃ δ, O δ y ∈ A) →
        q y ∈ W' ∧ Z (ξ (q y)) = (t ^ 2)⁻¹ * ∑ δ, l (O δ y)) ∧
      (q y ∈ W' → Z (ξ (q y)) ≠ 0 → ∃ δ, O δ y ∈ A)) :
    ∀ᵐ y ∂volume.restrict Ω,
      W'.indicator (Z ∘ ξ) (q y) = (t ^ 2)⁻¹ * ∑ δ, l (O δ y) := by
  filter_upwards [hrow] with y hy
  by_cases h : ∃ δ, O δ y ∈ A
  · obtain ⟨hx, he⟩ := hy.1 h
    rw [Set.indicator_of_mem hx]
    exact he
  · have hleft := indicator_off_saturation W' ξ Z (q y)
      (∃ δ, O δ y ∈ A) h hy.2
    have hright := deck_sum_off_saturation Γ A O l hl y h
    rw [hleft, hright, mul_zero]

/-- Only deck hits need an explicit signed row calculation. -/
theorem the_same_integral_needs_no_hypothesis_away_from_the_deck_saturation :
    ∀ (P Y : Type u) [MeasurableSpace P] [MeasurableSpace Y]
      (μ : Measure P) (ν : Measure Y) (W W' : Set P)
      (q : E4 → P) (ξ : P → Y) (Z : Y → ℝ),
    MeasurableSet W' → W' ⊆ W → Measurable q → Measurable ξ →
    (μ.restrict W').map ξ = ν.restrict (ξ '' W') →
    Integrable Z ν → (∀ p ∉ ξ '' W', Z p = 0) → (∫ p, Z p ∂ν) = 0 →
    ∀ (Γ : Type) [Fintype Γ] (b : E4) (L : E4 ≃L[ℝ] E4)
      (Ω V : Set E4) (O : Γ → E4 ≃ₜ E4) (d l : E4 → ℝ),
    let α := actualAffineCoordinateEquiv b L
    let D := fun z => ∑ δ, d ((O δ).symm (α z))
    let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
    AEMeasurable d (volume.restrict Ω) →
    (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d y) →
    η.map q = μ.restrict W →
    α '' V ⊆ Ω →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    (∀ y, y ∉ α '' V → l y = 0) →
    (∀ δ, IntegrableOn (fun z => d ((O δ).symm (α z)) * l (α z)) V) →
    ∀ (t : ℝ), 0 < t → 0 < D 0 →
    (∀ᵐ y ∂volume.restrict Ω,
      ((∃ δ, O δ y ∈ α '' V) →
        q y ∈ W' ∧ Z (ξ (q y)) = (t ^ 2)⁻¹ * ∑ δ, l (O δ y)) ∧
      (q y ∈ W' → Z (ξ (q y)) ≠ 0 → ∃ δ, O δ y ∈ α '' V)) →
    IntegrableOn (fun z => D z / D 0 * l (α z)) V ∧
    (∫ z in V, D z / D 0 * l (α z)) = 0 := by
  intro P Y _ _ μ ν W W' q ξ Z hW' hsub hq hξ hmap hi hsupport hzero
    Γ _ b L Ω V O d l α D η hd hnonneg hpush hV hp ho hl hint t ht hD hrow
  have he := recover_indicator_row W' q ξ Z Γ Ω (α '' V) O l hl t hrow
  exact the_single_physical_integral_transfers_through_only_the_smaller_window
    P Y μ ν W W' q ξ Z hW' hsub hq hξ hmap hi hsupport hzero
    Γ b L Ω V O d l hd hnonneg hpush hV hp ho hl hint t ht hD he

private theorem checkedExpected :
  ∀ (P Y : Type u) [MeasurableSpace P] [MeasurableSpace Y]
      (μ : Measure P) (ν : Measure Y) (W W' : Set P)
      (q : E4 → P) (ξ : P → Y) (Z : Y → ℝ),
    MeasurableSet W' → W' ⊆ W → Measurable q → Measurable ξ →
    (μ.restrict W').map ξ = ν.restrict (ξ '' W') →
    Integrable Z ν → (∀ p ∉ ξ '' W', Z p = 0) → (∫ p, Z p ∂ν) = 0 →
    ∀ (Γ : Type) [Fintype Γ] (b : E4) (L : E4 ≃L[ℝ] E4)
      (Ω V : Set E4) (O : Γ → E4 ≃ₜ E4) (d l : E4 → ℝ),
    let α := actualAffineCoordinateEquiv b L
    let D := fun z => ∑ δ, d ((O δ).symm (α z))
    let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
    AEMeasurable d (volume.restrict Ω) →
    (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d y) →
    η.map q = μ.restrict W →
    α '' V ⊆ Ω →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    (∀ y, y ∉ α '' V → l y = 0) →
    (∀ δ, IntegrableOn (fun z => d ((O δ).symm (α z)) * l (α z)) V) →
    ∀ (t : ℝ), 0 < t → 0 < D 0 →
    (∀ᵐ y ∂volume.restrict Ω,
      ((∃ δ, O δ y ∈ α '' V) →
        q y ∈ W' ∧ Z (ξ (q y)) = (t ^ 2)⁻¹ * ∑ δ, l (O δ y)) ∧
      (q y ∈ W' → Z (ξ (q y)) ≠ 0 → ∃ δ, O δ y ∈ α '' V)) →
    IntegrableOn (fun z => D z / D 0 * l (α z)) V ∧
    (∫ z in V, D z / D 0 * l (α z)) = 0 := the_same_integral_needs_no_hypothesis_away_from_the_deck_saturation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameIntegralNeedsNoHypothesisAwayFromTheDeckSaturation

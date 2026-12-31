import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalZeroTestGivesTheNormalizedAffineDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000

open Set MeasureTheory
open scoped ENNReal BigOperators
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
local notation "E4" => AffineSpace4
open KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalZeroTestGivesTheNormalizedAffineDensity

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalIntegralTransfersThroughOnlyTheSmallerWindow

universe u

/-- The restricted pushforward gives exactly the measurability needed
for composition, including when the image of the window is arbitrary. -/
private theorem pullback_on_small_window
    {P Y : Type u} [MeasurableSpace P] [MeasurableSpace Y]
    (μ : Measure P) (ν : Measure Y) (W' : Set P)
    (ξ : P → Y) (Z : Y → ℝ)
    (hξ : Measurable ξ)
    (hmap : (μ.restrict W').map ξ = ν.restrict (ξ '' W'))
    (hi : Integrable Z ν)
    (hsupport : ∀ p ∉ ξ '' W', Z p = 0) :
    Integrable (Z ∘ ξ) (μ.restrict W') ∧
    (∫ x in W', Z (ξ x) ∂μ) = ∫ p, Z p ∂ν := by
  have hiMap : Integrable Z ((μ.restrict W').map ξ) := by
    rw [hmap]
    exact hi.integrableOn
  have hm : AEStronglyMeasurable Z ((μ.restrict W').map ξ) :=
    hiMap.aestronglyMeasurable
  have ha : AEMeasurable ξ (μ.restrict W') := hξ.aemeasurable
  have hs : ∀ᵐ p ∂ν, p ∉ ξ '' W' → Z p = 0 :=
    Filter.Eventually.of_forall hsupport
  refine ⟨(integrable_map_measure hm ha).mp hiMap, ?_⟩
  calc
    (∫ x in W', Z (ξ x) ∂μ)
        = ∫ p, Z p ∂((μ.restrict W').map ξ) :=
      (integral_map ha hm).symm
    _ = ∫ p in ξ '' W', Z p ∂ν := by rw [hmap]
    _ = ∫ p, Z p ∂ν :=
      setIntegral_eq_integral_of_ae_compl_eq_zero hs

/-- Extend by zero only inside the ambient restricted measure. This
does not require the ambient window itself to be measurable. -/
private theorem extend_to_ambient_window
    {P : Type u} [MeasurableSpace P]
    (μ : Measure P) (W W' : Set P) (F : P → ℝ)
    (hW' : MeasurableSet W') (hsub : W' ⊆ W)
    (hi : Integrable F (μ.restrict W')) :
    Integrable (W'.indicator F) (μ.restrict W) ∧
    (∫ x in W, W'.indicator F x ∂μ) = ∫ x in W', F x ∂μ := by
  have hr : (μ.restrict W).restrict W' = μ.restrict W' :=
    Measure.restrict_restrict_of_subset hsub
  have hi' : IntegrableOn F W' (μ.restrict W) := by
    change Integrable F ((μ.restrict W).restrict W')
    rw [hr]
    exact hi
  refine ⟨hi'.integrable_indicator hW', ?_⟩
  rw [integral_indicator hW', hr]

/-- Pull the zero extension back along the physical quotient. The
measurability here is relative to the actual pushforward of η. -/
private theorem quotient_pullback
    {P : Type u} [MeasurableSpace P]
    (μ : Measure P) (W : Set P) (F : P → ℝ)
    (η : Measure E4) (q : E4 → P)
    (hq : Measurable q) (hpush : η.map q = μ.restrict W)
    (hi : Integrable F (μ.restrict W)) :
    (∫ y, F (q y) ∂η) = ∫ x in W, F x ∂μ := by
  have hm : AEStronglyMeasurable F (η.map q) := by
    rw [hpush]
    exact hi.aestronglyMeasurable
  calc
    (∫ y, F (q y) ∂η) = ∫ x, F x ∂(η.map q) :=
      (integral_map hq.aemeasurable hm).symm
    _ = ∫ x in W, F x ∂μ := by rw [hpush]

/-- Evaluate the real density on the original restricted volume.
Only its almost everywhere sign on Ω enters the conversion. -/
private theorem remove_physical_density
    (Ω : Set E4) (d G : E4 → ℝ)
    (hd : AEMeasurable d (volume.restrict Ω))
    (hnonneg : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ d y) :
    (∫ y in Ω, d y * G y) =
      ∫ y, G y ∂((volume.restrict Ω).withDensity
        (fun x => ENNReal.ofReal (d x))) := by
  let ρ : E4 → ℝ≥0∞ := fun y => ENNReal.ofReal (d y)
  have hρ : AEMeasurable ρ (volume.restrict Ω) :=
    hd.ennreal_ofReal
  have hfin : ∀ᵐ y ∂volume.restrict Ω, ρ y < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun y => d y * G y) =ᵐ[volume.restrict Ω]
      (fun y => (ρ y).toReal • G y) := by
    filter_upwards [hnonneg] with y hy
    dsimp only [ρ]
    rw [ENNReal.toReal_ofReal hy, smul_eq_mul]
  calc
    (∫ y in Ω, d y * G y) = ∫ y in Ω, (ρ y).toReal • G y :=
      integral_congr_ae heq
    _ = ∫ y, G y ∂((volume.restrict Ω).withDensity ρ) :=
      (integral_withDensity_eq_integral_toReal_smul₀ hρ hfin G).symm

/-- The integral identity prior to using any deck coordinates. -/
private theorem physical_window_identity
    {P Y : Type u} [MeasurableSpace P] [MeasurableSpace Y]
    (μ : Measure P) (ν : Measure Y) (W W' : Set P)
    (q : E4 → P) (ξ : P → Y) (Z : Y → ℝ)
    (hW' : MeasurableSet W') (hsub : W' ⊆ W)
    (hq : Measurable q) (hξ : Measurable ξ)
    (hmap : (μ.restrict W').map ξ = ν.restrict (ξ '' W'))
    (hi : Integrable Z ν)
    (hsupport : ∀ p ∉ ξ '' W', Z p = 0)
    (Ω : Set E4) (d : E4 → ℝ)
    (hd : AEMeasurable d (volume.restrict Ω))
    (hnonneg : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ d y)
    (hpush : ((volume.restrict Ω).withDensity
      (fun x => ENNReal.ofReal (d x))).map q = μ.restrict W) :
    (∫ y in Ω, d y * W'.indicator (Z ∘ ξ) (q y)) =
      ∫ p, Z p ∂ν := by
  let F := W'.indicator (Z ∘ ξ)
  let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
  obtain ⟨hiSmall, hSmall⟩ :=
    pullback_on_small_window μ ν W' ξ Z hξ hmap hi hsupport
  obtain ⟨hiAmbient, hAmbient⟩ :=
    extend_to_ambient_window μ W W' (Z ∘ ξ) hW' hsub hiSmall
  calc
    (∫ y in Ω, d y * F (q y)) = ∫ y, F (q y) ∂η :=
      remove_physical_density Ω d (fun y => F (q y)) hd hnonneg
    _ = ∫ x in W, F x ∂μ :=
      quotient_pullback μ W F η q hq hpush hiAmbient
    _ = ∫ x in W', Z (ξ x) ∂μ := hAmbient
    _ = ∫ p, Z p ∂ν := hSmall

/-- Insert the density before invoking the signed deck transport.
All exceptional sets in this step refer to restricted volume. -/
private theorem weighted_row
    (Γ : Type) [Fintype Γ] (Ω : Set E4)
    (O : Γ → E4 ≃ₜ E4) (d l G : E4 → ℝ) (t : ℝ)
    (hrow : ∀ᵐ y ∂volume.restrict Ω,
      G y = (t ^ 2)⁻¹ * ∑ δ, l (O δ y)) :
    ∀ᵐ y ∂volume.restrict Ω,
      d y * G y = (t ^ 2)⁻¹ * (d y * ∑ δ, l (O δ y)) := by
  filter_upwards [hrow] with y hy
  rw [hy, mul_left_comm]

/-- One physical zero integral on the smaller window supplies the
normalized signed affine test on V. -/
theorem the_single_physical_integral_transfers_through_only_the_smaller_window :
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
      W'.indicator (Z ∘ ξ) (q y) = (t ^ 2)⁻¹ * ∑ δ, l (O δ y)) →
    IntegrableOn (fun z => D z / D 0 * l (α z)) V ∧
    (∫ z in V, D z / D 0 * l (α z)) = 0 := by
  intro P Y _ _ μ ν W W' q ξ Z hW' hsub hq hξ hmap hi hsupport hzero
    Γ _ b L Ω V O d l α D η hd hnonneg hpush hV hp ho hl hint t ht hD hrow
  let G : E4 → ℝ := fun y => W'.indicator (Z ∘ ξ) (q y)
  have hphysical : (∫ y in Ω, d y * G y) = 0 := by
    exact (physical_window_identity μ ν W W' q ξ Z hW' hsub hq hξ
      hmap hi hsupport Ω d hd hnonneg hpush).trans hzero
  have hweighted := weighted_row Γ Ω O d l G t hrow
  exact the_same_physical_zero_test_gives_the_normalized_affine_density
    Γ b L Ω V O d l hV hp ho hl hint t (fun y => d y * G y)
    ht hD hweighted hphysical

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
      W'.indicator (Z ∘ ξ) (q y) = (t ^ 2)⁻¹ * ∑ δ, l (O δ y)) →
    IntegrableOn (fun z => D z / D 0 * l (α z)) V ∧
    (∫ z in V, D z / D 0 * l (α z)) = 0 := the_single_physical_integral_transfers_through_only_the_smaller_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalIntegralTransfersThroughOnlyTheSmallerWindow

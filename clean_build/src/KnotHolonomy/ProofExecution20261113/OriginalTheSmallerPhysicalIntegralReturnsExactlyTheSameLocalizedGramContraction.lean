import KnotHolonomy.ProofExecution20261113.OriginalEveryDeckTranslateUsesTheSamePointwiseUncompletedRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSameIntegralNeedsNoHypothesisAwayFromTheDeckSaturation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open KnotHolonomy.ProofExecution20261113
open Set
open scoped Classical Matrix InnerProductSpace
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ
local notation "F" => ℝ × EuclideanSpace ℝ (Fin 3)
open MeasureTheory
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalEveryDeckTranslateUsesTheSamePointwiseUncompletedRows
open OriginalTheSameIntegralNeedsNoHypothesisAwayFromTheDeckSaturation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSmallerPhysicalIntegralReturnsExactlyTheSameLocalizedGramContraction

universe u

theorem the_smaller_physical_integral_returns_exactly_the_same_localized_gram_contraction :
    ∀ (P X : Type u) [MeasurableSpace P] [MeasurableSpace X]
      (W' : Set P) (q : E4 → P)
      (ξ : P → ℝ × X) (ζ : ℝ × X → F)
      (Γ : Type) [Fintype Γ] [Group Γ] (b : E4) (L₀ : E4 ≃L[ℝ] E4)
      (D V K : Set E4) (O : Γ → E4 ≃ₜ E4) (t : ℝ),
    let α := actualAffineCoordinateEquiv b L₀
    0 < t → K ⊆ V → α '' V ⊆ D → MapsTo (q ∘ α) V W' → InjOn ξ W' →
    (∀ δ γ y, O δ (O γ y) = O (δ * γ) y) →
    (∀ δ, MapsTo (O δ) D D) →
    (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) →
    let π := ξ ∘ q ∘ α
    let χ := ζ ∘ π
    let κ := fun δ x => α.symm (O δ (α x))
    ∀ (v : E4 → Q) (L : E4 → F →L[ℝ] Q) (U : F → Q),
    tsupport v ⊆ K → (∀ x ∉ K, L x = 0) →
    (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) →
    (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) →
    ∀ (r B A : ℝ × X → Fin 4 → Q) (Eₖ : Fin 4 → X → F)
      (M G H : E4 → Matrix (Fin 4) (Fin 4) ℝ) (T : E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ x ∈ V, (M x)ᵀ * M x = t ^ 2 • G x ∧ H x * G x = 1) →
    let Z := fun p : ℝ × X => ∑ k, ⟪r p k,
      fderiv ℝ U (ζ p) (Eₖ k p.2) + B p k * U (ζ p) - U (ζ p) * A p k⟫_ℝ
    let W := fun x k =>
      L x (Eₖ k (π x).2) + B (π x) k * v x - v x * A (π x) k
    let R := fun x i => ∑ k, M x k i • T x (r (π x) k)
    let J := fun x i => ∑ k, M x k i • T x (W x k)
    let row := fun x => ∑ i, ∑ j, H x j i * ⟪R x i, J x j⟫_ℝ
    let _l := fun y => if α.symm y ∈ V then row (α.symm y) else 0
    (∀ p ∉ π '' K, Z p = 0) →
    ∀ (μ : Measure P) (ν : Measure (ℝ × X)) (W₀ : Set P)
      (Ω : Set E4) (d : E4 → ℝ),
    let D₁ := fun z => ∑ δ, d ((O δ).symm (α z))
    let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
    MeasurableSet W' → W' ⊆ W₀ → Measurable q → Measurable ξ →
    (μ.restrict W').map ξ = ν.restrict (ξ '' W') →
    Integrable Z ν → (∫ p, Z p ∂ν) = 0 →
    AEMeasurable d (volume.restrict Ω) →
    (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d y) →
    η.map q = μ.restrict W₀ →
    α '' V ⊆ Ω → MeasurableSet V →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    (∀ δ, IntegrableOn (fun z => d ((O δ).symm (α z)) * row z) V) →
    0 < D₁ 0 → (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
    IntegrableOn (fun z => D₁ z / D₁ 0 * row z) V ∧
    (∫ z in V, D₁ z / D₁ 0 * row z) = 0 := by
  intro P X _ _ W' q ξ ζ Γ _ _ b L₀ D V K O t α ht hKV hD hq hinj hmul hO horbit
    π χ κ v L U hv hL hU hdU r B A Eₖ M G H T hgram Z W R J row l hZ
    μ ν W₀ Ω d D₁ η hW' hsub hmq hmξ hmap hIZ hzero hmd hpos hη hΩ hV
    hpres hstab hint hD₁ hreg
  obtain ⟨hout, hin, hsupp, hpoint⟩ :=
    every_deck_translate_uses_the_same_pointwise_uncompleted_rows
      P X W' q ξ ζ Γ α D V K O t ht hKV hD hq hinj hmul hO horbit
      v L U hv hL hU hdU r B A Eₖ M G H T hgram hZ
  have hint' : ∀ δ, IntegrableOn
      (fun z => d ((O δ).symm (α z)) * l (α z)) V := by
    intro δ
    refine (hint δ).congr_fun ?_ hV
    intro z hz
    exact congrArg (fun w => d ((O δ).symm (α z)) * w) (hin z hz).symm
  have hae : ∀ᵐ y ∂volume.restrict Ω,
      ((∃ δ, O δ y ∈ α '' V) →
        q y ∈ W' ∧ Z (ξ (q y)) = (t ^ 2)⁻¹ * ∑ δ, l (O δ y)) ∧
      (q y ∈ W' → Z (ξ (q y)) ≠ 0 → ∃ δ, O δ y ∈ α '' V) := by
    filter_upwards [hreg] with y hy
    exact hpoint y hy
  obtain ⟨hlocal, heq⟩ :=
    the_same_integral_needs_no_hypothesis_away_from_the_deck_saturation
      P (ℝ × X) μ ν W₀ W' q ξ Z hW' hsub hmq hmξ hmap hIZ hsupp hzero
      Γ b L₀ Ω V O d l hmd hpos hη hΩ hpres hstab hout hint' t ht hD₁ hae
  have he : EqOn (fun z => D₁ z / D₁ 0 * l (α z))
      (fun z => D₁ z / D₁ 0 * row z) V := by
    intro z hz
    exact congrArg (fun w => D₁ z / D₁ 0 * w) (hin z hz)
  refine ⟨hlocal.congr_fun he hV, ?_⟩
  exact (setIntegral_congr_fun (μ := volume) hV he.symm).trans heq

private theorem checkedExpected :
  ∀ (P X : Type u) [MeasurableSpace P] [MeasurableSpace X]
      (W' : Set P) (q : E4 → P)
      (ξ : P → ℝ × X) (ζ : ℝ × X → F)
      (Γ : Type) [Fintype Γ] [Group Γ] (b : E4) (L₀ : E4 ≃L[ℝ] E4)
      (D V K : Set E4) (O : Γ → E4 ≃ₜ E4) (t : ℝ),
    let α := actualAffineCoordinateEquiv b L₀
    0 < t → K ⊆ V → α '' V ⊆ D → MapsTo (q ∘ α) V W' → InjOn ξ W' →
    (∀ δ γ y, O δ (O γ y) = O (δ * γ) y) →
    (∀ δ, MapsTo (O δ) D D) →
    (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) →
    let π := ξ ∘ q ∘ α
    let χ := ζ ∘ π
    let κ := fun δ x => α.symm (O δ (α x))
    ∀ (v : E4 → Q) (L : E4 → F →L[ℝ] Q) (U : F → Q),
    tsupport v ⊆ K → (∀ x ∉ K, L x = 0) →
    (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) →
    (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) →
    ∀ (r B A : ℝ × X → Fin 4 → Q) (Eₖ : Fin 4 → X → F)
      (M G H : E4 → Matrix (Fin 4) (Fin 4) ℝ) (T : E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ x ∈ V, (M x)ᵀ * M x = t ^ 2 • G x ∧ H x * G x = 1) →
    let Z := fun p : ℝ × X => ∑ k, ⟪r p k,
      fderiv ℝ U (ζ p) (Eₖ k p.2) + B p k * U (ζ p) - U (ζ p) * A p k⟫_ℝ
    let W := fun x k =>
      L x (Eₖ k (π x).2) + B (π x) k * v x - v x * A (π x) k
    let R := fun x i => ∑ k, M x k i • T x (r (π x) k)
    let J := fun x i => ∑ k, M x k i • T x (W x k)
    let row := fun x => ∑ i, ∑ j, H x j i * ⟪R x i, J x j⟫_ℝ
    let _l := fun y => if α.symm y ∈ V then row (α.symm y) else 0
    (∀ p ∉ π '' K, Z p = 0) →
    ∀ (μ : Measure P) (ν : Measure (ℝ × X)) (W₀ : Set P)
      (Ω : Set E4) (d : E4 → ℝ),
    let D₁ := fun z => ∑ δ, d ((O δ).symm (α z))
    let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
    MeasurableSet W' → W' ⊆ W₀ → Measurable q → Measurable ξ →
    (μ.restrict W').map ξ = ν.restrict (ξ '' W') →
    Integrable Z ν → (∫ p, Z p ∂ν) = 0 →
    AEMeasurable d (volume.restrict Ω) →
    (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d y) →
    η.map q = μ.restrict W₀ →
    α '' V ⊆ Ω → MeasurableSet V →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    (∀ δ, IntegrableOn (fun z => d ((O δ).symm (α z)) * row z) V) →
    0 < D₁ 0 → (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
    IntegrableOn (fun z => D₁ z / D₁ 0 * row z) V ∧
    (∫ z in V, D₁ z / D₁ 0 * row z) = 0 := the_smaller_physical_integral_returns_exactly_the_same_localized_gram_contraction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSmallerPhysicalIntegralReturnsExactlyTheSameLocalizedGramContraction

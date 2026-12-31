import KnotHolonomy.ProofExecution20261113.OriginalTheCompactProbePaysEveryPhysicalDeckWeightAndTheNormalizedGramRow
import KnotHolonomy.ProofExecution20261113.OriginalTheSmallerPhysicalIntegralReturnsExactlyTheSameLocalizedGramContraction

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

open Filter MeasureTheory Set
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ENNReal ContDiff
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalTheCompactProbePaysEveryPhysicalDeckWeightAndTheNormalizedGramRow
open OriginalTheSmallerPhysicalIntegralReturnsExactlyTheSameLocalizedGramContraction

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ
local notation "F" => ℝ × EuclideanSpace ℝ (Fin 3)

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalDeckIdentityGivesExactlyTheSecondLocalWeakEquation

universe u

theorem the_physical_deck_identity_gives_exactly_the_second_local_weak_equation :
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
    α '' V ⊆ Ω → IsOpen V →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    0 < D₁ 0 → (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
    (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) V) →
    (∀ i j, ContinuousOn (fun x => H x j i) V) →
    ∀ (Ac Bc : Fin 4 → E4 → Q) (φ : E4 → Q),
    (∀ i, ContinuousOn (Ac i) V) →
    (∀ i, ContinuousOn (Bc i) V) →
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    let τ := volume.restrict V
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let u := fun (j : Fin 4) (x : E4) =>
      fderiv ℝ φ x (e j) + Bc j x * φ x - φ x * Ac j x
    let g := fun i j x => D₁ x / D₁ 0 * H x j i
    ∀ s : Fin 4 → Lp Q 2 τ,
    (∀ i, ∀ᵐ x ∂τ, s i x = R x i) →
    (∀ᵐ x ∂τ, ∀ j, J x j = u j x) →
    let test := fun x => ∑ i, ∑ j, g i j x * ⟪s i x, u j x⟫_ℝ
    (∀ i j, IntegrableOn (fun x => g i j x * ⟪s i x, u j x⟫_ℝ) V) ∧
    IntegrableOn test V ∧ (∫ x, test x ∂τ) = 0 := by
  intro P X _ _ W' q ξ ζ Γ _ _ b L₀ D V K O t α ht hKV hD hq hinj hmul hO horbit
    π χ κ v L U hv hL hU hdU r B A Eₖ M G H T hgram Z W R J hZ
    μ ν W₀ Ω d D₁ η hW' hsub hmq hmξ hmap hIZ hzero hmd hpos hη hΩ hV
    hpres hstab hD₁ hreg hc hH Ac Bc φ hA hB hφ hk hs τ e u g s hR hJ test
  obtain ⟨hdeck, hentries, htest, heq⟩ :=
    the_compact_probe_pays_every_physical_deck_weight_and_the_normalized_gram_row
      V hV Γ (fun δ z => d ((O δ).symm (α z))) H Ac Bc φ hc hH hA hB hφ hk hs
      s R J hR hJ
  have hphysical :=
    the_smaller_physical_integral_returns_exactly_the_same_localized_gram_contraction
      P X W' q ξ ζ Γ b L₀ D V K O t ht hKV hD hq hinj hmul hO horbit
      v L U hv hL hU hdU r B A Eₖ M G H T hgram hZ
      μ ν W₀ Ω d hW' hsub hmq hmξ hmap hIZ hzero hmd hpos hη hΩ hV.measurableSet
      hpres hstab hdeck hD₁ hreg
  exact ⟨hentries, htest, heq.trans hphysical.2⟩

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
    α '' V ⊆ Ω → IsOpen V →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    0 < D₁ 0 → (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
    (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) V) →
    (∀ i j, ContinuousOn (fun x => H x j i) V) →
    ∀ (Ac Bc : Fin 4 → E4 → Q) (φ : E4 → Q),
    (∀ i, ContinuousOn (Ac i) V) →
    (∀ i, ContinuousOn (Bc i) V) →
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    let τ := volume.restrict V
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let u := fun (j : Fin 4) (x : E4) =>
      fderiv ℝ φ x (e j) + Bc j x * φ x - φ x * Ac j x
    let g := fun i j x => D₁ x / D₁ 0 * H x j i
    ∀ s : Fin 4 → Lp Q 2 τ,
    (∀ i, ∀ᵐ x ∂τ, s i x = R x i) →
    (∀ᵐ x ∂τ, ∀ j, J x j = u j x) →
    let test := fun x => ∑ i, ∑ j, g i j x * ⟪s i x, u j x⟫_ℝ
    (∀ i j, IntegrableOn (fun x => g i j x * ⟪s i x, u j x⟫_ℝ) V) ∧
    IntegrableOn test V ∧ (∫ x, test x ∂τ) = 0 := the_physical_deck_identity_gives_exactly_the_second_local_weak_equation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalDeckIdentityGivesExactlyTheSecondLocalWeakEquation

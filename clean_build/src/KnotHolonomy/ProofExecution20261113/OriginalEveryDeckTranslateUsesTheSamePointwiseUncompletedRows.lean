import KnotHolonomy.ProofExecution20261113.OriginalOneOrbitRepresentativeTransfersTheFullSignedTest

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
open OriginalOneOrbitRepresentativeTransfersTheFullSignedTest

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryDeckTranslateUsesTheSamePointwiseUncompletedRows

universe u

/-- The inverse-coordinate cut is global, even at points that have no
representative in the selected window. -/
private theorem cut_readings (α : E4 ≃ₜ E4) (V : Set E4) (row : E4 → ℝ) :
    let l := fun y => if α.symm y ∈ V then row (α.symm y) else 0
    (∀ y ∉ α '' V, l y = 0) ∧ (∀ x ∈ V, l (α x) = row x) := by
  intro l
  constructor
  · intro y hy
    have h : α.symm y ∉ V := by
      intro hv
      exact hy ⟨α.symm y, hv, α.apply_symm_apply y⟩
    simp only [l, h, ↓reduceIte]
  · intro x hx
    simp only [l, α.symm_apply_apply x, hx, ↓reduceIte]

/-- A nonzero physical reading forces a *single* representative in K.
Injectivity is required only between the two lifts in W'. -/
private theorem support_lift
    (P X : Type u) (W' : Set P) (q : E4 → P) (ξ : P → ℝ × X)
    (Γ : Type) (α : E4 ≃ₜ E4) (D V K : Set E4) (O : Γ → E4 ≃ₜ E4)
    (hKV : K ⊆ V) (hD : α '' V ⊆ D)
    (hq : MapsTo (q ∘ α) V W') (hinj : InjOn ξ W')
    (horbit : ∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z)
    (Z : ℝ × X → ℝ) (hZ : ∀ p ∉ (ξ ∘ q ∘ α) '' K, Z p = 0) :
    (∀ p ∉ ξ '' W', Z p = 0) ∧
    ∀ y ∈ D, q y ∈ W' → Z (ξ (q y)) ≠ 0 → ∃ δ, O δ y ∈ α '' V := by
  have hsub : (ξ ∘ q ∘ α) '' K ⊆ ξ '' W' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨q (α x), hq (hKV hx), rfl⟩
  constructor
  · intro p hp
    exact hZ p (fun h => hp (hsub h))
  · intro y hy hyW hne
    have hmem : ξ (q y) ∈ (ξ ∘ q ∘ α) '' K := by
      by_contra hout
      exact hne (hZ _ hout)
    obtain ⟨x, hx, hξ⟩ := hmem
    have hxV := hKV hx
    have hxW : q (α x) ∈ W' := hq hxV
    have hxD : α x ∈ D := hD ⟨x, hxV, rfl⟩
    have heq : q y = q (α x) := hinj hyW hxW hξ.symm
    obtain ⟨δ, hδ⟩ := (horbit y hy (α x) hxD).mp heq
    exact ⟨δ, x, hxV, hδ.symm⟩

/-- Fixing γ identifies the index δ of the local test with δ * γ
of the original orbit. Its physical base point is unchanged, regardless
of whether the translated coordinate still belongs to V. -/
private theorem translated_coordinates
    (P X : Type u) (W' : Set P) (q : E4 → P) (ξ : P → ℝ × X)
    (Γ : Type) [Group Γ] (α : E4 ≃ₜ E4)
    (D V : Set E4) (O : Γ → E4 ≃ₜ E4)
    (hq : MapsTo (q ∘ α) V W')
    (hmul : ∀ δ γ y, O δ (O γ y) = O (δ * γ) y)
    (hO : ∀ δ, MapsTo (O δ) D D)
    (horbit : ∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z)
    (y : E4) (hy : y ∈ D) (γ : Γ) (x : E4) (hx : x ∈ V)
    (hγ : α x = O γ y) :
    let π := ξ ∘ q ∘ α
    let κ := fun δ => α.symm (O δ (α x))
    q y ∈ W' ∧ ξ (q y) = π x ∧
      ∀ δ, α (κ δ) = O (δ * γ) y ∧ π (κ δ) = π x := by
  intro π κ
  have hbase : ∀ δ, q y = q (O δ y) := by
    intro δ
    exact (horbit y hy (O δ y) (hO δ hy)).mpr ⟨δ, rfl⟩
  have hqx : q y = q (α x) := by
    rw [hγ]
    exact hbase γ
  refine ⟨hqx.symm ▸ (show q (α x) ∈ W' from hq hx), congrArg ξ hqx, ?_⟩
  intro δ
  have hα : α (κ δ) = O (δ * γ) y := by
    change α (α.symm (O δ (α x))) = _
    rw [α.apply_symm_apply, hγ, hmul]
  refine ⟨hα, congrArg ξ ?_⟩
  change q (α (κ δ)) = q (α x)
  rw [hα, ← hbase (δ * γ), hqx]

/-- Every missing index has all three entries zero. In particular this
does not require identifying any almost-everywhere representatives. -/
private theorem missing_index
    (α : E4 ≃ₜ E4) (V K : Set E4) (hKV : K ⊆ V)
    (v : E4 → Q) (L : E4 → F →L[ℝ] Q) (l : E4 → ℝ)
    (hv : tsupport v ⊆ K) (hL : ∀ x ∉ K, L x = 0)
    (hl : ∀ y ∉ α '' V, l y = 0)
    (x y : E4) (hx : x ∉ V) (he : α x = y) :
    v x = 0 ∧ L x = 0 ∧ l y = 0 := by
  have hxK : x ∉ K := fun h => hx (hKV h)
  have hy : y ∉ α '' V := by
    rintro ⟨z, hz, hzy⟩
    have hzx := α.injective (hzy.trans he.symm)
    exact hx (hzx ▸ hz)
  refine ⟨?_, hL x hxK, hl y hy⟩
  by_contra hne
  have hs : x ∈ Function.support v := hne
  exact hxK (hv (subset_closure hs))

/-- At an included index the two slot expansions use the same base
point. Rewrite the physical coefficients before summing in either slot. -/
private theorem included_index
    (X : Type u) (π : E4 → ℝ × X) (V : Set E4) (t : ℝ)
    (v : E4 → Q) (L : E4 → F →L[ℝ] Q)
    (r B A : ℝ × X → Fin 4 → Q) (Eₖ : Fin 4 → X → F)
    (M G H : E4 → Matrix (Fin 4) (Fin 4) ℝ) (T : E4 → Q ≃ₗᵢ[ℝ] Q)
    (hgram : ∀ z ∈ V, (M z)ᵀ * M z = t ^ 2 • G z ∧ H z * G z = 1)
    (α : E4 ≃ₜ E4) (l : E4 → ℝ) (x z y : E4)
    (hz : z ∈ V) (he : α z = y) (hp : π z = π x) :
    let W := fun a k =>
      L a (Eₖ k (π a).2) + B (π a) k * v a - v a * A (π a) k
    let R := fun a i => ∑ k, M a k i • T a (r (π a) k)
    let J := fun a i => ∑ k, M a k i • T a (W a k)
    let row := fun a => ∑ i, ∑ j, H a j i * ⟪R a i, J a j⟫_ℝ
    (∀ a ∈ V, l (α a) = row a) →
    (M z)ᵀ * M z = t ^ 2 • G z ∧ H z * G z = 1 ∧
      (∀ i, R z i = ∑ k, M z k i • T z (r (π x) k)) ∧
      (∀ j, J z j = ∑ k, M z k j • T z
        (L z (Eₖ k (π x).2) + B (π x) k * v z - v z * A (π x) k)) ∧
      l y = ∑ i, ∑ j, H z j i * ⟪R z i, J z j⟫_ℝ := by
  intro W R J row hl
  obtain ⟨hM, hH⟩ := hgram z hz
  refine ⟨hM, hH, ?_, ?_, ?_⟩
  · intro i
    change (∑ k, M z k i • T z (r (π z) k)) = _
    rw [hp]
  · intro j
    have hw : ∀ k, W z k =
        L z (Eₖ k (π x).2) + B (π x) k * v z - v z * A (π x) k := by
      intro k
      unfold W
      rw [hp]
    change (∑ k, M z k j • T z (W z k)) = _
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (fun c => M z k j • T z c) (hw k)
  · change l y = row z
    rw [← he]
    exact hl z hz

theorem every_deck_translate_uses_the_same_pointwise_uncompleted_rows :
    ∀ (P X : Type u) (W' : Set P) (q : E4 → P)
      (ξ : P → ℝ × X) (ζ : ℝ × X → F)
      (Γ : Type) [Fintype Γ] [Group Γ] (α : E4 ≃ₜ E4)
      (D V K : Set E4) (O : Γ → E4 ≃ₜ E4) (t : ℝ),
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
    let l := fun y => if α.symm y ∈ V then row (α.symm y) else 0
    (∀ p ∉ π '' K, Z p = 0) →
    (∀ y ∉ α '' V, l y = 0) ∧
    (∀ x ∈ V, l (α x) = row x) ∧
    (∀ p ∉ ξ '' W', Z p = 0) ∧
    ∀ y ∈ D,
      ((∃ δ, O δ y ∈ α '' V) →
        q y ∈ W' ∧ Z (ξ (q y)) = (t ^ 2)⁻¹ * ∑ δ, l (O δ y)) ∧
      (q y ∈ W' → Z (ξ (q y)) ≠ 0 → ∃ δ, O δ y ∈ α '' V) := by
  intro P X W' q ξ ζ Γ _ _ α D V K O t ht hKV hD hq hinj hmul hO horbit
    π χ κ v L U hv hL hU hdU r B A Eₖ M G H T hgram Z W R J row l hZ
  obtain ⟨hout, hin⟩ := cut_readings α V row
  obtain ⟨hsupp, hback⟩ := support_lift P X W' q ξ Γ α D V K O
    hKV hD hq hinj horbit Z hZ
  refine ⟨hout, hin, hsupp, ?_⟩
  intro y hy
  refine ⟨?_, hback y hy⟩
  rintro ⟨γ, x, hx, hγ⟩
  obtain ⟨hyW, hπ, htrans⟩ := translated_coordinates P X W' q ξ Γ α D V O
    hq hmul hO horbit y hy γ x hx hγ
  refine ⟨hyW, ?_⟩
  change ξ (q y) = π x at hπ
  rw [hπ]
  let z := fun δ => κ δ x
  let I := {δ : Γ | z δ ∈ V}
  let l₀ := fun δ => l (O δ y)
  have hoff : ∀ δ ∉ I, v (z δ) = 0 ∧ L (z δ) = 0 ∧ l₀ (δ * γ) = 0 := by
    intro δ hδ
    exact missing_index α V K hKV v L l hv hL hout
      (z δ) (O (δ * γ) y) hδ (htrans δ).1
  have hon : ∀ δ ∈ I,
      (M (z δ))ᵀ * M (z δ) = t ^ 2 • G (z δ) ∧
      H (z δ) * G (z δ) = 1 ∧
      (∀ i, R (z δ) i = ∑ k, M (z δ) k i • T (z δ) (r (π x) k)) ∧
      (∀ j, J (z δ) j = ∑ k, M (z δ) k j • T (z δ)
        (L (z δ) (Eₖ k (π x).2) + B (π x) k * v (z δ) -
          v (z δ) * A (π x) k)) ∧
      l₀ (δ * γ) =
        ∑ i, ∑ j, H (z δ) j i * ⟪R (z δ) i, J (z δ) j⟫_ℝ := by
    intro δ hδ
    obtain ⟨he, hp⟩ := htrans δ
    exact included_index X π V t v L r B A Eₖ M G H T hgram
      α l x (z δ) (O (δ * γ) y) hδ he hp hin
  exact one_orbit_representative_transfers_the_full_signed_test t ht Γ I
    (fun δ => M (z δ)) (fun δ => G (z δ)) (fun δ => H (z δ))
    (fun δ => T (z δ)) (r (π x)) (B (π x)) (A (π x))
    (fun k => Eₖ k (π x).2) (fun δ => v (z δ)) (fun δ => L (z δ))
    (fun δ => R (z δ)) (fun δ => J (z δ)) γ l₀
    (U (χ x)) (fderiv ℝ U (χ x)) (hU x hx) (hdU x hx) hon hoff

private theorem checkedExpected :
  ∀ (P X : Type u) (W' : Set P) (q : E4 → P)
      (ξ : P → ℝ × X) (ζ : ℝ × X → F)
      (Γ : Type) [Fintype Γ] [Group Γ] (α : E4 ≃ₜ E4)
      (D V K : Set E4) (O : Γ → E4 ≃ₜ E4) (t : ℝ),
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
    let l := fun y => if α.symm y ∈ V then row (α.symm y) else 0
    (∀ p ∉ π '' K, Z p = 0) →
    (∀ y ∉ α '' V, l y = 0) ∧
    (∀ x ∈ V, l (α x) = row x) ∧
    (∀ p ∉ ξ '' W', Z p = 0) ∧
    ∀ y ∈ D,
      ((∃ δ, O δ y ∈ α '' V) →
        q y ∈ W' ∧ Z (ξ (q y)) = (t ^ 2)⁻¹ * ∑ δ, l (O δ y)) ∧
      (q y ∈ W' → Z (ξ (q y)) ≠ 0 → ∃ δ, O δ y ∈ α '' V) := every_deck_translate_uses_the_same_pointwise_uncompleted_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryDeckTranslateUsesTheSamePointwiseUncompletedRows

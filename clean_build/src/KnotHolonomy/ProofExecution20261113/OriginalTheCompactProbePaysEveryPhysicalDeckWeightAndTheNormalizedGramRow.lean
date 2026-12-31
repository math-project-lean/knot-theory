import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow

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
open OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow
open private covariant_memLp from
  KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompactProbePaysEveryPhysicalDeckWeightAndTheNormalizedGramRow

-- The coefficient need only be continuous on the chart.  Its restriction to
-- the compact test support has a measurable bounded extension by zero.
private theorem cutoff_bound
    {V K : Set E₄} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (a : E₄ → ℝ) (ha : ContinuousOn a V) :
    AEStronglyMeasurable (K.indicator a) (volume.restrict V) ∧
      ∃ C : ℝ, ∀ x, ‖K.indicator a x‖ ≤ C := by
  have hm : AEStronglyMeasurable a (volume.restrict V) :=
    ha.aestronglyMeasurable hV.measurableSet
  refine ⟨hm.indicator hK.measurableSet, ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (ha.mono hKV)
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    exact (hC x hx).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _

private theorem weighted_pair
    {V K : Set E₄} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (s : Lp ℍᵣ 2 (volume.restrict V)) (u : E₄ → ℍᵣ)
    (hu : MemLp u 2 (volume.restrict V)) (hout : ∀ x ∉ K, u x = 0)
    (a : E₄ → ℝ) (ha : ContinuousOn a V) :
    IntegrableOn (fun x => a x * ⟪s x, u x⟫_ℝ) V := by
  have hi : Integrable (fun x => ⟪s x, u x⟫_ℝ) (volume.restrict V) := by
    refine (L2.integrable_inner (𝕜 := ℝ) s (hu.toLp u)).congr ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    change ⟪s x, hu.toLp u x⟫_ℝ = ⟪s x, u x⟫_ℝ
    change hu.toLp u x = u x at hx
    rw [hx]
  obtain ⟨hm, C, hC⟩ := cutoff_bound hV hK hKV a ha
  have hb : ∀ᵐ x ∂volume.restrict V, ‖K.indicator a x‖ ≤ C :=
    Eventually.of_forall hC
  refine (hi.bdd_mul hm hb).congr (Eventually.of_forall fun x => ?_)
  change K.indicator a x * ⟪s x, u x⟫_ℝ = a x * ⟪s x, u x⟫_ℝ
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
  · simp [hout x hx]

-- Both the L² representative and the pointwise vanishing statement concern
-- the same derivative, including the order of the two quaternion products.
private theorem probe_entries
    {V : Set E₄} (hV : IsOpen V)
    (Ac Bc : Fin 4 → E₄ → ℍᵣ) (φ : E₄ → ℍᵣ)
    (hA : ∀ i, ContinuousOn (Ac i) V)
    (hB : ∀ i, ContinuousOn (Bc i) V)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let u := fun (j : Fin 4) (x : E₄) =>
      fderiv ℝ φ x (e j) + Bc j x * φ x - φ x * Ac j x
    ∀ j, MemLp (u j) 2 (volume.restrict V) ∧
      ∀ x ∉ tsupport φ, u j x = 0 := by
  intro e u j
  refine ⟨covariant_memLp hV (Ac j) (Bc j) (hA j) (hB j)
    (e j) φ hφ hk hs, ?_⟩
  intro x hx
  simp [u, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]

-- Distribute a scalar density through both finite sums before changing
-- representatives.  The row convention is H[j,i] for the pair (i,j).
private theorem gram_eq
    (H : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ)
    (S U R J : Fin 4 → ℍᵣ)
    (hS : ∀ i, S i = R i) (hJ : ∀ j, J j = U j) :
    (∑ i, ∑ j, a * H j i * ⟪S i, U j⟫_ℝ) =
      a * ∑ i, ∑ j, H j i * ⟪R i, J j⟫_ℝ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hS i, hJ j, mul_assoc]

private theorem gram_ae
    {V : Set E₄} (H : E₄ → Matrix (Fin 4) (Fin 4) ℝ)
    (s : Fin 4 → Lp ℍᵣ 2 (volume.restrict V)) (u : Fin 4 → E₄ → ℍᵣ)
    (R J : E₄ → Fin 4 → ℍᵣ)
    (hR : ∀ i, ∀ᵐ x ∂volume.restrict V, s i x = R x i)
    (hJ : ∀ᵐ x ∂volume.restrict V, ∀ j, J x j = u j x) :
    ∀ᵐ x ∂volume.restrict V, ∀ a : ℝ,
      (∑ i, ∑ j, a * H x j i * ⟪s i x, u j x⟫_ℝ) =
        a * ∑ i, ∑ j, H x j i * ⟪R x i, J x j⟫_ℝ := by
  have hall : ∀ᵐ x ∂volume.restrict V, ∀ i, s i x = R x i :=
    ae_all_iff.mpr hR
  filter_upwards [hall, hJ] with x hr hj
  intro a
  exact gram_eq (H x) a (fun i => s i x) (fun j => u j x) (R x) (J x) hr hj

private theorem sum_entries
    {V : Set E₄} (f : Fin 4 → Fin 4 → E₄ → ℝ)
    (hf : ∀ i j, IntegrableOn (f i j) V) :
    IntegrableOn (fun x => ∑ i, ∑ j, f i j x) V := by
  have hrow (i : Fin 4) :
      Integrable (fun x => ∑ j, f i j x) (volume.restrict V) :=
    integrable_finsetSum _ (fun j _ => hf i j)
  exact integrable_finsetSum _ (fun i _ => hrow i)

-- A single continuous density supplies every entry, the assembled sum
-- and its physical representative. In particular the latter does not
-- require a measurability hypothesis on either raw coordinate array.
private theorem weighted_gram
    {V K : Set E₄} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (H : E₄ → Matrix (Fin 4) (Fin 4) ℝ)
    (hH : ∀ i j, ContinuousOn (fun x => H x j i) V)
    (s : Fin 4 → Lp ℍᵣ 2 (volume.restrict V)) (u : Fin 4 → E₄ → ℍᵣ)
    (hu : ∀ j, MemLp (u j) 2 (volume.restrict V) ∧ ∀ x ∉ K, u j x = 0)
    (R J : E₄ → Fin 4 → ℍᵣ)
    (hR : ∀ i, ∀ᵐ x ∂volume.restrict V, s i x = R x i)
    (hJ : ∀ᵐ x ∂volume.restrict V, ∀ j, J x j = u j x)
    (a : E₄ → ℝ) (ha : ContinuousOn a V) :
    let f := fun i j x => a x * H x j i * ⟪s i x, u j x⟫_ℝ
    let t := fun x => ∑ i, ∑ j, f i j x
    let r := fun x => ∑ i, ∑ j, H x j i * ⟪R x i, J x j⟫_ℝ
    IntegrableOn (fun x => a x * r x) V ∧
    (∀ i j, IntegrableOn (f i j) V) ∧
    IntegrableOn t V ∧
    (∫ x in V, t x) = ∫ x in V, a x * r x := by
  intro f t r
  have hf (i j : Fin 4) : IntegrableOn (f i j) V :=
    weighted_pair hV hK hKV (s i) (u j) (hu j).1 (hu j).2
      (fun x => a x * H x j i) (ha.mul (hH i j))
  have ht : Integrable t (volume.restrict V) :=
    sum_entries f hf
  have he : t =ᵐ[volume.restrict V] fun x => a x * r x := by
    filter_upwards [gram_ae H s u R J hR hJ] with x hx
    exact hx (a x)
  exact ⟨ht.congr he, hf, ht, integral_congr_ae he⟩

theorem the_compact_probe_pays_every_physical_deck_weight_and_the_normalized_gram_row :
  ∀ (V : Set E₄), IsOpen V →
    let τ := volume.restrict V
    ∀ (Γ : Type) [Fintype Γ] (c : Γ → E₄ → ℝ)
      (H : E₄ → Matrix (Fin 4) (Fin 4) ℝ)
      (Ac Bc : Fin 4 → E₄ → ℍᵣ) (φ : E₄ → ℍᵣ),
      (∀ δ, ContinuousOn (c δ) V) →
      (∀ i j, ContinuousOn (fun x => H x j i) V) →
      (∀ i, ContinuousOn (Ac i) V) →
      (∀ i, ContinuousOn (Bc i) V) →
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let u := fun (j : Fin 4) (x : E₄) =>
        fderiv ℝ φ x (e j) + Bc j x * φ x - φ x * Ac j x
      let D := fun x => ∑ δ, c δ x
      let g := fun i j x => D x / D 0 * H x j i
      ∀ (s : Fin 4 → Lp ℍᵣ 2 τ) (R J : E₄ → Fin 4 → ℍᵣ),
        (∀ i, ∀ᵐ x ∂τ, s i x = R x i) →
        (∀ᵐ x ∂τ, ∀ j, J x j = u j x) →
        let row := fun x => ∑ i, ∑ j, H x j i * ⟪R x i, J x j⟫_ℝ
        let test := fun x => ∑ i, ∑ j, g i j x * ⟪s i x, u j x⟫_ℝ
        (∀ δ, IntegrableOn (fun x => c δ x * row x) V) ∧
        (∀ i j, IntegrableOn (fun x => g i j x * ⟪s i x, u j x⟫_ℝ) V) ∧
        IntegrableOn test V ∧
        (∫ x, test x ∂τ) = ∫ x in V, D x / D 0 * row x := by
  intro V hV τ Γ _ c H Ac Bc φ hc hH hA hB hφ hk hs e u D g s R J hR hJ row test
  have hu : ∀ j, MemLp (u j) 2 τ ∧ ∀ x ∉ tsupport φ, u j x = 0 :=
    probe_entries hV Ac Bc φ hA hB hφ hk hs
  have hK : IsCompact (tsupport φ) := hk
  have hdeck (δ : Γ) : IntegrableOn (fun x => c δ x * row x) V :=
    (weighted_gram hV hK hs H hH s u hu R J hR hJ (c δ) (hc δ)).1
  have hD : ContinuousOn D V :=
    continuousOn_finsetSum Finset.univ (fun δ _ => hc δ)
  have hnorm : ContinuousOn (fun x => D x / D 0) V :=
    hD.div_const (D 0)
  have htest :
      (∀ i j, IntegrableOn (fun x => g i j x * ⟪s i x, u j x⟫_ℝ) V) ∧
      IntegrableOn test V ∧
      (∫ x, test x ∂τ) = ∫ x in V, D x / D 0 * row x :=
    (weighted_gram hV hK hs H hH s u hu R J hR hJ
      (fun x => D x / D 0) hnorm).2
  exact ⟨hdeck, htest⟩

private theorem checkedExpected :
  ∀ (V : Set E₄), IsOpen V →
    let τ := volume.restrict V
    ∀ (Γ : Type) [Fintype Γ] (c : Γ → E₄ → ℝ)
      (H : E₄ → Matrix (Fin 4) (Fin 4) ℝ)
      (Ac Bc : Fin 4 → E₄ → ℍᵣ) (φ : E₄ → ℍᵣ),
      (∀ δ, ContinuousOn (c δ) V) →
      (∀ i j, ContinuousOn (fun x => H x j i) V) →
      (∀ i, ContinuousOn (Ac i) V) →
      (∀ i, ContinuousOn (Bc i) V) →
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let u := fun (j : Fin 4) (x : E₄) =>
        fderiv ℝ φ x (e j) + Bc j x * φ x - φ x * Ac j x
      let D := fun x => ∑ δ, c δ x
      let g := fun i j x => D x / D 0 * H x j i
      ∀ (s : Fin 4 → Lp ℍᵣ 2 τ) (R J : E₄ → Fin 4 → ℍᵣ),
        (∀ i, ∀ᵐ x ∂τ, s i x = R x i) →
        (∀ᵐ x ∂τ, ∀ j, J x j = u j x) →
        let row := fun x => ∑ i, ∑ j, H x j i * ⟪R x i, J x j⟫_ℝ
        let test := fun x => ∑ i, ∑ j, g i j x * ⟪s i x, u j x⟫_ℝ
        (∀ δ, IntegrableOn (fun x => c δ x * row x) V) ∧
        (∀ i j, IntegrableOn (fun x => g i j x * ⟪s i x, u j x⟫_ℝ) V) ∧
        IntegrableOn test V ∧
        (∫ x, test x ∂τ) = ∫ x in V, D x / D 0 * row x := the_compact_probe_pays_every_physical_deck_weight_and_the_normalized_gram_row

end KnotHolonomy.ProofExecution20261113.OriginalTheCompactProbePaysEveryPhysicalDeckWeightAndTheNormalizedGramRow

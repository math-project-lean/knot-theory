import KnotHolonomy.ProofExecution20261113.OriginalEscapingMassHasAUnitStripWithPolynomialGrowthAndVanishingRelativeForcing
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped _root_.Topology BigOperators Classical
set_option maxHeartbeats 790000000
set_option maxRecDepth 128000
set_option synthInstance.maxHeartbeats 1800000
open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalEscapingMassHasAUnitStripWithPolynomialGrowthAndVanishingRelativeForcing
set_option synthInstance.maxSize 5200
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalUnitStripControlsEveryWiderSlabOfTheActualLocalCauchySequence

universe u

private def tailSet {P : Type u} (H : P → ℝ) (k : ℕ) := {p | (k : ℝ) ≤ H p}

private def mass {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (H F : P → ℝ) (k : ℕ) := ∫ p in tailSet H k, F p ∂μ

private theorem tail_meas {P : Type u} [MeasurableSpace P] {H : P → ℝ}
    (hH : Measurable H) (k : ℕ) : MeasurableSet (tailSet H k) :=
  measurableSet_le measurable_const hH

private theorem tail_anti {P : Type u} (H : P → ℝ) : Antitone (tailSet H) := by
  intro i j hij p hp
  change (j : ℝ) ≤ H p at hp
  change (i : ℝ) ≤ H p
  exact le_trans (Nat.cast_le.mpr hij) hp

private theorem mass_props {P : Type u} [MeasurableSpace P] {μ : Measure P}
    {H F : P → ℝ} (hH : Measurable H) (hf : Integrable F μ) (hp : ∀ᵐ p ∂μ, 0 ≤ F p) :
    Antitone (mass μ H F) ∧ (∀ k, 0 ≤ mass μ H F k) ∧
      Tendsto (mass μ H F) atTop (𝓝 0) := by
  refine ⟨fun i j hij => ?_, fun k => integral_nonneg_of_ae (ae_restrict_of_ae hp), ?_⟩
  · exact setIntegral_mono_set hf.integrableOn (ae_restrict_of_ae hp)
      (Eventually.of_forall (fun _ h => tail_anti H hij h))
  · have ht := tendsto_setIntegral_of_antitone (tail_meas hH) (tail_anti H)
      (f := F) (μ := μ) ⟨0, hf.integrableOn⟩
    have he : (⋂ k, tailSet H k) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro p h
      obtain ⟨k, hk⟩ := exists_nat_gt (H p)
      exact hk.not_ge (Set.mem_iInter.mp h k)
    rw [he, setIntegral_empty] at ht
    exact ht

private theorem band_mass {P : Type u} [MeasurableSpace P] {μ : Measure P}
    {H F : P → ℝ} (hH : Measurable H) (hf : Integrable F μ)
    (k l : ℕ) (hkl : k ≤ l) :
    mass μ H F k - mass μ H F l =
      ∫ p in {p | (k : ℝ) ≤ H p ∧ H p < (l : ℝ)}, F p ∂μ := by
  have eq : {p | (k : ℝ) ≤ H p ∧ H p < (l : ℝ)} = tailSet H k \ tailSet H l := by
    ext p
    simp [tailSet, not_le]
  rw [eq, setIntegral_sdiff (tail_meas hH l) hf.integrableOn (tail_anti H hkl)]
  rfl

private theorem norm_energy {P : Type u} [MeasurableSpace P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure P} {v : P → E} (hv : MemLp v 2 μ) :
    (∫ x, ‖v x‖ ^ 2 ∂μ) = (eLpNorm v 2 μ).toReal ^ 2 := by
  let a := hv.toLp v
  calc
    _ = ∫ x, ‖a x‖ ^ 2 ∂μ := integral_congr_ae (hv.coeFn_toLp.symm.mono
      fun x hx => congrArg (fun y : E => ‖y‖ ^ 2) hx)
    _ = ∫ x, inner ℝ (a x) (a x) ∂μ := by simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ a a := (L2.inner_def a a).symm
    _ = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
    _ = _ := by rw [show ‖a‖ = _ from Lp.norm_toLp v hv]

private theorem local_bound {P : Type u} [MeasurableSpace P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure P} (z : ℕ → Lp E 2 μ) (S : Set P)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      eLpNorm (fun p => z m p - z n p) 2 (μ.restrict S) < ENNReal.ofReal ε) :
    ∃ C : ℝ, ∀ n, (∫ p in S, ‖z n p‖ ^ 2 ∂μ) ≤ C := by
  obtain ⟨N, hN⟩ := hc 1 zero_lt_one
  let ν := μ.restrict S
  let f : ℕ → P → E := fun n p => z n p
  let b (n : ℕ) := (eLpNorm (f n) 2 ν).toReal
  have hm (n : ℕ) : MemLp (f n) 2 ν := (Lp.memLp (z n)).restrict S
  have hp (n : ℕ) : 0 ≤ b n := ENNReal.toReal_nonneg
  have htail (n : ℕ) (hn : N ≤ n) : b n ≤ 1 + b N := by
    have he : eLpNorm (f n) 2 ν ≤ ENNReal.ofReal 1 + eLpNorm (f N) 2 ν := by
      calc
        _ = eLpNorm ((f n - f N) + f N) 2 ν := by rw [sub_add_cancel]
        _ ≤ _ := (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
          (add_le_add (hN n hn N le_rfl).le le_rfl)
    have ht := (hm N).eLpNorm_ne_top
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ht⟩) he
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ht, ENNReal.toReal_ofReal zero_le_one] at hh
    exact hh
  let C := ∑ k ∈ Finset.range (N+1), b k
  have hC (n : ℕ) (hn : n ≤ N) : b n ≤ C :=
    Finset.single_le_sum (f := b) (fun k _ => hp k) (Finset.mem_range.mpr (by omega))
  refine ⟨(1 + C)^2, fun n => ?_⟩
  rw [norm_energy (hm n)]
  have hle : b n ≤ 1 + C := by
    rcases le_total n N with h | h
    · exact (hC n h).trans (le_add_of_nonneg_left zero_le_one)
    · exact (htail n h).trans (add_le_add le_rfl (hC N le_rfl))
  exact pow_le_pow_left₀ (hp n) hle 2

private theorem compact_bound {P M : Type u} [MeasurableSpace P] [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure P} {q : P → M} (hq : Measurable q)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : ℕ → Lp E 2 μ)
    (hc : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        eLpNorm (fun p => z m p - z n p) 2 (μ.restrict (q ⁻¹' U)) < ENNReal.ofReal ε)
    {K : Set M} (hk : IsCompact K) {S : Set P} (hs : MeasurableSet S)
    (hsub : S ⊆ q ⁻¹' K) :
    ∃ C : ℝ, ∀ n, (∫ p in S, ‖z n p‖ ^ 2 ∂μ) ≤ C := by
  choose U ho hu hb using hc
  choose C hC using fun x => local_bound z (q ⁻¹' U x) (hb x)
  obtain ⟨T, hT⟩ := hk.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hu x⟩)
  refine ⟨∑ x ∈ T, C x, fun n => ?_⟩
  let f (p : P) := ‖z n p‖ ^ 2
  have hf : Integrable f μ := (Lp.memLp (z n)).norm.integrable_sq
  let g (x : M) := (q ⁻¹' U x).indicator f
  have hm (x : M) : MeasurableSet (q ⁻¹' U x) := hq (ho x).measurableSet
  have hi (x : M) (_ : x ∈ T) : Integrable (g x) μ := hf.indicator (hm x)
  have hg (x : M) (p : P) : 0 ≤ g x p :=
    Set.indicator_nonneg (fun y _ => sq_nonneg ‖z n y‖) p
  calc
    _ = ∫ p, S.indicator f p ∂μ := (integral_indicator hs).symm
    _ ≤ ∫ p, ∑ x ∈ T, g x p ∂μ := by
      refine integral_mono (hf.indicator hs) (integrable_finsetSum T hi) ?_
      intro p
      by_cases hp : p ∈ S
      · obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.mp (hT (hsub hp))
        have hp' : p ∈ q ⁻¹' U x := hpx
        rw [Set.indicator_of_mem hp]
        exact (show f p = g x p from (Set.indicator_of_mem hp' f).symm).le.trans
          (Finset.single_le_sum (f := fun y => g y p) (fun y _ => hg y p) hx)
      · rw [Set.indicator_of_notMem hp]
        exact Finset.sum_nonneg fun x _ => hg x p
    _ ≤ _ := by
      rw [integral_finsetSum T hi]
      refine Finset.sum_le_sum fun x _ => ?_
      unfold g
      rw [integral_indicator (hm x)]
      exact hC x n

private theorem pick_end {P : Type u} [MeasurableSpace P] {μ : Measure P}
    (side : P → Bool) (hs : MeasurableSet {p | side p = true})
    (S : ℕ → Set P) (hm : ∀ n, MeasurableSet (S n))
    (F : ℕ → P → ℝ) (hf : ∀ n, Integrable (F n) μ) :
    ∃ (e : Bool) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n,
      (∫ p in S (φ n), F (φ n) p ∂μ) ≤
        2 * (∫ p in S (φ n) ∩ {p | side p = e}, F (φ n) p ∂μ) := by
  let ok (e : Bool) (n : ℕ) := (∫ p in S n, F n p ∂μ) ≤
      2 * (∫ p in S n ∩ {p | side p = e}, F n p ∂μ)
  have either (n : ℕ) : ok true n ∨ ok false n := by
    have eq : S n ∩ {p | side p = false} = S n \ (S n ∩ {p | side p = true}) := by
      ext p
      cases h : side p <;> simp [h]
    unfold ok
    rw [eq, setIntegral_sdiff ((hm n).inter hs) (hf n).integrableOn Set.inter_subset_left]
    by_cases hh : (∫ p in S n, F n p ∂μ) ≤
        2 * (∫ p in S n ∩ {p | side p = true}, F n p ∂μ)
    · exact Or.inl hh
    · exact Or.inr (by linarith only [hh])
  by_cases ht : ∃ᶠ n in atTop, ok true n
  · exact ⟨true, extraction_of_frequently_atTop ht⟩
  · have hfalse : ∀ᶠ n in atTop, ok false n :=
      (not_frequently.mp ht).mono fun n hn => (either n).resolve_left hn
    exact ⟨false, extraction_of_frequently_atTop hfalse.frequently⟩

theorem one_and_the_same_escaping_sample_has_small_relative_curvature_and_only_polynomial_growth_of_all_original_slots :
  ∀ {P M : Type u} [MeasurableSpace P] [TopologicalSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure P) (q : P → M) (h : M → ℝ), Measurable q → Measurable h →
    (∀ r : ℝ, IsCompact {p | h p ≤ r}) →
    ∀ {ι : Type} [Fintype ι] (E : ι → Type)
      [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
      [∀ j, CompleteSpace (E j)]
      (z : ℕ → ∀ j, Lp (E j) 2 μ) (d : ℕ → P → ℝ),
      let H := fun p => h (q p)
      let F := fun n p => ∑ j, ‖z n j p‖ ^ 2
      let strip := fun (t l : ℕ) => {p | ((t-l : ℕ) : ℝ) ≤ H p ∧ H p < ((t+l+1 : ℕ) : ℝ)}
      (∀ n, Integrable (d n) μ ∧ ∀ᵐ p ∂μ, 0 ≤ d n p) →
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ n t, R ≤ t →
        (∫ p in {p | t ≤ H p}, d n p ∂μ) < ε) →
      (∀ (j : ι) (p₀ : M), ∃ U : Set M, IsOpen U ∧ p₀ ∈ U ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          eLpNorm (fun p => z m j p - z n j p) 2
            (μ.restrict (q ⁻¹' U)) < ENNReal.ofReal ε) →
      (∃ (j : ι) (δ : ℝ), 0 < δ ∧ ∃ (φ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono φ ∧
        Tendsto R atTop atTop ∧ ∀ n, ENNReal.ofReal δ ≤
          eLpNorm (z (φ n) j) 2 (μ.restrict {p | R n ≤ H p})) →
      ∀ side : P → Bool, MeasurableSet {p | side p = true} →
      ∃ (e : Bool) (σ t : ℕ → ℕ), StrictMono σ ∧ StrictMono t ∧
        ∀ i, 2*i + 2 ≤ t i ∧
          let B := ∫ p in strip (t i) 0, F (σ i) p ∂μ
          0 < B ∧
          B ≤ 2 * (∫ p in (strip (t i) 0 ∩ {p | side p = e}), F (σ i) p ∂μ) ∧
          ((i : ℝ) + 1) * (∫ p in strip (t i) i, d (σ i) p ∂μ) < B ∧
          ∀ l : ℕ, l ≤ i →
            (∫ p in strip (t i) l, F (σ i) p ∂μ) ≤
              8 * ((l : ℝ) + 1) * ((l : ℝ) + 2) * (2*(l : ℝ) + 1) * B := by
  intro P M _ _ _ _ _ μ q h hq hh hk ι _ E _ _ _ z d H F strip hd hu hc he side hs
  have hH : Measurable H := hh.comp hq
  let G (n : ℕ) (j : ι) (p : P) := ‖z n j p‖ ^ 2
  have hg (n : ℕ) (j : ι) : Integrable (G n j) μ := (Lp.memLp (z n j)).norm.integrable_sq
  have hf (n : ℕ) : Integrable (F n) μ := integrable_finsetSum Finset.univ (fun j _ => hg n j)
  have hp (n : ℕ) (p : P) : 0 ≤ F n p := Finset.sum_nonneg fun j _ => sq_nonneg _
  let a (n : ℕ) := mass μ H (F n)
  let b (n : ℕ) := mass μ H (d n)
  have ha (n : ℕ) := mass_props hH (hf n) (Eventually.of_forall (hp n))
  have hb (n : ℕ) := mass_props hH (hd n).1 (hd n).2
  have hprefix (k : ℕ) : ∃ C : ℝ, ∀ n, a n 0 - a n k ≤ C := by
    let S := {p | ((0 : ℕ) : ℝ) ≤ H p ∧ H p < (k : ℝ)}
    have hm : MeasurableSet S :=
      (measurableSet_le measurable_const hH).inter (measurableSet_lt hH measurable_const)
    have hsub : S ⊆ q ⁻¹' {x | h x ≤ (k : ℝ)} := fun _ hx => hx.2.le
    choose C hC using fun j => compact_bound hq (fun n => z n j) (hc j) (hk k) hm hsub
    refine ⟨∑ j, C j, fun n => ?_⟩
    unfold a
    rw [band_mass hH (hf n) 0 k (Nat.zero_le _)]
    change (∫ p, ∑ j, G n j p ∂μ.restrict S) ≤ _
    rw [integral_finsetSum Finset.univ (fun j _ => (hg n j).integrableOn (s := S))]
    exact Finset.sum_le_sum fun j _ => hC j n
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ k, ∀ n, b n k < ε := by
    obtain ⟨R, _, hR⟩ := hu ε hε
    obtain ⟨k, hk'⟩ := exists_nat_gt R
    exact ⟨k, fun n => hR n k hk'.le⟩
  have hescape : ∃ δ : ℝ, 0 < δ ∧ ∀ k N : ℕ, ∃ n ≥ N, δ ≤ a n k := by
    obtain ⟨j, δ, hδ, φ, R, hφ, hR, hnorm⟩ := he
    refine ⟨δ^2, by positivity, fun k N => ?_⟩
    obtain ⟨n, hn, hn'⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop N)).and
      (hR.eventually (eventually_ge_atTop (k : ℝ)))).exists
    refine ⟨φ n, hn, ?_⟩
    let S := {p | R n ≤ H p}
    have hsub : S ⊆ tailSet H k := fun p hp' => le_trans hn' hp'
    have hm := (Lp.memLp (z (φ n) j)).restrict S
    have hle := ENNReal.toReal_mono hm.eLpNorm_ne_top (hnorm n)
    rw [ENNReal.toReal_ofReal hδ.le] at hle
    calc
      _ ≤ (eLpNorm (z (φ n) j) 2 (μ.restrict S)).toReal ^ 2 :=
        pow_le_pow_left₀ hδ.le hle 2
      _ = ∫ p in S, G (φ n) j p ∂μ := (norm_energy hm).symm
      _ ≤ ∫ p in S, F (φ n) p ∂μ := by
        refine integral_mono (hg _ _).integrableOn (hf _).integrableOn ?_
        intro p
        exact Finset.single_le_sum (f := fun l => G (φ n) l p)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := setIntegral_mono_set (hf _).integrableOn
        (ae_restrict_of_ae (Eventually.of_forall (hp (φ n)))) (Eventually.of_forall fun _ h => hsub h)
  obtain ⟨σ, t, hσ, ht, hsel⟩ :=
    escape_and_local_boundedness_select_a_single_strip_with_all_neighboring_scales_and_vanishing_relative_error
      a b ha (fun n => ⟨(hb n).1, (hb n).2.1⟩) hprefix hsmall hescape
  have hm (n : ℕ) : MeasurableSet (strip (t n) 0) :=
    (measurableSet_le measurable_const hH).inter (measurableSet_lt hH measurable_const)
  obtain ⟨e, ψ, hψ, hend⟩ := pick_end side hs (fun n => strip (t n) 0) hm
    (fun n => F (σ n)) (fun n => hf (σ n))
  refine ⟨e, σ ∘ ψ, t ∘ ψ, hσ.comp hψ, ht.comp hψ, fun i => ?_⟩
  have hi : i ≤ ψ i := hψ.id_le i
  obtain ⟨hheight, hpos, hforce, hscale⟩ := hsel (ψ i)
  let m := t (ψ i)
  let n := σ (ψ i)
  have center : a n m - a n (m+1) = ∫ p in strip m 0, F n p ∂μ := by
    simpa only [strip, Nat.sub_zero, Nat.add_zero] using band_mass hH (hf n) m (m+1) (by omega)
  refine ⟨show 2*i+2 ≤ t (ψ i) by omega, lt_of_lt_of_eq hpos center, hend i, ?_, ?_⟩
  · have hsub : strip m i ⊆ strip m (ψ i) := by
      intro p hx
      exact ⟨le_trans (Nat.cast_le.mpr (by omega : m - ψ i ≤ m - i)) hx.1,
        hx.2.trans_le (Nat.cast_le.mpr (by omega : m+i+1 ≤ m+ψ i+1))⟩
    have hle := setIntegral_mono_set (s := strip m i) (t := strip m (ψ i))
      (hd n).1.integrableOn (ae_restrict_of_ae (hd n).2) (Eventually.of_forall fun _ h => hsub h)
    have hnon : 0 ≤ ∫ p in strip m i, d n p ∂μ := integral_nonneg_of_ae (ae_restrict_of_ae (hd n).2)
    calc
      _ ≤ ((ψ i : ℝ)+1) * (∫ p in strip m (ψ i), d n p ∂μ) :=
        mul_le_mul (add_le_add (Nat.cast_le.mpr hi) le_rfl) hle hnon (by positivity)
      _ = ((ψ i : ℝ)+1) * (b n (m - ψ i) - b n (m + ψ i + 1)) :=
        congrArg (((ψ i : ℝ)+1) * ·) (band_mass hH (hd n).1 _ _ (by omega)).symm
      _ < a n m - a n (m+1) := hforce
      _ = _ := center
  · intro l hl
    calc
      _ = a n (m-l) - a n (m+l+1) := (band_mass hH (hf n) _ _ (by omega)).symm
      _ ≤ 8 * ((l : ℝ)+1) * ((l : ℝ)+2) * (2*(l : ℝ)+1) * (a n m - a n (m+1)) :=
        hscale l (hl.trans hi)
      _ = _ := by rw [center]; rfl

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalUnitStripControlsEveryWiderSlabOfTheActualLocalCauchySequence

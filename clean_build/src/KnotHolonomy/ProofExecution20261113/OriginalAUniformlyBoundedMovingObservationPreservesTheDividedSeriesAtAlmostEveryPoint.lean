import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.L2Space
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
open MeasureTheory Filter Set
open scoped _root_.Topology ENNReal NNReal BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAUniformlyBoundedMovingObservationPreservesTheDividedSeriesAtAlmostEveryPoint

universe u v

private theorem realize_partial_sums
    {X : Type u} {E : Type v} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X}
    (a : ℕ → ℝ) (H : ℕ → Lp E 2 μ) (f : Lp E 2 μ)
    (hs : HasSum (fun i => a i • H i) f) :
    ∀ᵐ x ∂μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun k => ∑ i ∈ Finset.range (s k), a i • H i x)
        atTop (𝓝 (f x)) := by
  let t : ℕ → Lp E 2 μ := fun i => a i • H i
  let P : ℕ → Lp E 2 μ := fun L => ∑ i ∈ Finset.range L, t i
  have hP : Tendsto P atTop (𝓝 f) := hs.tendsto_sum_nat
  obtain ⟨s, hmono, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae
  have hsm (i : ℕ) : ∀ᵐ x ∂μ, t i x = a i • H i x :=
    Lp.coeFn_smul (a i) (H i)
  have hfin (L : ℕ) :
      ∀ᵐ x ∂μ, P L x = ∑ i ∈ Finset.range L, t i x :=
    Lp.coeFn_fun_finsetSum (Finset.range L) t
  filter_upwards [hlim, ae_all_iff.mpr hsm, ae_all_iff.mpr hfin]
    with x hx htx hPx
  refine ⟨s, hmono, ?_⟩
  have heq :
      (fun k => P (s k) x) =
        (fun k => ∑ i ∈ Finset.range (s k), a i • H i x) := by
    funext k
    rw [hPx (s k)]
    exact Finset.sum_congr rfl fun i _ => htx i
  rw [← heq]
  exact hx

private theorem divided_budget
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ → ℝ) (b : lp (fun _ : ℕ => ℝ) 1)
    (H : ℕ → ℕ → E) (C : ℝ)
    (hc : ∀ i, 0 < c i)
    (hH : ∀ n i, ‖H n i‖ ≤ C * c i) :
    Summable (fun i => C * ‖b i‖) ∧
      ∀ n i, ‖(b i / c i) • H n i‖ ≤ C * ‖b i‖ := by
  have hb : Summable (fun i => ‖b i‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (lp.memℓp b).summable (by norm_num)
  refine ⟨hb.mul_left C, ?_⟩
  intro n i
  rw [norm_smul]
  calc
    ‖b i / c i‖ * ‖H n i‖
        ≤ ‖b i / c i‖ * (C * c i) :=
      mul_le_mul_of_nonneg_left (hH n i) (norm_nonneg _)
    _ = ‖b i‖ / c i * (C * c i) := by
      rw [norm_div, Real.norm_of_nonneg (hc i).le]
    _ = C * (‖b i‖ / c i * c i) := by ring
    _ = C * ‖b i‖ := by rw [div_mul_cancel₀ _ (hc i).ne']

private theorem uniform_partial_error
    {E : Type v} [NormedAddCommGroup E]
    (t : ℕ → ℕ → E) (f : ℕ → E) (r : ℕ → ℝ)
    (hr : Summable r)
    (hb : ∀ n i, ‖t n i‖ ≤ r i)
    (hlim : ∀ n, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun k => ∑ i ∈ Finset.range (s k), t n i)
        atTop (𝓝 (f n))) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ n,
      ‖f n - ∑ i ∈ Finset.range K, t n i‖ ≤ δ := by
  intro δ hδ
  let R : ℕ → ℝ := fun L => ∑ i ∈ Finset.range L, r i
  let P : ℕ → ℕ → E := fun n L => ∑ i ∈ Finset.range L, t n i
  have hR : CauchySeq R := hr.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hR δ hδ
  refine ⟨K, ?_⟩
  intro n
  have hfinite (L : ℕ) (hL : K ≤ L) :
      ‖P n L - P n K‖ ≤ δ := by
    have hincl : Finset.range K ⊆ Finset.range L :=
      Finset.range_mono hL
    let S := Finset.range L \ Finset.range K
    have hdiff : P n L - P n K = ∑ i ∈ S, t n i := by
      apply sub_eq_iff_eq_add.mpr
      exact (Finset.sum_sdiff hincl).symm
    have hreal : ∑ i ∈ S, r i = R L - R K := by
      apply eq_sub_iff_add_eq.mpr
      exact Finset.sum_sdiff hincl
    have hclose : dist (R L) (R K) < δ := hK L hL K le_rfl
    rw [Real.dist_eq] at hclose
    calc
      ‖P n L - P n K‖ = ‖∑ i ∈ S, t n i‖ := by rw [hdiff]
      _ ≤ ∑ i ∈ S, ‖t n i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, r i := Finset.sum_le_sum fun i _ => hb n i
      _ = R L - R K := hreal
      _ ≤ |R L - R K| := le_abs_self _
      _ ≤ δ := hclose.le
  obtain ⟨s, hs, hsub⟩ := hlim n
  have hp : Tendsto (fun k => P n (s k)) atTop (𝓝 (f n)) := hsub
  have hdiff :
      Tendsto (fun k => P n (s k) - P n K) atTop (𝓝 (f n - P n K)) :=
    hp.sub tendsto_const_nhds
  refine le_of_tendsto hdiff.norm ?_
  filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop K)]
    with k hk
  exact hfinite (s k) hk

private theorem finite_observations
    {E : Type v} {G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ → E →L[ℝ] G) (a : ℕ → ℝ) (H : ℕ → ℕ → E)
    (hatom : ∀ i, CauchySeq (fun n => J n (H n i))) (K : ℕ) :
    CauchySeq (fun n => J n (∑ i ∈ Finset.range K, a i • H n i)) := by
  have hterm (i : ℕ) :
      CauchySeq (fun n => a i • J n (H n i)) := by
    have hu : UniformContinuous (fun y : G => a i • y) :=
      uniformContinuous_const_smul (a i)
    exact hu.comp_cauchySeq (hatom i)
  have hprefix (L : ℕ) :
      CauchySeq (fun n => ∑ i ∈ Finset.range L, a i • J n (H n i)) := by
    induction L with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact cauchySeq_const (0 : G)
    | succ L ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hterm L)
  have heq :
      (fun n => J n (∑ i ∈ Finset.range K, a i • H n i)) =
        (fun n => ∑ i ∈ Finset.range K, a i • J n (H n i)) := by
    funext n
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (J n) (a i) (H n i)
  rw [heq]
  exact hprefix K

private theorem observed_limit
    {E : Type v} {G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ → E →L[ℝ] G) (D : ℝ) (hD : 0 ≤ D)
    (hJ : ∀ n y, ‖J n y‖ ≤ D * ‖y‖)
    (P : ℕ → ℕ → E) (f : ℕ → E)
    (herr : ∀ δ : ℝ, 0 < δ → ∃ K, ∀ n, ‖f n - P K n‖ ≤ δ)
    (hfinite : ∀ K, CauchySeq (fun n => J n (P K n))) :
    CauchySeq (fun n => J n (f n)) := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  have hd : 0 < D + 1 := by linarith
  have hthird : 0 < ε / 3 := by linarith
  let δ := (ε / 3) / (D + 1)
  have hδ : 0 < δ := div_pos hthird hd
  have hscale : D * δ ≤ ε / 3 := by
    calc
      D * δ ≤ (D + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 3 := mul_div_cancel₀ _ hd.ne'
  obtain ⟨K, hK⟩ := herr δ hδ
  let A := fun n => J n (f n)
  let B := fun n => J n (P K n)
  have hab (n : ℕ) : dist (A n) (B n) ≤ ε / 3 := by
    rw [dist_eq_norm]
    change ‖J n (f n) - J n (P K n)‖ ≤ ε / 3
    rw [← map_sub]
    calc
      ‖J n (f n - P K n)‖ ≤ D * ‖f n - P K n‖ := hJ n _
      _ ≤ D * δ := mul_le_mul_of_nonneg_left (hK n) hD
      _ ≤ ε / 3 := hscale
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hfinite K) (ε / 3) hthird
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hmid : dist (B m) (B n) < ε / 3 := hN m hm n hn
  have hlast : dist (B n) (A n) ≤ ε / 3 := by
    rw [dist_comm]
    exact hab n
  calc
    dist (A m) (A n) ≤ dist (A m) (B m) + dist (B m) (A n) :=
      dist_triangle _ _ _
    _ ≤ dist (A m) (B m) + (dist (B m) (B n) + dist (B n) (A n)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by linarith [hab m]

theorem a_single_full_measure_set_suffices_for_all_uniformly_bounded_moving_reads_of_the_divided_series :
  ∀ {X : Type u} {E : Type v} {G : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (c : ℕ → ℝ) (b : lp (fun _ : ℕ => ℝ) 1)
    (H : ℕ → ℕ → Lp E 2 μ) (f : ℕ → Lp E 2 μ) (C : ℝ),
    0 ≤ C → (∀ i, 0 < c i) →
    (∀ n i, ∀ᵐ x ∂μ, ‖H n i x‖ ≤ C * c i) →
    (∀ n, HasSum (fun i => (b i / c i) • H n i) (f n)) →
    ∀ᵐ x ∂μ, ∀ (J : ℕ → E →L[ℝ] G) (D : ℝ),
      0 ≤ D → (∀ n y, ‖J n y‖ ≤ D * ‖y‖) →
      (∀ i, CauchySeq (fun n => J n (H n i x))) →
      CauchySeq (fun n => J n (f n x)) ∧
      ∀ U W : ℕ → E,
        Tendsto (fun n => U n + (f n x + W n)) atTop (𝓝 0) →
        CauchySeq (fun n => J n (W n)) →
        CauchySeq (fun n => J n (U n)) := by
  intro X E G _ _ _ _ _ μ c b H f C _hC hc hH hsum
  let a := fun i => b i / c i
  have hbound : ∀ᵐ x ∂μ, ∀ n i, ‖H n i x‖ ≤ C * c i :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hH n)
  have hreal : ∀ᵐ x ∂μ, ∀ n, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun k => ∑ i ∈ Finset.range (s k), a i • H n i x)
        atTop (𝓝 (f n x)) :=
    ae_all_iff.mpr fun n => realize_partial_sums a (H n) (f n) (hsum n)
  filter_upwards [hbound, hreal] with x hx hlim
  let T := fun n i => H n i x
  let F := fun n => f n x
  let P := fun K n => ∑ i ∈ Finset.range K, a i • T n i
  obtain ⟨hr, hb⟩ := divided_budget c b T C hc hx
  have herr : ∀ δ : ℝ, 0 < δ → ∃ K, ∀ n, ‖F n - P K n‖ ≤ δ :=
    uniform_partial_error (fun n i => a i • T n i) F
      (fun i => C * ‖b i‖) hr hb hlim
  intro J D hD hJ hatom
  have hprefix (K : ℕ) : CauchySeq (fun n => J n (P K n)) :=
    finite_observations J a T hatom K
  have hf : CauchySeq (fun n => J n (F n)) :=
    observed_limit J D hD hJ P F herr hprefix
  refine ⟨hf, ?_⟩
  intro U W hu hw
  let R := fun n => U n + (F n + W n)
  have ht : Tendsto R atTop (𝓝 0) := hu
  have hnorm : Tendsto (fun n => ‖R n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp ht
  have hscale : Tendsto (fun n => D * ‖R n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hnorm.const_mul D
  have hjr : Tendsto (fun n => J n (R n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hJ n (R n)) hscale
  have heq : (fun n => J n (U n)) =
      (fun n => J n (R n) + -(J n (F n) + J n (W n))) := by
    funext n
    dsimp only [R]
    rw [map_add, map_add, add_assoc, add_neg_cancel, add_zero]
  rw [heq]
  exact hjr.cauchySeq.add (hf.add hw).neg

end KnotHolonomy.ProofExecution20261113.OriginalAUniformlyBoundedMovingObservationPreservesTheDividedSeriesAtAlmostEveryPoint

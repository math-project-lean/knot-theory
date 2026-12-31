import KnotHolonomy.ProofExecution20261113.ExactHilbertBasisBoundedDiagonalMultiplier
import KnotHolonomy.ProofExecution20261113.SameSpectralPolynomialCountHeatSeriesSummable
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameHeatHilbertTraceAndKernelLimit

universe u v w

open Set Filter LinearMap Module Complex Submodule
open scoped Topology ENNReal InnerProductSpace NNReal BigOperators

private theorem finset_cauchy_schwarz {α : Type*} (s : Finset α) (x y : α → ℝ) :
    (∑ i ∈ s, x i * y i) ^ 2 ≤ (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i * y j - x j * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hid :
      (∑ i ∈ s, ∑ j ∈ s, (x i * y j - x j * y i) ^ 2) =
        2 * ((∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i ^ 2) - (∑ i ∈ s, x i * y i) ^ 2) := by
    have hsq : ∀ i j : α,
        (x i * y j - x j * y i) ^ 2 =
          x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2 - 2 * ((x i * y i) * (x j * y j)) := by
      intro i j
      ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private theorem hilbertBasis_hasSum_norm_inner_sq
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : Type w) (f : HilbertBasis J ℂ H) (u : H) :
    HasSum (fun k : J => ‖inner ℂ (f k) u‖ ^ 2) (‖u‖ ^ 2) := by
  have h := (f.hasSum_inner_mul_inner u u).mapL Complex.reCLM
  have hterm : ∀ k : J,
      Complex.reCLM (inner ℂ u (f k) * inner ℂ (f k) u) = ‖inner ℂ (f k) u‖ ^ 2 := by
    intro k
    change Complex.re (inner ℂ u (f k) * inner ℂ (f k) u) = ‖inner ℂ (f k) u‖ ^ 2
    rw [← inner_conj_symm u (f k), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum : Complex.reCLM (inner ℂ u u) = ‖u‖ ^ 2 := by
    change Complex.re (inner ℂ u u) = ‖u‖ ^ 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) u
  simpa only [hterm, hsum] using h

private theorem hilbertBasis_summable_norm_inner_mul_inner
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : Type w) (f : HilbertBasis J ℂ H) (u v : H) :
    Summable (fun k : J => ‖inner ℂ (f k) u‖ * ‖inner ℂ (f k) v‖) ∧
    (∑' k : J, ‖inner ℂ (f k) u‖ * ‖inner ℂ (f k) v‖) ≤ ‖u‖ * ‖v‖ := by
  have hu := hilbertBasis_hasSum_norm_inner_sq H J f u
  have hv := hilbertBasis_hasSum_norm_inner_sq H J f v
  have hNonneg : 0 ≤ fun k : J => ‖inner ℂ (f k) u‖ * ‖inner ℂ (f k) v‖ :=
    fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hFin : ∀ s : Finset J,
      ∑ k ∈ s, ‖inner ℂ (f k) u‖ * ‖inner ℂ (f k) v‖ ≤ ‖u‖ * ‖v‖ := by
    intro s
    have hcs := finset_cauchy_schwarz s (fun k => ‖inner ℂ (f k) u‖) (fun k => ‖inner ℂ (f k) v‖)
    have hsu : ∑ k ∈ s, ‖inner ℂ (f k) u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      sum_le_hasSum s (fun k _ => sq_nonneg _) hu
    have hsv : ∑ k ∈ s, ‖inner ℂ (f k) v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      sum_le_hasSum s (fun k _ => sq_nonneg _) hv
    have hsq : (∑ k ∈ s, ‖inner ℂ (f k) u‖ * ‖inner ℂ (f k) v‖) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      calc
        (∑ k ∈ s, ‖inner ℂ (f k) u‖ * ‖inner ℂ (f k) v‖) ^ 2
          ≤ (∑ k ∈ s, ‖inner ℂ (f k) u‖ ^ 2) * (∑ k ∈ s, ‖inner ℂ (f k) v‖ ^ 2) := hcs
        _ ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul hsu hsv (Finset.sum_nonneg fun k _ => sq_nonneg _) (sq_nonneg _)
        _ = (‖u‖ * ‖v‖) ^ 2 := by ring
    have hsum_nn : 0 ≤ ∑ k ∈ s, ‖inner ℂ (f k) u‖ * ‖inner ℂ (f k) v‖ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hprod_nn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    by_contra hlt
    have hlt' : ‖u‖ * ‖v‖ < ∑ k ∈ s, ‖inner ℂ (f k) u‖ * ‖inner ℂ (f k) v‖ := lt_of_not_ge hlt
    nlinarith
  exact ⟨summable_of_sum_le hNonneg hFin, Real.tsum_le_of_sum_le hNonneg hFin⟩

private theorem tendsto_tsum_zero_of_dominated
    {I : Type v} (v : ℝ → I → ℂ) (g : I → ℝ)
    (hg_nn : ∀ i : I, 0 ≤ g i)
    (hg : Summable g)
    (hbound : ∀ᶠ t : ℝ in atTop, ∀ i : I, ‖v t i‖ ≤ g i)
    (hlim : ∀ i : I, Tendsto (fun t : ℝ => v t i) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => ∑' i : I, v t i) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hhas : Tendsto (fun s : Finset I => ∑ i ∈ s, g i) atTop (𝓝 (∑' i : I, g i)) := hg.hasSum
  have hclose : ∀ᶠ s : Finset I in atTop, dist (∑ i ∈ s, g i) (∑' i : I, g i) < ε / 2 :=
    hhas (Metric.ball_mem_nhds _ hε2)
  obtain ⟨s₀, hs₀⟩ := hclose.exists
  have htail_lt : (∑' i : I, g i) - ∑ i ∈ s₀, g i < ε / 2 := by
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hg.sum_le_tsum s₀ (fun i _ => hg_nn i)))] at hs₀
    exact hs₀
  have hfin_lim : Tendsto (fun t : ℝ => ∑ i ∈ s₀, v t i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s₀ (fun i _ => hlim i)
  have hfin_ev : ∀ᶠ t : ℝ in atTop, ‖∑ i ∈ s₀, v t i‖ < ε / 2 := by
    filter_upwards [hfin_lim (Metric.ball_mem_nhds 0 hε2)] with t ht
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using ht
  have hev : ∀ᶠ t : ℝ in atTop, dist (∑' i : I, v t i) 0 < ε := by
    filter_upwards [hbound, hfin_ev] with t hbt hft
    rw [dist_zero_right]
    let gHead : I → ℝ := fun i => if i ∈ s₀ then g i else 0
    let gTail : I → ℝ := fun i => if i ∈ s₀ then 0 else g i
    have hgHead_sum : Summable gHead :=
      summable_of_ne_finset_zero (s := s₀) (fun i hi => by simp [gHead, hi])
    have hgTail_sum : Summable gTail := by
      refine hg.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
      · by_cases hi : i ∈ s₀ <;> simp [gTail, hi, hg_nn i]
      · by_cases hi : i ∈ s₀ <;> simp [gTail, hi, hg_nn i]
    have hgHead_eq : ∑' i : I, gHead i = ∑ i ∈ s₀, g i := by
      rw [tsum_eq_sum (s := s₀) (fun i hi => by simp [gHead, hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [gHead, hi]
    have hg_split : (∑' i : I, gHead i) + (∑' i : I, gTail i) = ∑' i : I, g i := by
      rw [← hgHead_sum.tsum_add hgTail_sum]
      congr 1
      funext i
      by_cases hi : i ∈ s₀ <;> simp [gHead, gTail, hi]
    have hgTail_lt : ∑' i : I, gTail i < ε / 2 := by
      linarith [hgHead_eq, hg_split, htail_lt]
    let vHead : I → ℂ := fun i => if i ∈ s₀ then v t i else 0
    let vTail : I → ℂ := fun i => if i ∈ s₀ then 0 else v t i
    have hvHead_sum : Summable vHead :=
      summable_of_ne_finset_zero (s := s₀) (fun i hi => by simp [vHead, hi])
    have hvTail_norm_sum : Summable (fun i : I => ‖vTail i‖) := by
      refine hgTail_sum.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
      by_cases hi : i ∈ s₀
      · simp [vTail, gTail, hi]
      · simp [vTail, gTail, hi, hbt i]
    have hvTail_sum : Summable vTail := Summable.of_norm hvTail_norm_sum
    have hvHead_eq : ∑' i : I, vHead i = ∑ i ∈ s₀, v t i := by
      rw [tsum_eq_sum (s := s₀) (fun i hi => by simp [vHead, hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [vHead, hi]
    have hv_split : ∑' i : I, v t i = (∑' i : I, vHead i) + (∑' i : I, vTail i) := by
      rw [← hvHead_sum.tsum_add hvTail_sum]
      congr 1
      funext i
      by_cases hi : i ∈ s₀ <;> simp [vHead, vTail, hi]
    have hvTail_le : ‖∑' i : I, vTail i‖ ≤ ∑' i : I, gTail i := by
      calc
        ‖∑' i : I, vTail i‖ ≤ ∑' i : I, ‖vTail i‖ := norm_tsum_le_tsum_norm hvTail_norm_sum
        _ ≤ ∑' i : I, gTail i :=
          hvTail_norm_sum.tsum_le_tsum (fun i => by
            by_cases hi : i ∈ s₀
            · simp [vTail, gTail, hi]
            · simp [vTail, gTail, hi, hbt i]) hgTail_sum
    calc
      ‖∑' i : I, v t i‖ = ‖(∑ i ∈ s₀, v t i) + (∑' i : I, vTail i)‖ := by rw [hv_split, hvHead_eq]
      _ ≤ ‖∑ i ∈ s₀, v t i‖ + ‖∑' i : I, vTail i‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hft (hvTail_le.trans_lt hgTail_lt)
      _ = ε := add_halves ε
  exact Filter.eventually_atTop.mp hev

theorem original_same_positive_diagonal_has_absolute_rank_one_sum :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (a : I → ℝ) (K : H →L[ℂ] H),
    (∀ i : I, 0 ≤ a i) → Summable a →
    (∀ (x : H) (i : I), b.repr (K x) i = (a i : ℂ) * b.repr x i) →
    HasSum (fun i : I => (a i : ℂ) • ((innerSL ℂ (b i)).smulRight (b i))) K ∧
    Summable (fun i : I => ‖(a i : ℂ) • ((innerSL ℂ (b i)).smulRight (b i))‖) ∧
    (∑' i : I, ‖(a i : ℂ) • ((innerSL ℂ (b i)).smulRight (b i))‖) = ∑' i : I, a i := by
  classical
  intro H _ _ _ I b a K ha ha_sum hK
  let R : I → H →L[ℂ] H := fun i => (a i : ℂ) • ((innerSL ℂ (b i)).smulRight (b i))
  have hR_norm : ∀ i : I, ‖R i‖ = a i := by
    intro i
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    let P : H →L[ℂ] H := (innerSL ℂ (b i)).smulRight (b i)
    have hP_norm : ‖P‖ = 1 := by
      apply le_antisymm
      · refine P.opNorm_le_bound zero_le_one fun x => ?_
        change ‖inner ℂ (b i) x • b i‖ ≤ 1 * ‖x‖
        rw [norm_smul, hbi, mul_one, one_mul]
        simpa only [hbi, one_mul] using norm_inner_le_norm (b i) x
      · have hle : ‖P (b i)‖ ≤ ‖P‖ * ‖b i‖ := P.le_opNorm (b i)
        have hPbi : P (b i) = b i := by
          change inner ℂ (b i) (b i) • b i = b i
          rw [orthonormal_iff_ite.mp b.orthonormal i i]
          simp
        rw [hPbi, hbi, mul_one] at hle
        exact hle
    change ‖(a i : ℂ) • P‖ = a i
    rw [norm_smul, Complex.norm_of_nonneg (ha i), hP_norm, mul_one]
  have hR_coord : ∀ (x : H) (i j : I),
      b.repr (R i x) j = if j = i then (a j : ℂ) * b.repr x j else 0 := by
    intro x i j
    rw [b.repr_apply_apply]
    have hRx : R i x = ((a i : ℂ) * inner ℂ (b i) x) • b i := by
      simp only [R, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        smul_smul]
    rw [hRx, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j i]
    by_cases h : j = i
    · subst h
      simp [← b.repr_apply_apply]
    · simp [h]
  have hHasSum : HasSum R K := by
    change Tendsto (fun s : Finset I => ∑ i ∈ s, R i) atTop (𝓝 K)
    apply tendsto_sub_nhds_zero_iff.mp
    have hRemBound : ∀ s : Finset I,
        ‖(∑ i ∈ s, R i) - K‖ ≤ (∑' i : I, a i) - ∑ i ∈ s, a i := by
      intro s
      let C : ℝ := (∑' i : I, a i) - ∑ i ∈ s, a i
      have hC_nn : 0 ≤ C := sub_nonneg.mpr (ha_sum.sum_le_tsum s (fun i _ => ha i))
      let k : I → ℂ := fun j => if j ∈ s then 0 else (a j : ℂ)
      have hk : ∀ j : I, ‖k j‖ ≤ C := by
        intro j
        by_cases hj : j ∈ s
        · simp [k, hj, hC_nn]
        · have hkj : ‖k j‖ = a j := by
            simp [k, hj, ha j]
          rw [hkj]
          have hins : ∑ i ∈ insert j s, a i ≤ ∑' i : I, a i :=
            ha_sum.sum_le_tsum (insert j s) (fun i _ => ha i)
          rw [Finset.sum_insert hj] at hins
          linarith
      obtain ⟨A, hANorm, _, _, _, hAUniq⟩ :=
        ExactHilbertBasisBoundedDiagonalMultiplier.original_hilbert_exact_bounded_diagonal_multiplier
          H I b k C hC_nn hk
      have hSubEq : K - ∑ i ∈ s, R i = A := by
        apply hAUniq (K - ∑ i ∈ s, R i)
        intro x j
        let Φ : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ (b j)).comp (ContinuousLinearMap.apply ℂ H x)
        have hΦ : ∀ L : H →L[ℂ] H, Φ L = b.repr (L x) j := by
          intro L
          change inner ℂ (b j) (L x) = b.repr (L x) j
          exact (b.repr_apply_apply (L x) j).symm
        have hSumCoord : b.repr ((∑ i ∈ s, R i) x) j = if j ∈ s then (a j : ℂ) * b.repr x j else 0 := by
          rw [← hΦ (∑ i ∈ s, R i), map_sum]
          simp only [hΦ, hR_coord x _ j, Finset.sum_ite_eq]
        rw [_root_.sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, hK x j, hSumCoord]
        by_cases hj : j ∈ s <;> simp [k, hj]
      rw [← norm_neg, neg_sub, hSubEq]
      exact hANorm
    have hTailLim : Tendsto (fun s : Finset I => (∑' i : I, a i) - ∑ i ∈ s, a i) atTop (𝓝 0) := by
      have hsum : Tendsto (fun s : Finset I => ∑ i ∈ s, a i) atTop (𝓝 (∑' i : I, a i)) := ha_sum.hasSum
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i : I, a i)).sub hsum
    exact squeeze_zero_norm hRemBound hTailLim
  refine ⟨hHasSum, ?_, ?_⟩
  · change Summable (fun i : I => ‖R i‖)
    simpa only [hR_norm] using ha_sum
  · change (∑' i : I, ‖R i‖) = ∑' i : I, a i
    simp only [hR_norm]

theorem original_same_weighted_hilbert_trace_basis_independent :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (a : I → ℝ) (K : H →L[ℂ] H),
    (∀ i : I, 0 ≤ a i) → Summable a →
    (∀ (x : H) (i : I), b.repr (K x) i = (a i : ℂ) * b.repr x i) →
    ∀ (A : H →L[ℂ] H) (J : Type w) (f : HilbertBasis J ℂ H),
      Summable (fun ij : I × J =>
        ‖(a ij.1 : ℂ) * inner ℂ (f ij.2) (A (b ij.1)) * inner ℂ (b ij.1) (f ij.2)‖) ∧
      Summable (fun k : J => ‖inner ℂ (f k) (A (K (f k)))‖) ∧
      (∑' k : J, ‖inner ℂ (f k) (A (K (f k)))‖) ≤ ‖A‖ * (∑' i : I, a i) ∧
      (∑' k : J, inner ℂ (f k) (A (K (f k)))) =
        ∑' i : I, (a i : ℂ) * inner ℂ (b i) (A (b i)) := by
  intro H _ _ _ I b a K ha ha_sum hK A J f
  let M : I → J → ℂ := fun i k =>
    (a i : ℂ) * inner ℂ (f k) (A (b i)) * inner ℂ (b i) (f k)
  have hRow : ∀ i : I,
      Summable (fun k : J => ‖M i k‖) ∧ (∑' k : J, ‖M i k‖) ≤ ‖A‖ * a i := by
    intro i
    obtain ⟨hcs_sum, hcs_le⟩ :=
      hilbertBasis_summable_norm_inner_mul_inner H J f (A (b i)) (b i)
    have hnorm_eq : ∀ k : J,
        ‖M i k‖ = a i * (‖inner ℂ (f k) (A (b i))‖ * ‖inner ℂ (f k) (b i)‖) := by
      intro k
      simp only [M, norm_mul, Complex.norm_of_nonneg (ha i), norm_inner_symm (b i) (f k), mul_assoc]
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    have hAb : ‖A (b i)‖ ≤ ‖A‖ := by
      simpa only [hbi, mul_one] using A.le_opNorm (b i)
    refine ⟨?_, ?_⟩
    · simpa only [hnorm_eq] using hcs_sum.mul_left (a i)
    · calc
        ∑' k : J, ‖M i k‖
          = ∑' k : J, a i * (‖inner ℂ (f k) (A (b i))‖ * ‖inner ℂ (f k) (b i)‖) := by
            simp only [hnorm_eq]
        _ = a i * ∑' k : J, ‖inner ℂ (f k) (A (b i))‖ * ‖inner ℂ (f k) (b i)‖ := tsum_mul_left
        _ ≤ a i * (‖A (b i)‖ * ‖b i‖) := mul_le_mul_of_nonneg_left hcs_le (ha i)
        _ = a i * ‖A (b i)‖ := by rw [hbi, mul_one]
        _ ≤ a i * ‖A‖ := mul_le_mul_of_nonneg_left hAb (ha i)
        _ = ‖A‖ * a i := mul_comm _ _
  have hOuterNormSum : Summable (fun i : I => ∑' k : J, ‖M i k‖) :=
    (ha_sum.mul_left ‖A‖).of_nonneg_of_le
      (fun i => tsum_nonneg fun k => norm_nonneg _)
      (fun i => (hRow i).2)
  have hM_norm_sum : Summable (Function.uncurry fun i k => ‖M i k‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun i => (hRow i).1, hOuterNormSum⟩
  have hM_sum : Summable (Function.uncurry M) := Summable.of_norm hM_norm_sum
  have hM_norm_swap : Summable (fun ki : J × I => ‖M ki.2 ki.1‖) :=
    (Equiv.prodComm J I).summable_iff.mpr hM_norm_sum
  have hColNormSum : Summable (fun k : J => ∑' i : I, ‖M i k‖) := hM_norm_swap.prod
  have hRankOne :=
    (original_same_positive_diagonal_has_absolute_rank_one_sum H I b a K ha ha_sum hK).1
  have hDiag_eq : ∀ k : J, inner ℂ (f k) (A (K (f k))) = ∑' i : I, M i k := by
    intro k
    let Ψ : (H →L[ℂ] H) →L[ℂ] ℂ :=
      (innerSL ℂ (f k)).comp (A.comp (ContinuousLinearMap.apply ℂ H (f k)))
    have hΨ := hRankOne.mapL Ψ
    have hterm : ∀ i : I,
        Ψ ((a i : ℂ) • ((innerSL ℂ (b i)).smulRight (b i))) = M i k := by
      intro i
      change inner ℂ (f k) (A (((a i : ℂ) • ((innerSL ℂ (b i)).smulRight (b i))) (f k))) = M i k
      simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        map_smul, inner_smul_right, M]
      ring
    change Ψ K = ∑' i : I, M i k
    simpa only [hterm] using hΨ.tsum_eq.symm
  have hDiag_norm_le : ∀ k : J, ‖inner ℂ (f k) (A (K (f k)))‖ ≤ ∑' i : I, ‖M i k‖ := by
    intro k
    rw [hDiag_eq k]
    exact norm_tsum_le_tsum_norm (hM_norm_swap.prod_factor k)
  have hDiag_norm_sum : Summable (fun k : J => ‖inner ℂ (f k) (A (K (f k)))‖) :=
    hColNormSum.of_nonneg_of_le (fun k => norm_nonneg _) hDiag_norm_le
  refine ⟨hM_norm_sum, hDiag_norm_sum, ?_, ?_⟩
  · calc
      ∑' k : J, ‖inner ℂ (f k) (A (K (f k)))‖
        ≤ ∑' k : J, ∑' i : I, ‖M i k‖ := hDiag_norm_sum.tsum_le_tsum hDiag_norm_le hColNormSum
      _ = ∑' i : I, ∑' k : J, ‖M i k‖ := hM_norm_sum.tsum_comm
      _ ≤ ∑' i : I, (‖A‖ * a i) :=
        hOuterNormSum.tsum_le_tsum (fun i => (hRow i).2) (ha_sum.mul_left ‖A‖)
      _ = ‖A‖ * ∑' i : I, a i := tsum_mul_left
  · calc
      ∑' k : J, inner ℂ (f k) (A (K (f k)))
        = ∑' k : J, ∑' i : I, M i k := by simp only [hDiag_eq]
      _ = ∑' i : I, ∑' k : J, M i k := hM_sum.tsum_comm
      _ = ∑' i : I, (a i : ℂ) * inner ℂ (b i) (A (b i)) := by
        congr 1
        funext i
        have hM_re : ∀ k : J,
            M i k = (a i : ℂ) * (inner ℂ (b i) (f k) * inner ℂ (f k) (A (b i))) := by
          intro k
          simp only [M]
          ring
        simp only [hM_re, tsum_mul_left, f.tsum_inner_mul_inner (b i) (A (b i))]

theorem original_same_heat_trace_and_kernel_limit :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
    (P : H →ₗ.[ℂ] H) (T : ℝ≥0 → H →L[ℂ] H),
    (∀ x y : H, (x,y) ∈ P.graph ↔
      ∀ j : I, b.repr y j = (ev j : ℂ) ^ 2 * b.repr x j) →
    (∀ (t : ℝ≥0) (x : H) (j : I), b.repr (T t x) j =
      (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr x j) →
    ∀ C : ℝ, 0 ≤ C →
      (∀ N : ℕ, Set.Finite {i : I | |ev i| ≤ (N : ℝ)} ∧
        ((Set.ncard {i : I | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4) →
      ∃ G : H →L[ℂ] H,
        (∀ (x : H) (i : I), b.repr (G x) i =
          if ev i = 0 then b.repr x i else 0) ∧
        (∀ x : H, (G x, 0) ∈ P.graph) ∧
        (∀ x : H, (x, 0) ∈ P.graph → G x = x) ∧
        ∀ (A : H →L[ℂ] H) (J : Type w) (f : HilbertBasis J ℂ H),
          (∀ t : ℝ≥0, 0 < t →
            Summable (fun k : J => ‖inner ℂ (f k) (A (T t (f k)))‖) ∧
            (∑' k : J, inner ℂ (f k) (A (T t (f k)))) =
              ∑' i : I, (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) * inner ℂ (b i) (A (b i))) ∧
          Summable (fun k : J => ‖inner ℂ (f k) (A (G (f k)))‖) ∧
          (∑' k : J, inner ℂ (f k) (A (G (f k)))) =
            ∑' i : I, (if ev i = 0 then inner ℂ (b i) (A (b i)) else 0) ∧
          Tendsto (fun t : ℝ => ∑' k : J, inner ℂ (f k) (A (T t.toNNReal (f k))))
            atTop (𝓝 (∑' k : J, inner ℂ (f k) (A (G (f k))))) := by
  classical
  intro H _ _ _ I b ev P T hGraph hHeat C hC hCount
  have hHeatSum : ∀ t : ℝ, 0 < t → Summable (fun i : I => Real.exp (-t * (ev i) ^ 2)) := by
    intro t ht
    have h0 :=
      SameSpectralPolynomialCountHeatSeriesSummable.original_polynomial_spectral_count_gives_all_heat_weights_summable
        I ev C hC hCount t ht 0
    simpa only [pow_zero, one_mul] using h0
  let a0 : I → ℝ := fun i => if ev i = 0 then 1 else 0
  have ha0_nn : ∀ i : I, 0 ≤ a0 i := by
    intro i
    by_cases h : ev i = 0 <;> simp [a0, h]
  have ha0_le_exp1 : ∀ i : I, a0 i ≤ Real.exp (-1 * (ev i) ^ 2) := by
    intro i
    by_cases h : ev i = 0
    · simp [a0, h]
    · simp [a0, h, Real.exp_nonneg]
  have ha0_sum : Summable a0 :=
    (hHeatSum 1 zero_lt_one).of_nonneg_of_le ha0_nn ha0_le_exp1
  have hk0_le : ∀ i : I, ‖(a0 i : ℂ)‖ ≤ 1 := by
    intro i
    by_cases h : ev i = 0 <;> simp [a0, h]
  obtain ⟨G, _, hG_diag, _, _, _⟩ :=
    ExactHilbertBasisBoundedDiagonalMultiplier.original_hilbert_exact_bounded_diagonal_multiplier
      H I b (fun i => (a0 i : ℂ)) 1 zero_le_one hk0_le
  have hG_coeff : ∀ (x : H) (i : I), b.repr (G x) i = if ev i = 0 then b.repr x i else 0 := by
    intro x i
    rw [hG_diag x i]
    by_cases h : ev i = 0 <;> simp [a0, h]
  refine ⟨G, hG_coeff, ?_, ?_, ?_⟩
  · intro x
    apply (hGraph (G x) 0).mpr
    intro j
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, hG_coeff x j]
    by_cases h : ev j = 0 <;> simp [h]
  · intro x hx
    apply b.repr.injective
    apply lp.ext
    funext j
    rw [hG_coeff x j]
    have hj := (hGraph x 0).mp hx j
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply] at hj
    by_cases h : ev j = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hev_ne : (ev j : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h)
      exact (mul_eq_zero.mp hj.symm).resolve_left hev_ne |>.symm
  · intro A J f
    have hTraceT : ∀ t : ℝ≥0, 0 < t →
        Summable (fun k : J => ‖inner ℂ (f k) (A (T t (f k)))‖) ∧
        (∑' k : J, inner ℂ (f k) (A (T t (f k)))) =
          ∑' i : I, (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) * inner ℂ (b i) (A (b i)) := by
      intro t ht
      have htR : 0 < (t : ℝ) := by exact_mod_cast ht
      have hT :=
        original_same_weighted_hilbert_trace_basis_independent H I b
          (fun i => Real.exp (-(t : ℝ) * (ev i) ^ 2)) (T t)
          (fun _ => Real.exp_nonneg _) (hHeatSum (t : ℝ) htR) (hHeat t) A J f
      exact ⟨hT.2.1, hT.2.2.2⟩
    have hTraceG_raw :=
      original_same_weighted_hilbert_trace_basis_independent H I b a0 G ha0_nn ha0_sum hG_diag A J f
    have hTraceG_eq :
        (∑' k : J, inner ℂ (f k) (A (G (f k)))) =
          ∑' i : I, (if ev i = 0 then inner ℂ (b i) (A (b i)) else 0) := by
      rw [hTraceG_raw.2.2.2]
      congr 1
      funext i
      by_cases h : ev i = 0 <;> simp [a0, h]
    refine ⟨hTraceT, hTraceG_raw.2.1, hTraceG_eq, ?_⟩
    have hInnerBound : ∀ i : I, ‖inner ℂ (b i) (A (b i))‖ ≤ ‖A‖ := by
      intro i
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      calc
        ‖inner ℂ (b i) (A (b i))‖ ≤ ‖b i‖ * ‖A (b i)‖ := norm_inner_le_norm (b i) (A (b i))
        _ = ‖A (b i)‖ := by rw [hbi, one_mul]
        _ ≤ ‖A‖ * ‖b i‖ := A.le_opNorm (b i)
        _ = ‖A‖ := by rw [hbi, mul_one]
    let g : I → ℝ := fun i => ‖A‖ * Real.exp (-1 * (ev i) ^ 2)
    have hg_nn : ∀ i : I, 0 ≤ g i := fun i => mul_nonneg (norm_nonneg A) (Real.exp_nonneg _)
    have hg_sum : Summable g := (hHeatSum 1 zero_lt_one).mul_left ‖A‖
    let v : ℝ → I → ℂ := fun t i =>
      ((Real.exp (-t * (ev i) ^ 2) - a0 i : ℝ) : ℂ) * inner ℂ (b i) (A (b i))
    have hv_bound : ∀ᶠ t : ℝ in atTop, ∀ i : I, ‖v t i‖ ≤ g i := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht i
      by_cases h : ev i = 0
      · simp [v, a0, h, hg_nn i]
      · have hexp_le : Real.exp (-t * (ev i) ^ 2) ≤ Real.exp (-1 * (ev i) ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg (ev i)]
        have hv_eq : ‖v t i‖ = Real.exp (-t * (ev i) ^ 2) * ‖inner ℂ (b i) (A (b i))‖ := by
          simp only [v, a0, h, ↓reduceIte, sub_zero, norm_mul,
            Complex.norm_of_nonneg (Real.exp_nonneg (-t * (ev i) ^ 2))]
        rw [hv_eq]
        calc
          Real.exp (-t * (ev i) ^ 2) * ‖inner ℂ (b i) (A (b i))‖
            ≤ Real.exp (-1 * (ev i) ^ 2) * ‖A‖ :=
              mul_le_mul hexp_le (hInnerBound i) (norm_nonneg _) (Real.exp_nonneg _)
          _ = g i := mul_comm _ _
    have hv_lim : ∀ i : I, Tendsto (fun t : ℝ => v t i) atTop (𝓝 0) := by
      intro i
      by_cases h : ev i = 0
      · have hv0 : (fun t : ℝ => v t i) = fun _ => 0 := by
          funext t
          simp [v, a0, h]
        rw [hv0]
        exact tendsto_const_nhds
      · have hc : 0 < (ev i) ^ 2 := sq_pos_of_ne_zero h
        have hlin : Tendsto (fun t : ℝ => -t * (ev i) ^ 2) atTop atBot := by
          rw [Filter.tendsto_atTop_atBot]
          intro b0
          refine ⟨max 0 (-b0 / (ev i) ^ 2), fun t ht => ?_⟩
          have ht1 : -b0 / (ev i) ^ 2 ≤ t := le_trans (le_max_right _ _) ht
          have hmul := mul_le_mul_of_nonneg_right ht1 hc.le
          rw [div_mul_cancel₀ (-b0) hc.ne'] at hmul
          linarith
        have hexp_lim : Tendsto (fun t : ℝ => Real.exp (-t * (ev i) ^ 2)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hlin
        have hterm_lim :
            Tendsto (fun t : ℝ => (Real.exp (-t * (ev i) ^ 2) : ℂ) * inner ℂ (b i) (A (b i)))
              atTop (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hexp_lim).mul_const
              (inner ℂ (b i) (A (b i)))
        have hveq :
            (fun t : ℝ => v t i) =
              fun t : ℝ => (Real.exp (-t * (ev i) ^ 2) : ℂ) * inner ℂ (b i) (A (b i)) := by
          funext t
          simp [v, a0, h]
        rw [hveq]
        exact hterm_lim
    have hv_tsum_lim : Tendsto (fun t : ℝ => ∑' i : I, v t i) atTop (𝓝 0) :=
      tendsto_tsum_zero_of_dominated v g hg_nn hg_sum hv_bound hv_lim
    have hDiff_ev :
        ∀ᶠ t : ℝ in atTop,
          (∑' k : J, inner ℂ (f k) (A (T t.toNNReal (f k)))) -
            (∑' k : J, inner ℂ (f k) (A (G (f k)))) =
          ∑' i : I, v t i := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have ht_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht_pos
      have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht_pos.le
      rw [(hTraceT t.toNNReal ht_nn).2, hTraceG_raw.2.2.2, ht_coe]
      have hSum1 : Summable (fun i : I => (Real.exp (-t * (ev i) ^ 2) : ℂ) * inner ℂ (b i) (A (b i))) := by
        refine Summable.of_norm (hg_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_)
        have hexp_le : Real.exp (-t * (ev i) ^ 2) ≤ Real.exp (-1 * (ev i) ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg (ev i)]
        rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
        calc
          Real.exp (-t * (ev i) ^ 2) * ‖inner ℂ (b i) (A (b i))‖
            ≤ Real.exp (-1 * (ev i) ^ 2) * ‖A‖ :=
              mul_le_mul hexp_le (hInnerBound i) (norm_nonneg _) (Real.exp_nonneg _)
          _ = g i := mul_comm _ _
      have hSum2 : Summable (fun i : I => (a0 i : ℂ) * inner ℂ (b i) (A (b i))) := by
        refine Summable.of_norm (hg_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_)
        rw [norm_mul, Complex.norm_of_nonneg (ha0_nn i)]
        calc
          a0 i * ‖inner ℂ (b i) (A (b i))‖
            ≤ Real.exp (-1 * (ev i) ^ 2) * ‖A‖ :=
              mul_le_mul (ha0_le_exp1 i) (hInnerBound i) (norm_nonneg _) (Real.exp_nonneg _)
          _ = g i := mul_comm _ _
      rw [← hSum1.tsum_sub hSum2]
      congr 1
      funext i
      simp only [v, Complex.ofReal_sub, sub_mul]
    exact tendsto_sub_nhds_zero_iff.mp (hv_tsum_lim.congr' (hDiff_ev.mono fun _ h => h.symm))

end KnotHolonomy.ProofExecution20261113.SameHeatHilbertTraceAndKernelLimit

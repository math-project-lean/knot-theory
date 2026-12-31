import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
open scoped BigOperators ContDiff
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor

open FloerPerturbations

private theorem parameter_hasSum_abs (pi : Perturbation) :
    HasSum (fun i : ℕ => |pi i|) ‖pi‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    lp.hasSum_norm (p := (1 : ENNReal)) (by simp) pi

private theorem abs_coefficient {K : Representative} (P : WeightedFamily K)
    (pi : Perturbation) (i : ℕ) :
    |coefficient P pi i| = |pi i| / P.weight i := by
  rw [coefficient, abs_div, abs_of_pos (P.weight_pos i)]

private theorem singleton_coefficient {K : Representative} (P : WeightedFamily K)
    (i j : ℕ) :
    coefficient P (lp.single 1 i (P.weight i)) j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    rw [coefficient, lp.single_apply_self, div_self (P.weight_pos i).ne', ite_eq_left rfl]
  · rw [coefficient, lp.single_apply_ne _ _ _ h, zero_div, ite_eq_right h]

private theorem singleton_series_value {K : Representative} (P : WeightedFamily K)
    (i : ℕ) (A : SmoothConnection K) :
    seriesValue P (lp.single 1 i (P.weight i)) A = intrinsicValue (P.generator i) A := by
  rw [seriesValue, tsum_eq_single i]
  · simp [seriesTerm, singleton_coefficient]
  · intro j h
    simp [seriesTerm, singleton_coefficient, h]

/-- A single initial divisor controls all supplied rows on the original ℓ¹ parameter space.
The weighted singleton of each original generator recovers its physical holonomy value. -/
theorem the_original_boundary_holonomy_family_has_its_actual_first_tame_divisor :
  ∀ (K : Representative)
    (generator : ℕ → FloerPerturbations.IntrinsicGenerator K)
    (tame : ℕ → ℕ → ℝ),
  (∀ k i, 0 ≤ tame k i) →
  (∀ i, FloerPerturbations.IntrinsicGeneratorBasicGoal (generator i)) →
  (∀ A : FloerPerturbations.SmoothConnection K, ∃ k : ℕ,
    ∀ i, |FloerPerturbations.intrinsicValue (generator i) A| ≤ tame k i) →
  (∀ (m : ℕ) (A : FloerPerturbations.SmoothConnection K)
    (V : Fin m → FloerPerturbations.SmoothConnection K) (j : ℕ), ∃ k : ℕ,
    ∀ (i : ℕ) (c : Fin m → ℝ),
      ‖iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
        FloerPerturbations.intrinsicValue (generator i)
          (FloerPerturbations.affineConnection A V y)) c‖ ≤ tame k i) →
  ∃ P : FloerPerturbations.WeightedFamily K,
    P.generator = generator ∧
    FloerPerturbations.SeriesAnalyticGoal P ∧
    (∀ (k i : ℕ), k ≤ i → tame k i / P.weight i ≤ (1 / 2 : ℝ) ^ i) ∧
    (∀ (pi : FloerPerturbations.Perturbation) (k : ℕ),
      Summable fun i => |FloerPerturbations.coefficient P pi i| * tame k i) ∧
    (∀ (pi : FloerPerturbations.Perturbation) (k N : ℕ), k ≤ N →
      (∑' i : ℕ, |FloerPerturbations.coefficient P pi (i + N)| * tame k (i + N)) ≤
        (1 / 2 : ℝ) ^ N * ‖pi‖) ∧
    (∀ i : ℕ,
      let p : FloerPerturbations.Perturbation := lp.single 1 i (P.weight i)
      (∀ j : ℕ, FloerPerturbations.coefficient P p j = if j = i then 1 else 0) ∧
      ∀ A : FloerPerturbations.SmoothConnection K,
        FloerPerturbations.seriesValue P p A = FloerPerturbations.intrinsicValue (generator i) A) ∧
    ((∀ (Q : FloerPerturbations.IntrinsicGenerator K) (m : ℕ)
      (A : FloerPerturbations.SmoothConnection K)
      (V : Fin m → FloerPerturbations.SmoothConnection K) (S : Set (Fin m → ℝ)),
      IsCompact S → ∀ (j : ℕ) (epsilon : ℝ), 0 < epsilon → ∃ i : ℕ,
        ∀ c ∈ S, ∀ k : ℕ, k ≤ j →
          ‖iteratedFDeriv ℝ k (fun y : Fin m → ℝ =>
            FloerPerturbations.intrinsicValue (generator i) (FloerPerturbations.affineConnection A V y) -
              FloerPerturbations.intrinsicValue Q (FloerPerturbations.affineConnection A V y)) c‖
            < epsilon) → FloerPerturbations.CylinderDensityGoal P) := by
  intro K generator tame hTame hBasic hValue hDeriv
  let decay (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i
  let rowSum (i : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range (i + 1), tame k i
  have hDecayPos (i : ℕ) : 0 < decay i := pow_pos (by norm_num) i
  have hRowSumPos (i : ℕ) : 0 < rowSum i := by
    change 0 < 1 + ∑ k ∈ Finset.range (i + 1), tame k i
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ => hTame k i)
  let P : WeightedFamily K :=
    { generator := generator
      weight := fun i => (decay i)⁻¹ * rowSum i
      weight_pos := fun i => mul_pos (inv_pos.mpr (hDecayPos i)) (hRowSumPos i) }
  have hRatio (k i : ℕ) (hki : k ≤ i) : tame k i / P.weight i ≤ decay i := by
    apply (div_le_iff₀ (P.weight_pos i)).2
    change tame k i ≤ decay i * ((decay i)⁻¹ * rowSum i)
    rw [← mul_assoc, mul_inv_cancel₀ (hDecayPos i).ne', one_mul]
    have hEntry : tame k i ≤ ∑ j ∈ Finset.range (i + 1), tame j i :=
      Finset.single_le_sum (fun j _ => hTame j i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hki))
    exact hEntry.trans (le_add_of_nonneg_left zero_le_one)

  have hTailMajorant (pi : Perturbation) (k N : ℕ) (hkN : k ≤ N) (i : ℕ) :
      |coefficient P pi (i + N)| * tame k (i + N) ≤ decay N * |pi (i + N)| := by
    have hDecayTail : decay (i + N) ≤ decay N := by
      change (1 / 2 : ℝ) ^ (i + N) ≤ (1 / 2 : ℝ) ^ N
      rw [pow_add]
      exact mul_le_of_le_one_left (hDecayPos N).le (pow_le_one₀ (by norm_num) (by norm_num))
    rw [abs_coefficient]
    calc
      |pi (i + N)| / P.weight (i + N) * tame k (i + N) =
          |pi (i + N)| * (tame k (i + N) / P.weight (i + N)) := by ring
      _ ≤ |pi (i + N)| * decay N :=
        mul_le_mul_of_nonneg_left
          ((hRatio k (i + N) (hkN.trans (Nat.le_add_left N i))).trans hDecayTail) (abs_nonneg _)
      _ = decay N * |pi (i + N)| := mul_comm _ _
  have hAbsShift (pi : Perturbation) (N : ℕ) : Summable (fun i : ℕ => |pi (i + N)|) :=
    (summable_nat_add_iff N).2 (parameter_hasSum_abs pi).summable
  have hRow (pi : Perturbation) (k : ℕ) :
      Summable (fun i => |coefficient P pi i| * tame k i) := by
    apply (summable_nat_add_iff k).1
    exact Summable.of_nonneg_of_le
      (fun i => mul_nonneg (abs_nonneg _) (hTame k (i + k)))
      (hTailMajorant pi k k le_rfl) ((hAbsShift pi k).mul_left (decay k))
  have hTail (pi : Perturbation) (k N : ℕ) (hkN : k ≤ N) :
      (∑' i : ℕ, |coefficient P pi (i + N)| * tame k (i + N)) ≤ decay N * ‖pi‖ := by
    have hSplit := (parameter_hasSum_abs pi).summable.sum_add_tsum_nat_add N
    have hAbsTail : (∑' i : ℕ, |pi (i + N)|) ≤ ‖pi‖ := by
      rw [← (parameter_hasSum_abs pi).tsum_eq, ← hSplit]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg (pi i))
    calc
      (∑' i : ℕ, |coefficient P pi (i + N)| * tame k (i + N))
        ≤ ∑' i : ℕ, decay N * |pi (i + N)| :=
          ((summable_nat_add_iff N).2 (hRow pi k)).tsum_le_tsum
            (hTailMajorant pi k N hkN) ((hAbsShift pi N).mul_left (decay N))
      _ = decay N * (∑' i : ℕ, |pi (i + N)|) := tsum_mul_left
      _ ≤ decay N * ‖pi‖ := mul_le_mul_of_nonneg_left hAbsTail (hDecayPos N).le

  have hNormIdentity : WeightedNormIdentityGoal P := by
    intro pi
    calc
      ‖pi‖ = ∑' i : ℕ, |pi i| := (parameter_hasSum_abs pi).tsum_eq.symm
      _ = ∑' i : ℕ, |coefficient P pi i| * P.weight i := by
        apply tsum_congr
        intro i
        rw [abs_coefficient, div_mul_cancel₀ _ (P.weight_pos i).ne']
  have hSeriesSummable (pi : Perturbation) (A : SmoothConnection K) :
      Summable (seriesTerm P pi A) := by
    obtain ⟨k, hk⟩ := hValue A
    refine Summable.of_norm_bounded (hRow pi k) fun i => ?_
    rw [seriesTerm, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hk i) (abs_nonneg _)
  have hSeriesSmooth (pi : Perturbation) (m : ℕ) (A : SmoothConnection K)
      (V : Fin m → SmoothConnection K) :
      ContDiff ℝ ∞ (fun c : Fin m → ℝ => seriesValue P pi (affineConnection A V c)) := by
    let row (j : ℕ) := (hDeriv m A V j).choose
    let f (i : ℕ) (c : Fin m → ℝ) := intrinsicValue (generator i) (affineConnection A V c)
    have hBasicSmooth (i : ℕ) : ContDiff ℝ ∞ (f i) := (hBasic i).2.2 m A V
    change ContDiff ℝ ∞ (fun c : Fin m → ℝ => ∑' i, coefficient P pi i * f i c)
    refine contDiff_tsum (N := ⊤) (v := fun j i => |coefficient P pi i| * tame (row j) i)
      (fun i => (hBasicSmooth i).const_smul (coefficient P pi i)) (fun j _ => hRow pi (row j)) ?_
    intro j i c _
    have hf : ContDiffAt ℝ j (f i) c := ((hBasicSmooth i).of_le (by simp)).contDiffAt
    change ‖iteratedFDeriv ℝ j (coefficient P pi i • f i) c‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply hf, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hDeriv m A V j).choose_spec i c) (abs_nonneg _)
  have hAnalytic : SeriesAnalyticGoal P := by
    refine ⟨hBasic, hNormIdentity, hSeriesSummable, ?_, hSeriesSmooth⟩
    intro pi g A
    unfold seriesValue
    exact tsum_congr fun i => by
      change coefficient P pi i * intrinsicValue (generator i)
          (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g A) =
        coefficient P pi i * intrinsicValue (generator i) A
      rw [(hBasic i).2.1 g A]
  have hSingletonValue (i : ℕ) (A : SmoothConnection K) :
      seriesValue P (lp.single 1 i (P.weight i)) A = intrinsicValue (generator i) A :=
    singleton_series_value P i A
  refine ⟨P, rfl, hAnalytic, hRatio, hRow, hTail, ?_, ?_⟩
  · intro i
    exact ⟨singleton_coefficient P i, hSingletonValue i⟩
  · intro hDense Q m A V S hS j epsilon hEpsilon
    obtain ⟨i, hi⟩ := hDense Q m A V S hS j epsilon hEpsilon
    refine ⟨lp.single 1 i (P.weight i), ?_⟩
    intro c hc k hk
    simpa only [hSingletonValue i] using hi c hc k hk

#print axioms the_original_boundary_holonomy_family_has_its_actual_first_tame_divisor

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor

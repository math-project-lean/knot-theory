import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL2PreservesL6Bound

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open Filter
open scoped Topology
open scoped ENNReal

open Function
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000

private abbrev q : ℝ≥0∞ := ((6 / 5 : ℝ≥0) : ℝ≥0∞)

private theorem conjugate_six : ENNReal.HolderConjugate (6 : ℝ≥0∞) q := by
  apply ENNReal.holderConjugate_iff.2
  have h : (6 : ℝ≥0)⁻¹ + (6 / 5 : ℝ≥0)⁻¹ = 1 := by
    apply Subtype.ext
    change (6 : ℝ)⁻¹ + (6 / 5 : ℝ)⁻¹ = 1
    norm_num
  have he := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
  simpa only [q, ENNReal.coe_add, ENNReal.coe_inv (show (6 : ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (6 / 5 : ℝ≥0) ≠ 0 by positivity), ENNReal.coe_ofNat, ENNReal.coe_one] using he

private theorem q_mul_five : q * ENNReal.ofReal 5 = 6 := by
  have h : (6 / 5 : ℝ≥0) * 5 = 6 := by
    apply Subtype.ext
    change (6 / 5 : ℝ) * 5 = 6
    norm_num
  have h5 : ENNReal.ofReal (5 : ℝ) = 5 := by norm_num
  rw [h5]
  simpa only [q, ENNReal.coe_mul, ENNReal.coe_ofNat] using
    congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h

private theorem eLpNorm_six_power (ν : Measure E4) (v : E4 → ℝ) (hv : AEStronglyMeasurable v ν) :
    eLpNorm v 6 ν ^ (6 : ℝ) = ∫⁻ x, ‖v x‖ₑ ^ (6 : ℝ) ∂ν := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (6 : ℝ≥0)) (by norm_num) hv

private theorem test_norm_five (ν : Measure E4) (v : E4 → ℝ) (hv : AEStronglyMeasurable v ν) :
    eLpNorm (fun x => v x ^ (5 : ℕ)) q ν = eLpNorm v 6 ν ^ (5 : ℕ) := by
  let t := fun x : E4 => ‖v x‖ ^ (5 : ℝ)
  have ht : AEStronglyMeasurable t ν := by
    exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5)).comp_aestronglyMeasurable hv.norm
  have hNormEq : eLpNorm (fun x => v x ^ (5 : ℕ)) q ν = eLpNorm t q ν := by
    apply eLpNorm_congr_norm_ae (hv.pow _) ht
    refine Eventually.of_forall fun x => ?_
    change ‖v x ^ (5 : ℕ)‖ = ‖‖v x‖ ^ (5 : ℝ)‖
    rw [norm_pow, show ‖v x‖ ^ (5 : ℝ) = ‖v x‖ ^ (5 : ℕ) by
      simp, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  rw [hNormEq]
  change eLpNorm (fun x => ‖v x‖ ^ (5 : ℝ)) q ν = _
  rw [eLpNorm_norm_rpow _ hv (by norm_num : (0 : ℝ) < 5), q_mul_five]
  simp

private theorem pointwise_pairing_bound (ν : Measure E4) (f v : E4 → ℝ)
    (hf : MemLp f 6 ν) (hv : MemLp v 6 ν) :
    (∫ x, f x * v x ^ (5 : ℕ) ∂ν) ≤ (eLpNorm f 6 ν).toReal * (eLpNorm v 6 ν).toReal ^ (5 : ℕ) := by
  let φ := fun x : E4 => v x ^ (5 : ℕ)
  have hφ : AEStronglyMeasurable φ ν := hv.aestronglyMeasurable.pow 5
  have hMul : eLpNorm (fun x => f x * φ x) 1 ν ≤ eLpNorm f 6 ν * eLpNorm φ q ν := by
    have hConj : ENNReal.HolderConjugate (6 : ℝ≥0∞) q := conjugate_six
    have hContinuous : Continuous (Function.uncurry (fun a b : ℝ => a * b)) :=
      continuous_fst.mul continuous_snd
    have hNorm : ∀ᵐ x ∂ν, ‖f x * φ x‖ ≤ (1 : ℝ) * ‖f x‖ * ‖φ x‖ :=
      Eventually.of_forall (fun x => by rw [norm_mul, one_mul])
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 6) (q := q) (r := 1)
        (fun a b : ℝ => a * b) 1 hContinuous hf.aestronglyMeasurable hφ hNorm
  have hNormTest : eLpNorm φ q ν = eLpNorm v 6 ν ^ (5 : ℕ) :=
    test_norm_five ν v hv.aestronglyMeasurable
  rw [hNormTest] at hMul
  have hENN : ‖∫ x, f x * φ x ∂ν‖ₑ ≤ eLpNorm f 6 ν * eLpNorm v 6 ν ^ (5 : ℕ) :=
    (enorm_integral_le_lintegral_enorm _).trans (lintegral_enorm_le_eLpNorm_one.trans hMul)
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.pow_ne_top hv.eLpNorm_ne_top)) hENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _)] at hReal
  exact ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans hReal

private theorem integral_six_eq_norm (ν : Measure E4) (v : E4 → ℝ) (hv : MemLp v 6 ν) :
    (∫ x, v x ^ (6 : ℕ) ∂ν) = (eLpNorm v 6 ν).toReal ^ (6 : ℕ) := by
  have hEven : Even (6 : ℕ) := by decide
  have hf : AEStronglyMeasurable (fun x => v x ^ (6 : ℕ)) ν := hv.aestronglyMeasurable.pow 6
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hEven.pow_nonneg (v x)) hf]
  have h : (fun x => ENNReal.ofReal (v x ^ (6 : ℕ))) = (fun x => ‖v x‖ₑ ^ (6 : ℝ)) := by
    funext x
    have hpow : ‖v x ^ (6 : ℕ)‖ₑ = ‖v x‖ₑ ^ (6 : ℝ) := by
      rw [enorm_pow]
      simp
    rw [← hpow, ← ofReal_norm, Real.norm_of_nonneg (hEven.pow_nonneg (v x))]
  rw [h, ← eLpNorm_six_power ν v hv.aestronglyMeasurable, ← ENNReal.toReal_rpow]
  simp

run_cmd Lean.logInfo "B439_EXACT_HOLDER_AND_TEST_POWERS"

private abbrev truncation (g : E4 → ℝ) (R : ℝ) : E4 → ℝ :=
  {x : E4 | ‖g x‖ ≤ R}.indicator g

private theorem truncation_measurable (g : E4 → ℝ) (hg : Measurable g) (R : ℝ) :
    Measurable (truncation g R) := hg.indicator (measurableSet_le hg.norm measurable_const)

private theorem truncated_bound (ν : Measure E4) [IsFiniteMeasure ν]
    (f : ℕ → Lp ℝ 2 ν) (g : Lp ℝ 2 ν) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ n, MemLp (fun x : E4 => f n x) 6 ν)
    (hNorm : ∀ n, (eLpNorm (fun x : E4 => f n x) 6 ν).toReal ≤ M)
    (hWeak : ∀ φ : Lp ℝ 2 ν, Tendsto (fun n => ∫ x, f n x * φ x ∂ν) atTop
      (𝓝 (∫ x, g x * φ x ∂ν))) (R : ℝ) (hR : 0 ≤ R) :
    eLpNorm (truncation g R) 6 ν ≤ ENNReal.ofReal M := by
  let v := truncation g R
  let φ := fun x : E4 => v x ^ (5 : ℕ)
  have hvm : Measurable v := truncation_measurable g (Lp.stronglyMeasurable g).measurable R
  have hSize (x : E4) : ‖v x‖ ≤ R := by
    by_cases hx : ‖g x‖ ≤ R
    · simpa only [v, truncation, Set.indicator_of_mem (show x ∈ {x : E4 | ‖g x‖ ≤ R} from hx)] using hx
    · simpa only [v, truncation, Set.indicator_of_notMem (show x ∉ {x : E4 | ‖g x‖ ≤ R} from hx), norm_zero] using hR
  have hv : MemLp v 6 ν := MemLp.of_bound hvm.aestronglyMeasurable R (Eventually.of_forall hSize)
  have hφ : MemLp φ 2 ν := by
    apply MemLp.of_bound (hvm.pow_const _).aestronglyMeasurable (R ^ 5)
    exact Eventually.of_forall fun x => by
      change ‖v x ^ (5 : ℕ)‖ ≤ R ^ (5 : ℕ)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hSize x) _
  let test := hφ.toLp φ
  have hPair (a : E4 → ℝ) : (∫ x, a x * test x ∂ν) = ∫ x, a x * φ x ∂ν := by
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp] with x hx
    exact congrArg (fun t : ℝ => a x * t) hx
  have hLim : Tendsto (fun n => ∫ x, f n x * φ x ∂ν) atTop (𝓝 (∫ x, g x * φ x ∂ν)) := by
    have hSeq : (fun n => ∫ x, f n x * test x ∂ν) = (fun n => ∫ x, f n x * φ x ∂ν) :=
      funext fun n => hPair (f n)
    rw [← hSeq, ← hPair g]
    exact hWeak test
  let a := (eLpNorm v 6 ν).toReal
  have hIneq (n : ℕ) : (∫ x, f n x * φ x ∂ν) ≤ M * a ^ (5 : ℕ) :=
    (pointwise_pairing_bound ν (f n) v (hf n) hv).trans
      (mul_le_mul_of_nonneg_right (hNorm n) (pow_nonneg ENNReal.toReal_nonneg _))
  have hLimit := le_of_tendsto hLim (Eventually.of_forall hIneq)
  have hId : (∫ x, g x * φ x ∂ν) = ∫ x, v x ^ (6 : ℕ) ∂ν := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : ‖g x‖ ≤ R
    · change g x * ({x : E4 | ‖g x‖ ≤ R}.indicator g x) ^ (5 : ℕ) =
        ({x : E4 | ‖g x‖ ≤ R}.indicator g x) ^ (6 : ℕ)
      rw [Set.indicator_of_mem (show x ∈ {x : E4 | ‖g x‖ ≤ R} from hx)]
      ring
    · change g x * ({x : E4 | ‖g x‖ ≤ R}.indicator g x) ^ (5 : ℕ) =
        ({x : E4 | ‖g x‖ ≤ R}.indicator g x) ^ (6 : ℕ)
      rw [Set.indicator_of_notMem (show x ∉ {x : E4 | ‖g x‖ ≤ R} from hx)]
      norm_num
  rw [hId, integral_six_eq_norm ν v hv] at hLimit
  have haM : a ≤ M := by
    by_cases ha : a = 0
    · simpa only [ha] using hM
    · have haPos : 0 < a := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha)
      apply le_of_mul_le_mul_right _ (pow_pos haPos (5 : ℕ))
      calc
        a * a ^ (5 : ℕ) = a ^ (6 : ℕ) := by ring
        _ ≤ M * a ^ (5 : ℕ) := hLimit
  exact (ENNReal.ofReal_toReal hv.eLpNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal haM)

run_cmd Lean.logInfo "B439_BOUNDED_TRUNCATED_TEST_WEAK_LIMIT"

theorem original_weak_L2_limit_preserves_physical_L6_bound :
    let μ : Measure E4 := volume;
      ∀ (K : Set E4), IsCompact K →
      let L := Lp ℝ 2 (μ.restrict K);
      ∀ (f : ℕ → L) (g : L) (M : ℝ), 0 ≤ M →
        (∀ n, MemLp (fun x : E4 => f n x) 6 (μ.restrict K)) →
        (∀ n, (eLpNorm (fun x : E4 => f n x) 6 (μ.restrict K)).toReal ≤ M) →
        (∀ φ : L,
          Tendsto (fun n => ∫ x : E4, f n x * φ x ∂(μ.restrict K)) atTop
            (𝓝 (∫ x : E4, g x * φ x ∂(μ.restrict K)))) →
        MemLp (fun x : E4 => g x) 6 (μ.restrict K) ∧
        (eLpNorm (fun x : E4 => g x) 6 (μ.restrict K)).toReal ≤ M := by
  dsimp only
  intro K hK f g M hM hf hNorm hWeak
  let μ : Measure E4 := volume
  let ν := μ.restrict K
  have hFinite : IsFiniteMeasure ν := ⟨by
    change μ.restrict K univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  let v := fun n : ℕ => truncation g ((n : ℝ) + 1)
  let P := fun (n : ℕ) (x : E4) => ‖v n x‖ₑ ^ (6 : ℝ)
  have hvM (n : ℕ) : Measurable (v n) :=
    truncation_measurable g (Lp.stronglyMeasurable g).measurable _
  have hPMeas (n : ℕ) : Measurable (P n) :=
    (ENNReal.continuous_rpow_const (y := (6 : ℝ))).measurable.comp (hvM n).enorm
  have hP (n : ℕ) (x : E4) : P n x = if ‖g x‖ ≤ (n : ℝ) + 1 then ‖g x‖ₑ ^ (6 : ℝ) else 0 := by
    by_cases hx : ‖g x‖ ≤ (n : ℝ) + 1
    · simp only [P, v, truncation, ite_eq_left hx, Set.indicator_of_mem
        (show x ∈ {x : E4 | ‖g x‖ ≤ (n : ℝ) + 1} from hx)]
    · simp only [P, v, truncation, ite_eq_right hx, Set.indicator_of_notMem
        (show x ∉ {x : E4 | ‖g x‖ ≤ (n : ℝ) + 1} from hx), enorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hMono : Monotone P := by
    intro n m hnm x
    rw [hP n x, hP m x]
    by_cases hx : ‖g x‖ ≤ (n : ℝ) + 1
    · have hCast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      have hm : ‖g x‖ ≤ (m : ℝ) + 1 := by linarith
      simp only [ite_eq_left hx, ite_eq_left hm, le_rfl]
    · simp only [ite_eq_right hx]
      exact bot_le
  have hSup : (fun x : E4 => ‖g x‖ₑ ^ (6 : ℝ)) = fun x => ⨆ n : ℕ, P n x := by
    funext x
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖g x‖
      have hx : ‖g x‖ ≤ (n : ℝ) + 1 := by linarith
      exact (show ‖g x‖ₑ ^ (6 : ℝ) = P n x by rw [hP, ite_eq_left hx]).le.trans (le_iSup (fun j : ℕ => P j x) n)
    · apply iSup_le
      intro n
      rw [hP]
      split_ifs <;> (first | exact le_rfl | exact bot_le)
  have hPow : eLpNorm (fun x : E4 => g x) 6 ν ^ (6 : ℝ) ≤ (ENNReal.ofReal M) ^ (6 : ℝ) := by
    rw [eLpNorm_six_power ν _ (Lp.aestronglyMeasurable g)]
    change (∫⁻ x, (fun y : E4 => ‖g y‖ₑ ^ (6 : ℝ)) x ∂ν) ≤ _
    rw [hSup, lintegral_iSup hPMeas hMono]
    apply iSup_le
    intro n
    change (∫⁻ x, ‖v n x‖ₑ ^ (6 : ℝ) ∂ν) ≤ _
    rw [← eLpNorm_six_power ν _ (hvM n).aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (truncated_bound ν f g M hM hf hNorm hWeak _ (by positivity)) (by norm_num)
  have hBound := (ENNReal.rpow_le_rpow_iff (z := (6 : ℝ)) (by norm_num)).1 hPow
  refine ⟨hBound.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq (ENNReal.toReal_ofReal hM)

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL2PreservesL6Bound

run_cmd Lean.logInfo "B439_SOURCE_EOF"

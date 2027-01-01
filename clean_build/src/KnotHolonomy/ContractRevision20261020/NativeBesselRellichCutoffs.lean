import KnotHolonomy.ContractRevision20261020.NativeBesselInclusions
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Actual smooth compact frequency truncations of the original H1-to-H0
Bessel symbol. The SAME symbol minus each truncation has a uniform bound
that tends to zero, chosen independently of the original input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261020.NativeRellich
open NativeFourierRegularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def nativeRellichRadius (n : ℕ) : ℝ := (n : ℝ) + 1

theorem nativeRellichRadius_pos (n : ℕ) : 0 < nativeRellichRadius n := by
  unfold nativeRellichRadius
  positivity

def nativeRellichFrequencyBump (n : ℕ) : ContDiffBump (0 : V) :=
  ⟨nativeRellichRadius n,nativeRellichRadius n + 1,nativeRellichRadius_pos n,by linarith⟩

def nativeRellichTruncatedSymbol (n : ℕ) : V → ℂ :=
  fun x => nativeBesselInclusionSymbol 1 0 x * ((nativeRellichFrequencyBump (V := V) n x : ℝ) : ℂ)

def nativeRellichTailBound (n : ℕ) : ℝ :=
  (1 + (nativeRellichRadius n) ^ 2) ^ (-1 / 2 : ℝ)

theorem nativeRellichTailBound_nonneg (n : ℕ) : 0 ≤ nativeRellichTailBound n := by
  unfold nativeRellichTailBound
  positivity

theorem nativeRellichTruncatedSymbol_temperate (n : ℕ) :
    (nativeRellichTruncatedSymbol (V := V) n).HasTemperateGrowth := by
  have hb : (fun x : V => nativeRellichFrequencyBump (V := V) n x).HasTemperateGrowth :=
    (nativeRellichFrequencyBump (V := V) n).hasCompactSupport.hasTemperateGrowth
      (nativeRellichFrequencyBump (V := V) n).contDiff
  have hc : (fun x : V => ((nativeRellichFrequencyBump (V := V) n x : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  exact (nativeBesselInclusionSymbol_temperate 1 0).mul hc

theorem nativeRellichTruncatedSymbol_norm_le (n : ℕ) (x : V) :
    ‖nativeRellichTruncatedSymbol n x‖ ≤ 1 := by
  have hb0 := (nativeRellichFrequencyBump (V := V) n).nonneg (x := x)
  have hb1 := (nativeRellichFrequencyBump (V := V) n).le_one (x := x)
  have hb : ‖((nativeRellichFrequencyBump (V := V) n x : ℝ) : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb0] using hb1
  unfold nativeRellichTruncatedSymbol
  rw [norm_mul]
  exact (mul_le_mul (nativeBesselInclusionSymbol_norm_le 1 0 (by norm_num) x) hb
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem nativeRellichTruncatedSymbol_support (n : ℕ) :
    Function.support (nativeRellichTruncatedSymbol (V := V) n) ⊆
      Metric.closedBall (0 : V) (nativeRellichRadius n + 1) := by
  intro x hx
  by_contra hnot
  have hdist : nativeRellichRadius n + 1 < dist x (0 : V) := by
    simpa only [Metric.mem_closedBall,not_le] using hnot
  have hb : nativeRellichFrequencyBump (V := V) n x = 0 :=
    (nativeRellichFrequencyBump (V := V) n).zero_of_le_dist hdist.le
  exact hx (by simp [nativeRellichTruncatedSymbol,hb])

theorem nativeRellichTruncatedSymbol_error_bound (n : ℕ) (x : V) :
    ‖nativeBesselInclusionSymbol 1 0 x - nativeRellichTruncatedSymbol n x‖ ≤
      nativeRellichTailBound n := by
  by_cases hsmall : ‖x‖ ≤ nativeRellichRadius n
  · have hb : nativeRellichFrequencyBump (V := V) n x = 1 :=
      (nativeRellichFrequencyBump (V := V) n).one_of_mem_closedBall (by
        simpa only [Metric.mem_closedBall,dist_zero_right,nativeRellichFrequencyBump] using hsmall)
    simpa only [nativeRellichTruncatedSymbol,hb,Complex.ofReal_one,mul_one,sub_self,norm_zero]
      using nativeRellichTailBound_nonneg n
  · have hr : nativeRellichRadius n ≤ ‖x‖ := (not_le.mp hsmall).le
    have hw : ‖nativeBesselInclusionSymbol 1 0 x‖ ≤ nativeRellichTailBound n := by
      unfold nativeBesselInclusionSymbol nativeRellichTailBound
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      simp only [zero_sub]
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
      nlinarith [nativeRellichRadius_pos n,norm_nonneg x]
    have hb0 := (nativeRellichFrequencyBump (V := V) n).nonneg (x := x)
    have hb1 := (nativeRellichFrequencyBump (V := V) n).le_one (x := x)
    have hb : ‖1 - ((nativeRellichFrequencyBump (V := V) n x : ℝ) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    have heq : nativeBesselInclusionSymbol 1 0 x - nativeRellichTruncatedSymbol n x =
        nativeBesselInclusionSymbol 1 0 x *
          (1 - ((nativeRellichFrequencyBump (V := V) n x : ℝ) : ℂ)) := by
      unfold nativeRellichTruncatedSymbol
      ring
    rw [heq,norm_mul]
    exact (mul_le_mul hw hb (norm_nonneg _) (nativeRellichTailBound_nonneg n)).trans_eq
      (mul_one _)

theorem nativeRellichTailBound_tendsto_zero :
    Tendsto nativeRellichTailBound atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ =>
    (1 + (nativeRellichRadius n) ^ 2) ^ (-1 / 2 : ℝ)) atTop (𝓝 0)
  have hr : Tendsto nativeRellichRadius atTop atTop :=
    tendsto_atTop_mono (fun n => by simp [nativeRellichRadius]) tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n => (nativeRellichRadius n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hr
  have hh : Tendsto (fun n => 1 + (nativeRellichRadius n) ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) hsq
  simpa only [Function.comp_def,neg_div] using
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp hh

end KnotHolonomy.ContractRevision20261020.NativeRellich

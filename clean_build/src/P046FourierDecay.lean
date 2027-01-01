import P046FourierWeights
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000

open MeasureTheory Set FourierTransform
open scoped BigOperators Topology ENNReal

namespace P046.FourierDecay
open FourierWeights

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Only derivatives through the selected finite order enter this quantity. -/
def finiteJetMass (N : ℕ) (f : E → F) : ℝ :=
  ∑ n ∈ Finset.range (N+1), ∫ x : E, ‖iteratedFDeriv ℝ n f x‖

theorem finiteJetMass_nonneg (N : ℕ) (f : E → F) : 0 ≤ finiteJetMass N f := by
  exact Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => norm_nonneg _)

theorem norm_mass_le (N : ℕ) (f : E → F) :
    (∫ x : E, ‖f x‖) ≤ finiteJetMass N f := by
  have h := Finset.single_le_sum
    (s := Finset.range (N+1))
    (f := fun n => ∫ x : E, ‖iteratedFDeriv ℝ n f x‖)
    (fun n _ => integral_nonneg (fun _ => norm_nonneg _))
    (by simp : (0 : ℕ) ∈ Finset.range (N+1))
  simpa only [norm_iteratedFDeriv_zero, finiteJetMass] using h

theorem compact_derivatives_integrable (N : ℕ) (f : E → F)
    (hf : ContDiff ℝ N f) (hc : HasCompactSupport f) :
    ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f) := by
  intro n hn
  exact (hf.continuous_iteratedFDeriv (by exact_mod_cast hn)).integrable_of_hasCompactSupport
    (hc.iteratedFDeriv n)

/-- Finite-order integration by parts in the actual `2π` Fourier convention.
The estimate uses no derivatives beyond `N`. -/
theorem finite_order_integration_by_parts (N : ℕ) (f : E → F)
    (hf : ContDiff ℝ N f)
    (hi : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (ζ : E) :
    ‖ζ‖ ^ N * ‖𝓕 f ζ‖ ≤ (2 : ℝ) ^ N * finiteJetMass N f := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (K := (0 : ℕ∞)) (N := (N : ℕ∞)) hf
    (fun k n hk hn => by
      have hk0 : k = 0 := by
        have hk' : k ≤ 0 := by exact_mod_cast hk
        omega
      subst k
      simpa only [pow_zero, one_mul] using (hi n (by exact_mod_cast hn)).norm)
    (k := 0) (n := N) (by simp) (by simp) ζ
  simpa only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, Finset.range_one,
    Finset.sum_product, Finset.sum_singleton, norm_iteratedFDeriv_zero,
    finiteJetMass] using h

theorem fourier_le_mass (N : ℕ) (f : E → F)
    (hf : ContDiff ℝ N f)
    (hi : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (ζ : E) :
    ‖𝓕 f ζ‖ ≤ finiteJetMass N f := by
  have h := finite_order_integration_by_parts 0 f (hf.of_le (by simp))
    (fun n hn => hi n (le_trans hn (Nat.zero_le N))) ζ
  simp only [pow_zero, one_mul, finiteJetMass, zero_add, Finset.range_one,
    Finset.sum_singleton, norm_iteratedFDeriv_zero] at h
  exact h.trans (norm_mass_le N f)

theorem bracket_even_power (M : ℕ) (ζ : E) :
    bracket ζ ^ (2*M) = (1+‖ζ‖^2)^M := by
  rw [pow_mul, bracket_sq]

/-- A spatial Fourier decay estimate with the literal finite `2M` jet mass. -/
theorem finite_spatial_fourier_decay (M : ℕ) (f : E → F)
    (hf : ContDiff ℝ (2*M) f)
    (hi : ∀ n : ℕ, n ≤ 2*M → Integrable (iteratedFDeriv ℝ n f)) (ζ : E) :
    ‖𝓕 f ζ‖ ≤ ((2 : ℝ)^M * 2^(2*M) * finiteJetMass (2*M) f) *
      bracket ζ ^ (-(2*M : ℕ) : ℤ) := by
  have hm := finiteJetMass_nonneg (2*M) f
  have hn := norm_nonneg (𝓕 f ζ)
  have hzero := fourier_le_mass (2*M) f hf hi ζ
  have htop := finite_order_integration_by_parts (2*M) f hf hi ζ
  have hp : bracket ζ ^ (2*M) * ‖𝓕 f ζ‖ ≤
      (2 : ℝ)^M * 2^(2*M) * finiteJetMass (2*M) f := by
    by_cases hζ : ‖ζ‖ ≤ 1
    · have hs : 1+‖ζ‖^2 ≤ (2 : ℝ) := by nlinarith [norm_nonneg ζ]
      have hpower : bracket ζ ^ (2*M) ≤ (2 : ℝ)^M := by
        rw [bracket_even_power]
        exact pow_le_pow_left₀ (by positivity) hs M
      have hp2 : (1 : ℝ) ≤ 2^(2*M) := one_le_pow₀ (by norm_num)
      calc
        _ ≤ (2 : ℝ)^M * finiteJetMass (2*M) f :=
          mul_le_mul hpower hzero hn (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ (2 : ℝ)^M)) hm
    · have hζ' : 1 ≤ ‖ζ‖ := (lt_of_not_ge hζ).le
      have hs : 1+‖ζ‖^2 ≤ 2*‖ζ‖^2 := by nlinarith
      have hpower : bracket ζ ^ (2*M) ≤ (2 : ℝ)^M * ‖ζ‖^(2*M) := by
        rw [bracket_even_power, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hs M
      calc
        _ ≤ (2 : ℝ)^M * (‖ζ‖^(2*M) * ‖𝓕 f ζ‖) := by
          nlinarith [mul_le_mul_of_nonneg_right hpower hn]
        _ ≤ (2 : ℝ)^M * (2^(2*M) * finiteJetMass (2*M) f) :=
          mul_le_mul_of_nonneg_left htop (by positivity)
        _ = _ := by ring
  have hdiv : ‖𝓕 f ζ‖ ≤
      ((2 : ℝ)^M * 2^(2*M) * finiteJetMass (2*M) f) / bracket ζ ^ (2*M) :=
    (le_div_iff₀ (pow_pos (bracket_pos ζ) (2*M))).mpr
      ((mul_comm _ _).trans_le hp)
  simpa only [div_eq_mul_inv, zpow_neg, zpow_natCast] using hdiv

/-- Compact support and finite coefficient-jet bounds give the finite mass
needed above.  `K` is the actual spatial carrier returned by E16/E18. -/
theorem finiteJetMass_le_compact_bound (N : ℕ) (f : E → F) (K : Set E)
    (hK : IsCompact K) (hsupp : tsupport f ⊆ K) (B : ℝ)
    (hB : ∀ n : ℕ, n ≤ N → ∀ x ∈ K, ‖iteratedFDeriv ℝ n f x‖ ≤ B) :
    finiteJetMass N f ≤ (N+1 : ℕ) * (B * volume.real K) := by
  unfold finiteJetMass
  calc
    _ ≤ ∑ _ ∈ Finset.range (N+1), B * volume.real K := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : n ≤ N := by simpa using Finset.mem_range.mp hn
      have hz : ∀ x, x ∉ K → ‖iteratedFDeriv ℝ n f x‖ = 0 := by
        intro x hx
        have hx' : x ∉ Function.support (iteratedFDeriv ℝ n f) :=
          fun h => hx (hsupp (support_iteratedFDeriv_subset n h))
        simp only [Function.notMem_support] at hx'
        simp only [hx', norm_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure E))
        (f := fun x : E => ‖iteratedFDeriv ℝ n f x‖) hK.measure_lt_top
        (fun x hx => by simpa only [Real.norm_eq_abs, abs_norm] using hB n hn' x hx)
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The exact E19 order-minus-one Fourier bound, obtained from the finite
jet supremum and compact spatial carrier rather than assumed as an input. -/
theorem compact_order_minus_one_decay (M : ℕ) (f : E → F) (K : Set E)
    (hf : ContDiff ℝ (2*M) f) (hK : IsCompact K) (hsupp : tsupport f ⊆ K)
    (η ζ : E) (B : ℝ) (hB : 0 ≤ B)
    (hjets : ∀ n : ℕ, n ≤ 2*M → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n f x‖ ≤ B * bracket η ^ (-1 : ℤ)) :
    ‖𝓕 f ζ‖ ≤
      ((2 : ℝ)^M * 2^(2*M) * (2*M+1 : ℕ) * B * volume.real K) *
        bracket ζ ^ (-(2*M : ℕ) : ℤ) * bracket η ^ (-1 : ℤ) := by
  have hc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hsupp
  have hi := compact_derivatives_integrable (2*M) f hf hc
  have hmass := finiteJetMass_le_compact_bound (2*M) f K hK hsupp
    (B * bracket η ^ (-1 : ℤ)) hjets
  calc
    ‖𝓕 f ζ‖ ≤ ((2 : ℝ)^M * 2^(2*M) * finiteJetMass (2*M) f) *
        bracket ζ ^ (-(2*M : ℕ) : ℤ) := finite_spatial_fourier_decay M f hf hi ζ
    _ ≤ ((2 : ℝ)^M * 2^(2*M) *
          ((2*M+1 : ℕ) * (B * bracket η ^ (-1 : ℤ) * volume.real K))) *
          bracket ζ ^ (-(2*M : ℕ) : ℤ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmass (by positivity))
        (zpow_pos (bracket_pos ζ) _).le
    _ = _ := by ring

end P046.FourierDecay

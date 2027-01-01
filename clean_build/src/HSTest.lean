import HSPair

namespace Knot036.ShortIndex

open Filter Topology
open scoped RealInnerProductSpace BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {ι H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem HSBound.test {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] K} {a : ℝ}
    (ha : HSBound e A a) (J : Finset ι) (y : ι → K) :
    |∑ i ∈ J, ⟪A (e i), y i⟫_ℝ| ≤ a * Real.sqrt (∑ i ∈ J, ‖y i‖ ^ 2) := by
  have hLength : Real.sqrt (∑ i ∈ J, ‖A (e i)‖ ^ 2) ≤ a := by
    have hPartial := ha.2.1.sum_le_tsum J (fun i _ => sq_nonneg ‖A (e i)‖)
    simpa only [Real.sqrt_sq ha.1] using Real.sqrt_le_sqrt (hPartial.trans ha.2.2)
  calc
    |∑ i ∈ J, ⟪A (e i), y i⟫_ℝ| ≤ ∑ i ∈ J, |⟪A (e i), y i⟫_ℝ| :=
      Finset.abs_sum_le_sum_abs _ J
    _ ≤ ∑ i ∈ J, ‖A (e i)‖ * ‖y i‖ :=
      Finset.sum_le_sum (fun i _ => abs_real_inner_le_norm (A (e i)) (y i))
    _ ≤ Real.sqrt (∑ i ∈ J, ‖A (e i)‖ ^ 2) * Real.sqrt (∑ i ∈ J, ‖y i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt J (fun i => ‖A (e i)‖) (fun i => ‖y i‖)
    _ ≤ a * Real.sqrt (∑ i ∈ J, ‖y i‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hLength (Real.sqrt_nonneg _)

theorem hs_of_test (e : HilbertBasis ι ℝ H) (A : H →L[ℝ] K) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ (J : Finset ι) (y : ι → K),
      |∑ i ∈ J, ⟪A (e i), y i⟫_ℝ| ≤ a * Real.sqrt (∑ i ∈ J, ‖y i‖ ^ 2)) :
    HSBound e A a := by
  have hPartial (J : Finset ι) : (∑ i ∈ J, ‖A (e i)‖ ^ 2) ≤ a ^ 2 := by
    let s := ∑ i ∈ J, ‖A (e i)‖ ^ 2
    have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hSelf := h J (fun i => A (e i))
    simp only [real_inner_self_eq_norm_sq] at hSelf
    change |s| ≤ a * Real.sqrt s at hSelf
    rw [abs_of_nonneg hs] at hSelf
    have hRoot : Real.sqrt s ≤ a := by
      by_contra! hlt
      have hPos : 0 < Real.sqrt s := ha.trans_lt hlt
      have hStrict := mul_lt_mul_of_pos_right hlt hPos
      rw [← pow_two (Real.sqrt s), Real.sq_sqrt hs] at hStrict
      exact (not_lt_of_ge hSelf) hStrict
    calc
      s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs).symm
      _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg s) hRoot 2
  have hSum : Summable (fun i => ‖A (e i)‖ ^ 2) :=
    summable_of_sum_le (fun i => sq_nonneg ‖A (e i)‖) hPartial
  have hLimit : Tendsto (fun J : Finset ι => ∑ i ∈ J, ‖A (e i)‖ ^ 2)
      atTop (𝓝 (∑' i, ‖A (e i)‖ ^ 2)) := hSum.hasSum
  exact ⟨ha, hSum, le_of_tendsto' hLimit hPartial⟩

theorem HSBound.mono {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] K} {a b : ℝ}
    (ha : HSBound e A a) (hab : a ≤ b) : HSBound e A b :=
  ⟨ha.1.trans hab, ha.2.1, ha.2.2.trans (pow_le_pow_left₀ ha.1 hab 2)⟩

#print axioms HSBound.test
#print axioms hs_of_test
#print axioms HSBound.mono

end Knot036.ShortIndex

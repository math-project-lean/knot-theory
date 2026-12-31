import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.BigOperators.Intervals

/-! One fixed actual dyadic Seeley coefficient sequence. Finite interpolation,
product convergence and all moments are proved for the same sequence. This
scalar module does not assert a half-space function extension theorem. -/
noncomputable section
open Set Function Filter Topology Polynomial
open scoped BigOperators
namespace KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients

/-- The actual positive dyadic nodes. -/
def node (n : ℕ) : ℝ := 2 ^ n
/-- Their actual reciprocal geometric sequence. -/
def q (n : ℕ) : ℝ := 1 / node n
/-- One actual finite Lagrange factor. -/
def factor (n j : ℕ) : ℝ := (-1 - node j) / (node n - node j)
/-- The triangular finite Lagrange coefficient, zero outside its finite row. -/
def finiteCoefficient (N n : ℕ) : ℝ :=
  if n ≤ N then ∏ j ∈ (Finset.range (N + 1)).erase n, factor n j else 0
/-- The finite lower part of one infinite coefficient. -/
def lowerCoefficient (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, factor n j
/-- Actual positive upper product factor, in the shifted tail index. -/
def tailFactor (n k : ℕ) : ℝ := (1 + node (n + 1 + k)) / (node (n + 1 + k) - node n)
/-- The finite approximating tail product. -/
def tailProduct (n M : ℕ) : ℝ := ∏ k ∈ Finset.range M, tailFactor n k
/-- The single fixed sequence, from the actual infinite tail product. -/
def coefficient (n : ℕ) : ℝ := lowerCoefficient n * ∏' k, tailFactor n k

@[simp] theorem node_zero : node 0 = 1 := by simp [node]
theorem node_pos (n : ℕ) : 0 < node n := by unfold node; positivity
theorem node_strictMono : StrictMono node := pow_right_strictMono₀ (by norm_num)
theorem node_injective : Injective node := node_strictMono.injective
theorem node_one_le (n : ℕ) : 1 ≤ node n := by simpa only [node_zero] using node_strictMono.monotone (Nat.zero_le n)
theorem node_add (n k : ℕ) : node (n + k) = node n * node k := pow_add _ _ _
theorem node_succ (n : ℕ) : node (n + 1) = 2 * node n := by simp [node, pow_succ, mul_comm]
@[simp] theorem q_zero : q 0 = 1 := by simp [q]
theorem q_pos (n : ℕ) : 0 < q n := one_div_pos.mpr (node_pos n)
theorem q_eq_pow (n : ℕ) : q n = (1 / 2 : ℝ) ^ n := by simp [q, node]
theorem q_add (n k : ℕ) : q (n + k) = q n * q k := by simp [q, node_add, div_eq_mul_inv, mul_comm]
theorem q_succ (n : ℕ) : q (n + 1) = q n / 2 := by rw [q_add]; norm_num [q, node]; ring
theorem q_antitone : Antitone q := by
  intro n k hnk
  exact one_div_le_one_div_of_le (node_pos n) (node_strictMono.monotone hnk)
theorem q_one_le_half (k : ℕ) : q (k + 1) ≤ 1 / 2 := by
  have h := q_antitone (show 1 ≤ k + 1 by omega)
  simpa [q, node] using h
theorem q_summable : Summable q := by
  exact (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).congr (fun n => (q_eq_pow n).symm)

theorem finiteCoefficient_zero (N n : ℕ) (hn : N < n) : finiteCoefficient N n = 0 := by
  simp only [finiteCoefficient, ite_eq_right (not_le.mpr hn)]

/-- The finite coefficient is precisely the literal Lagrange basis evaluation. -/
theorem finiteCoefficient_eq_basis_eval (N n : ℕ) (hn : n ≤ N) :
    finiteCoefficient N n = (Lagrange.basis (Finset.range (N + 1)) node n).eval (-1) := by
  simp only [finiteCoefficient, ite_eq_left hn, Lagrange.basis, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j hj
  simp [factor, Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]

/-- Genuine finite polynomial interpolation moments. -/
theorem finite_moment (N k : ℕ) (hk : k ≤ N) :
    (∑ n ∈ Finset.range (N + 1), finiteCoefficient N n * node n ^ k) = (-1 : ℝ) ^ k := by
  have hdegree : (Polynomial.X ^ k : ℝ[X]).degree < (Finset.range (N + 1)).card := by
    simp only [Polynomial.degree_X_pow, Finset.card_range]
    exact_mod_cast (Nat.lt_succ_of_le hk)
  have hpoly := Lagrange.eq_interpolate (f := (Polynomial.X ^ k : ℝ[X])) node_injective.injOn hdegree
  have he := congrArg (Polynomial.eval (-1)) hpoly
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro n hn
  rw [finiteCoefficient_eq_basis_eval N n (by simp only [Finset.mem_range] at hn; omega)]
  ring

/-- Equivalent finite moments in the reflection-node convention. -/
theorem finite_negative_moment (N k : ℕ) (hk : k ≤ N) :
    (∑ n ∈ Finset.range (N + 1), finiteCoefficient N n * (-node n) ^ k) = 1 := by
  have ht (n : ℕ) : finiteCoefficient N n * (-node n) ^ k =
      (-1 : ℝ) ^ k * (finiteCoefficient N n * node n ^ k) := by rw [neg_pow]; ring
  simp_rw [ht]
  rw [← Finset.mul_sum, finite_moment N k hk, ← mul_pow]
  norm_num

/-- Exact lower row of the finite interpolation product. -/
theorem finiteCoefficient_self (n : ℕ) : finiteCoefficient n n = lowerCoefficient n := by
  simp [finiteCoefficient, lowerCoefficient, Finset.range_add_one]

/-- Actual finite upper-factor recurrence. -/
theorem finiteCoefficient_succ (N n : ℕ) (hn : n ≤ N) :
    finiteCoefficient (N + 1) n = finiteCoefficient N n * factor n (N + 1) := by
  have hne : N + 1 ≠ n := by omega
  simp only [finiteCoefficient, ite_eq_left hn, ite_eq_left (show n ≤ N + 1 by omega)]
  rw [Finset.range_add_one, Finset.erase_insert_of_ne hne, Finset.prod_insert]
  · ring
  · simp

/-- Finite interpolation coefficients and actual tail products agree exactly. -/
theorem finiteCoefficient_tail (n M : ℕ) :
    finiteCoefficient (n + M) n = lowerCoefficient n * tailProduct n M := by
  induction M with
  | zero => simp [finiteCoefficient_self, tailProduct]
  | succ M ih =>
    rw [show n + (M + 1) = (n + M) + 1 by omega,
      finiteCoefficient_succ (n + M) n (by omega), ih]
    have hp : tailProduct n (M + 1) = tailProduct n M * tailFactor n M :=
      Finset.prod_range_succ _ _
    rw [hp]
    have hf : factor n (n + M + 1) = tailFactor n M := by
      unfold factor tailFactor
      rw [show n + M + 1 = n + 1 + M by omega]
      rw [show -1 - node (n + 1 + M) = -(1 + node (n + 1 + M)) by ring,
        show node n - node (n + 1 + M) = -(node (n + 1 + M) - node n) by ring]
      simp only [neg_div, div_neg, neg_neg]
    rw [hf]
    ring

/-- Exact normalized tail-factor formula in the actual reciprocal nodes. -/
theorem tailFactor_q (n k : ℕ) :
    tailFactor n k = (1 + q (n + 1 + k)) / (1 - q (k + 1)) := by
  have hp : node (n + 1 + k) = node n * node (k + 1) := by
    rw [show n + 1 + k = n + (k + 1) by omega, node_add]
  have hn := node_pos n
  have hk : 1 < node (k + 1) := by
    simpa only [node_zero] using node_strictMono (show 0 < k + 1 by omega)
  have hd : node n * node (k + 1) - node n ≠ 0 := by nlinarith
  have hd' : 1 - 1 / node (k + 1) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    exact (div_lt_one (by linarith)).mpr hk
  unfold tailFactor q
  rw [hp]
  field_simp [hn.ne', (node_pos (k + 1)).ne', hd, hd']
  ring

theorem tailFactor_sub_one (n k : ℕ) :
    tailFactor n k - 1 = (q (n + 1 + k) + q (k + 1)) / (1 - q (k + 1)) := by
  rw [tailFactor_q]
  have hd : 1 - q (k + 1) ≠ 0 := by linarith [q_one_le_half k]
  field_simp
  ring

theorem tailFactor_one_le (n k : ℕ) : 1 ≤ tailFactor n k := by
  have hd : 0 < 1 - q (k + 1) := by linarith [q_one_le_half k]
  have hp : 0 ≤ tailFactor n k - 1 := by
    rw [tailFactor_sub_one]
    exact div_nonneg (add_nonneg (q_pos (n + 1 + k)).le (q_pos (k + 1)).le) hd.le
  linarith

/-- Geometric domination of the actual upper product increments. -/
theorem tailFactor_increment_bound (n k : ℕ) :
    |tailFactor n k - 1| ≤ 2 * q k := by
  have hq : q (n + 1 + k) ≤ q (k + 1) := q_antitone (by omega)
  have hd : 0 < 1 - q (k + 1) := by linarith [q_one_le_half k]
  rw [abs_of_nonneg (sub_nonneg.mpr (tailFactor_one_le n k)), tailFactor_sub_one]
  apply (div_le_iff₀ hd).mpr
  have hle : q k ≤ 1 := by
    have h := q_one_le_half k
    rw [q_succ] at h
    linarith
  rw [q_succ] at *
  nlinarith [q_pos k]

/-- The literal upper product converges; no product limit is an input field. -/
theorem tailFactor_multipliable (n : ℕ) : Multipliable (tailFactor n) := by
  have h : Summable (fun k => tailFactor n k - 1) := by
    apply (q_summable.mul_left 2).of_norm_bounded
    intro k
    simpa only [Real.norm_eq_abs] using tailFactor_increment_bound n k
  have hh := Real.multipliable_one_add_of_summable h
  simpa only [add_sub_cancel] using hh

/-- The actual finite products tend to the specified infinite product. -/
theorem tailProduct_tendsto (n : ℕ) :
    Tendsto (tailProduct n) atTop (𝓝 (∏' k, tailFactor n k)) :=
  (tailFactor_multipliable n).tendsto_prod_tprod_nat

/-- The triangular finite coefficient limit is the one fixed actual sequence. -/
theorem finiteCoefficient_tendsto (n : ℕ) :
    Tendsto (fun N => finiteCoefficient N n) atTop (𝓝 (coefficient n)) := by
  have ht := (tendsto_const_nhds (x := lowerCoefficient n)).mul ((tailProduct_tendsto n).comp (tendsto_sub_atTop_nat n))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  have he := finiteCoefficient_tail n (N - n)
  simpa only [Nat.add_sub_of_le hN, Function.comp_def] using he.symm


/-- Exact finite geometric reciprocal sums. -/
theorem sum_q (N : ℕ) : (∑ j ∈ Finset.range N, q j) = 2 * (1 - q N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, q_succ]; ring

theorem sum_q_succ (N : ℕ) : (∑ j ∈ Finset.range N, q (j + 1)) = 1 - q N := by
  simp_rw [q_succ]
  rw [← Finset.sum_div, sum_q]
  ring

/-- The actual triangular Gaussian exponent. -/
def triangle (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (j + 1)

theorem triangle_succ (n : ℕ) : triangle (n + 1) = triangle n + (n + 1) :=
  Finset.sum_range_succ _ _

theorem triangle_eq (n : ℕ) : triangle n = n * (n + 1) / 2 := by
  have hs : triangle n = ∑ j ∈ Finset.range (n + 1), j := by
    simp only [triangle, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, Finset.sum_range_succ]
  rw [hs, Finset.sum_range_id]
  simp [Nat.mul_comm]

private theorem reverse_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, f (n - j)) = ∑ j ∈ Finset.range n, f (j + 1) := by
  calc
    _ = ∑ j ∈ Finset.range n, f (n - 1 - j + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      congr 1
      omega
    _ = _ := Finset.sum_range_reflect (fun j => f (j + 1)) n

private theorem reverse_prod (n : ℕ) (f : ℕ → ℝ) :
    (∏ j ∈ Finset.range n, f (n - j)) = ∏ j ∈ Finset.range n, f (j + 1) := by
  calc
    _ = ∏ j ∈ Finset.range n, f (n - 1 - j + 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      congr 1
      omega
    _ = _ := Finset.prod_range_reflect (fun j => f (j + 1)) n

/-- The exact product of the extracted lower dyadic decay factors. -/
theorem prod_lower_q (n : ℕ) : (∏ j ∈ Finset.range n, q (n - j)) = q (triangle n) := by
  rw [reverse_prod]
  simp only [q_eq_pow, triangle]
  exact Finset.prod_pow_eq_pow_sum _ _ _

private theorem ratio_exp_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyh : y ≤ 1 / 2) :
    (1 + x) / (1 - y) ≤ Real.exp (x + 2 * y) := by
  have hd : 0 < 1 - y := by linarith
  have hi : 1 / (1 - y) ≤ 1 + 2 * y := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hy (show 0 ≤ 1 - 2 * y by linarith)]
  calc
    _ = (1 + x) * (1 / (1 - y)) := by ring
    _ ≤ (1 + x) * (1 + 2 * y) := mul_le_mul_of_nonneg_left hi (by linarith)
    _ ≤ Real.exp x * Real.exp (2 * y) :=
      mul_le_mul (by simpa [add_comm] using Real.add_one_le_exp x)
        (by simpa [add_comm] using Real.add_one_le_exp (2 * y)) (by linarith) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

theorem factor_abs_lower (n j : ℕ) (hj : j < n) :
    |factor n j| = q (n - j) * ((1 + q j) / (1 - q (n - j))) := by
  have hd : 0 < node n - node j := sub_pos.mpr (node_strictMono hj)
  have hp : node n = node j * node (n - j) := by
    rw [← node_add, Nat.add_sub_of_le hj.le]
  have hb : 1 < node (n - j) := by
    simpa only [node_zero] using node_strictMono (show 0 < n - j by omega)
  have hq : 1 - 1 / node (n - j) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    exact (div_lt_one (node_pos _)).mpr hb
  rw [factor, abs_div, abs_of_neg (by linarith [node_pos j]), abs_of_pos hd]
  unfold q
  rw [hp]
  field_simp [(node_pos j).ne', (node_pos (n - j)).ne', hq, hd.ne']
  ring

/-- Quantified lower-product Gaussian bound with the retained numerator correction. -/
theorem lowerCoefficient_bound (n : ℕ) :
    |lowerCoefficient n| ≤ q (triangle n) * Real.exp (4 - 4 * q n) := by
  have hf (j : ℕ) (hj : j ∈ Finset.range n) :
      |factor n j| ≤ q (n - j) * Real.exp (q j + 2 * q (n - j)) := by
    have h := Finset.mem_range.mp hj
    rw [factor_abs_lower n j h]
    apply mul_le_mul_of_nonneg_left
    · apply ratio_exp_bound _ _ (q_pos _).le (q_pos _).le
      have hq := q_antitone (show 1 ≤ n - j by omega)
      simpa [q, node] using hq
    · exact (q_pos _).le
  calc
    _ = ∏ j ∈ Finset.range n, |factor n j| := by simp [lowerCoefficient, Finset.abs_prod]
    _ ≤ ∏ j ∈ Finset.range n, (q (n - j) * Real.exp (q j + 2 * q (n - j))) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hf
    _ = q (triangle n) * Real.exp (4 - 4 * q n) := by
      rw [Finset.prod_mul_distrib, prod_lower_q, ← Real.exp_sum]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_q, reverse_sum, sum_q_succ]
      ring

/-- Exact finite upper exponential majorant, including both reciprocal families. -/
theorem tailProduct_bound (n M : ℕ) : tailProduct n M ≤ Real.exp (2 + q n) := by
  have hfactor (k : ℕ) : tailFactor n k ≤ Real.exp (q (n + 1 + k) + 2 * q (k + 1)) := by
    rw [tailFactor_q]
    exact ratio_exp_bound _ _ (q_pos _).le (q_pos _).le (q_one_le_half k)
  have hs : (∑ k ∈ Finset.range M, (q (n + 1 + k) + 2 * q (k + 1))) =
      (2 + q n) * (1 - q M) := by
    have hq (k : ℕ) : q (n + 1 + k) = q n * q (k + 1) := by
      rw [show n + 1 + k = n + (k + 1) by omega, q_add]
    simp_rw [hq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_q_succ]
    ring
  calc
    _ ≤ ∏ k ∈ Finset.range M, Real.exp (q (n + 1 + k) + 2 * q (k + 1)) :=
      Finset.prod_le_prod₀ (fun k _ => (zero_le_one.trans (tailFactor_one_le n k))) (fun k _ => hfactor k)
    _ = Real.exp ((2 + q n) * (1 - q M)) := by rw [← Real.exp_sum, hs]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [q_pos n, q_pos M])

theorem tailProduct_nonneg (n M : ℕ) : 0 ≤ tailProduct n M :=
  Finset.prod_nonneg (fun k _ => zero_le_one.trans (tailFactor_one_le n k))

theorem tail_tprod_nonneg (n : ℕ) : 0 ≤ ∏' k, tailFactor n k :=
  ge_of_tendsto' (tailProduct_tendsto n) (tailProduct_nonneg n)

theorem tail_tprod_bound (n : ℕ) : (∏' k, tailFactor n k) ≤ Real.exp (2 + q n) :=
  (tailFactor_multipliable n).tprod_le_of_prod_range_le (tailProduct_bound n)

/-- The actual fixed coefficients have one uniform dyadic Gaussian bound. -/
theorem coefficient_bound (n : ℕ) :
    |coefficient n| ≤ Real.exp 6 / node (n * (n + 1) / 2) := by
  calc
    _ = |lowerCoefficient n| * (∏' k, tailFactor n k) := by
      rw [coefficient, abs_mul, abs_of_nonneg (tail_tprod_nonneg n)]
    _ ≤ (q (triangle n) * Real.exp (4 - 4 * q n)) * Real.exp (2 + q n) :=
      mul_le_mul (lowerCoefficient_bound n) (tail_tprod_bound n)
        (tail_tprod_nonneg n) (mul_nonneg (q_pos _).le (Real.exp_pos _).le)
    _ = q (triangle n) * Real.exp (6 - 3 * q n) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ q (triangle n) * Real.exp 6 := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [q_pos n])) (q_pos _).le
    _ = _ := by rw [triangle_eq, q]; ring

/-- The same uniform bound holds throughout the actual triangular finite approximants. -/
theorem finiteCoefficient_bound (N n : ℕ) :
    |finiteCoefficient N n| ≤ Real.exp 6 / node (n * (n + 1) / 2) := by
  by_cases hn : n ≤ N
  · have he := finiteCoefficient_tail n (N - n)
    rw [Nat.add_sub_of_le hn] at he
    rw [he, abs_mul, abs_of_nonneg (tailProduct_nonneg n (N - n))]
    calc
      _ ≤ (q (triangle n) * Real.exp (4 - 4 * q n)) * Real.exp (2 + q n) :=
        mul_le_mul (lowerCoefficient_bound n) (tailProduct_bound n (N - n))
          (tailProduct_nonneg n (N - n)) (mul_nonneg (q_pos _).le (Real.exp_pos _).le)
      _ = q (triangle n) * Real.exp (6 - 3 * q n) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ q (triangle n) * Real.exp 6 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [q_pos n])) (q_pos _).le
      _ = _ := by rw [triangle_eq, q]; ring
  · rw [finiteCoefficient_zero N n (by omega), abs_zero]
    exact div_nonneg (Real.exp_pos _).le (node_pos _).le

/-- One common Gaussian majorant for each prescribed polynomial weight. -/
def majorant (k n : ℕ) : ℝ := Real.exp 6 * q (triangle n) * node n ^ k

theorem majorant_pos (k n : ℕ) : 0 < majorant k n :=
  mul_pos (mul_pos (Real.exp_pos _) (q_pos _)) (pow_pos (node_pos _) _)

theorem majorant_succ (k n : ℕ) :
    majorant k (n + 1) = majorant k n * (node k * q (n + 1)) := by
  unfold majorant
  rw [triangle_succ, q_add, node_succ, mul_pow]
  rw [show node k = (2 : ℝ) ^ k by rfl]
  ring

/-- Weighted Gaussian summability, proved by an eventual genuine ratio bound. -/
theorem majorant_summable (k : ℕ) : Summable (majorant k) := by
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hratio : node k * q (n + 1) ≤ 1 / 2 := by
    have hp := node_strictMono.monotone hn
    have hd : 0 < node (n + 1) := node_pos _
    rw [q, mul_one_div]
    apply (div_le_iff₀ hd).mpr
    rw [node_succ]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (majorant_pos k (n + 1)),
    abs_of_pos (majorant_pos k n), majorant_succ]
  calc
    _ ≤ majorant k n * (1 / 2) := mul_le_mul_of_nonneg_left hratio (majorant_pos k n).le
    _ = _ := by ring

theorem coefficient_weight_bound (k n : ℕ) : |coefficient n| * node n ^ k ≤ majorant k n := by
  have h := mul_le_mul_of_nonneg_right (coefficient_bound n) (pow_pos (node_pos n) k).le
  simpa only [majorant, q, triangle_eq, div_eq_mul_inv, mul_assoc, one_mul] using h

theorem finiteCoefficient_weight_bound (N k n : ℕ) :
    |finiteCoefficient N n| * node n ^ k ≤ majorant k n := by
  have h := mul_le_mul_of_nonneg_right (finiteCoefficient_bound N n) (pow_pos (node_pos n) k).le
  simpa only [majorant, q, triangle_eq, div_eq_mul_inv, mul_assoc, one_mul] using h

/-- All polynomially weighted absolute coefficients of the single fixed sequence converge. -/
theorem coefficient_weighted_summable (k : ℕ) :
    Summable (fun n => |coefficient n| * node n ^ k) := by
  apply (majorant_summable k).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_pos (node_pos n) k).le)]
  exact coefficient_weight_bound k n

/-- Each finite triangular sum is exactly its original finite interpolation row. -/
theorem finite_negative_tsum (N k : ℕ) :
    (∑' n, finiteCoefficient N n * (-node n) ^ k) =
      ∑ n ∈ Finset.range (N + 1), finiteCoefficient N n * (-node n) ^ k := by
  apply tsum_eq_sum
  intro n hn
  have hN : N < n := by simp only [Finset.mem_range, not_lt] at hn; omega
  rw [finiteCoefficient_zero N n hN, zero_mul]

/-- Tannery's theorem applies to the actual triangular coefficients with one common majorant. -/
theorem negative_moment_tendsto (k : ℕ) :
    Tendsto (fun N => ∑' n, finiteCoefficient N n * (-node n) ^ k) atTop
      (𝓝 (∑' n, coefficient n * (-node n) ^ k)) := by
  apply tendsto_tsum_of_dominated_convergence (majorant_summable k)
  · intro n
    exact (finiteCoefficient_tendsto n).mul_const _
  · filter_upwards [] with N
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (node_pos n)]
    exact finiteCoefficient_weight_bound N k n

/-- Every reflection-node moment of the same actual fixed sequence is one. -/
theorem coefficient_negative_moment (k : ℕ) :
    (∑' n, coefficient n * (-node n) ^ k) = 1 := by
  have ht : Tendsto (fun N => ∑' n, finiteCoefficient N n * (-node n) ^ k)
      atTop (𝓝 (1 : ℝ)) := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    exact (finite_negative_tsum N k |>.trans (finite_negative_moment N k hN)).symm
  exact tendsto_nhds_unique (negative_moment_tendsto k) ht

/-- Absolute summability of the actual reflection-node moment series. -/
theorem coefficient_negative_moment_summable (k : ℕ) :
    Summable (fun n => coefficient n * (-node n) ^ k) := by
  apply (coefficient_weighted_summable k).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (node_pos n)]
end KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients
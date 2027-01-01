import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Finite Fourier coefficients in the native SOURCE cap/heat calculation.

The normal deck generator is the actual `exp (2*pi*I/n)`. Only that generator
is primitive: the character exponent `q` may have any gcd with `n`, including
the order-two case. The three Laurent-polynomial/rational coefficients below
are the unit-root forms of `(1-cos(q theta))`,
`(1-cos(q theta))*csc(theta/2)^2`, and `sin(q theta)*cot(theta/2)`.

The finite identities are proved by geometric-sum orthogonality, a finite
double sum, and removal of the identity element. No index, heat limit, new
global Input, or identification of the actual full-axis D0 is asserted here.
The same-operator analytic connections are separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open scoped BigOperators
open Finset

namespace KnotHolonomy.ContractRevision20261109.SourceFiniteFourier

/-- Positive normal deck generator, before choosing its possibly nonprimitive character. -/
def deckRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

theorem deckRoot_isPrimitiveRoot {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (deckRoot n) n :=
  Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt hn)

/-- The k-th deck power is the actual positive normal rotation with angle 2*pi*k/n. -/
theorem deckRoot_pow_eq_exp (n k : ℕ) :
    (deckRoot n) ^ k =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ))) := by
  rw [deckRoot, ← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  ring

/-- The nonidentity deck elements are indexed once, without coprimality filters. -/
def nonIdentity (n : ℕ) : Finset ℕ := (range n).erase 0

def geometricSum (q : ℕ) (z : ℂ) : ℂ := ∑ r ∈ range q, z ^ r

def cosinePolynomial (q : ℕ) (z : ℂ) : ℂ :=
  (z ^ q + (z⁻¹) ^ q) / 2

def firstCoefficient (q : ℕ) (z : ℂ) : ℂ := 1 - cosinePolynomial q z

def cscPolynomial (q : ℕ) (z : ℂ) : ℂ :=
  2 * (geometricSum q z * geometricSum q z⁻¹)

def cotPolynomial (q : ℕ) (z : ℂ) : ℂ :=
  geometricSum q z + geometricSum q z⁻¹ + cosinePolynomial q z - 1

/-- Laurent-rational form of the second trigonometric coefficient. -/
def cscCoefficient (q : ℕ) (z : ℂ) : ℂ :=
  2 * (2 - z ^ q - (z⁻¹) ^ q) / ((1 - z) * (1 - z⁻¹))

/-- Laurent-rational form of the third trigonometric coefficient. -/
def cotCoefficient (q : ℕ) (z : ℂ) : ℂ :=
  ((z ^ q - (z⁻¹) ^ q) * (z + 1)) / (2 * (z - 1))

@[simp] theorem geometricSum_one (q : ℕ) : geometricSum q 1 = (q : ℂ) := by
  simp [geometricSum]

@[simp] theorem cosinePolynomial_one (q : ℕ) : cosinePolynomial q 1 = 1 := by
  norm_num [cosinePolynomial]

@[simp] theorem firstCoefficient_one (q : ℕ) : firstCoefficient q 1 = 0 := by
  simp [firstCoefficient]

@[simp] theorem cscPolynomial_one (q : ℕ) : cscPolynomial q 1 = 2 * (q : ℂ) ^ 2 := by
  simp [cscPolynomial, pow_two]

@[simp] theorem cotPolynomial_one (q : ℕ) : cotPolynomial q 1 = 2 * (q : ℂ) := by
  simp [cotPolynomial]
  ring

private theorem sum_nonIdentity {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) :
    (∑ k ∈ nonIdentity n, f k) = (∑ k ∈ range n, f k) - f 0 := by
  apply eq_sub_iff_add_eq.mpr
  exact Finset.sum_erase_add (range n) f (mem_range.mpr hn)

private theorem geometricSum_mul (q : ℕ) (z : ℂ) :
    (1 - z) * geometricSum q z = 1 - z ^ q := by
  exact mul_neg_geom_sum z q

/-- Orthogonality needs only a nontrivial root, not a primitive character. -/
private theorem sum_powers_eq_zero {n : ℕ} {w : ℂ}
    (hw : w ≠ 1) (hwn : w ^ n = 1) : (∑ k ∈ range n, w ^ k) = 0 := by
  refine eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne hw.symm) ?_
  rw [mul_neg_geom_sum, hwn, sub_self]

theorem sum_character_eq_zero {n q : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hq0 : 0 < q) (hqn : q < n) :
    (∑ k ∈ range n, (z ^ q) ^ k) = 0 := by
  apply sum_powers_eq_zero (hz.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hq0) hqn)
  rw [← pow_mul, Nat.mul_comm q n, pow_mul, hz.pow_eq_one, one_pow]

theorem sum_deckCharacter_eq_zero {n q : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hq0 : 0 < q) (hqn : q < n) :
    (∑ k ∈ range n, (z ^ k) ^ q) = 0 := by
  calc
    _ = ∑ k ∈ range n, (z ^ q) ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← pow_mul, Nat.mul_comm k q, pow_mul]
    _ = 0 := sum_character_eq_zero hz hq0 hqn

/-- The finite Fourier pairing on exponents smaller than the normal order. -/
theorem sum_character_pair {n r s : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hn : 0 < n) (hr : r < n) (hs : s < n) :
    (∑ k ∈ range n, (z ^ k) ^ r * ((z⁻¹) ^ k) ^ s) =
      if r = s then (n : ℂ) else 0 := by
  have hz0 : z ≠ 0 := (hz.isUnit (Nat.ne_of_gt hn)).ne_zero
  by_cases hrs : r = s
  · subst s
    rw [ite_eq_left rfl]
    have hterm (k : ℕ) : (z ^ k) ^ r * ((z⁻¹) ^ k) ^ r = 1 := by
      rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hz0]
      simp
    calc
      _ = ∑ _k ∈ range n, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro k _
        exact hterm k
      _ = (n : ℂ) := by simp
  · rw [ite_eq_right hrs]
    let w : ℂ := z ^ r * (z⁻¹) ^ s
    have hw : w ≠ 1 := by
      intro h
      have heq : z ^ r = z ^ s := by
        calc
          z ^ r = w * z ^ s := by
            dsimp [w]
            rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz0), mul_one]
          _ = z ^ s := by rw [h, one_mul]
      exact hrs (hz.pow_inj hr hs heq)
    have hwn : w ^ n = 1 := by
      have hrn : (z ^ r) ^ n = 1 := by
        rw [← pow_mul, Nat.mul_comm r n, pow_mul, hz.pow_eq_one, one_pow]
      have hsn : ((z⁻¹) ^ s) ^ n = 1 := by
        rw [← pow_mul, Nat.mul_comm s n, pow_mul, hz.inv.pow_eq_one, one_pow]
      simp only [w, mul_pow, hrn, hsn, mul_one]
    calc
      _ = ∑ k ∈ range n, w ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        have hkr : (z ^ k) ^ r = (z ^ r) ^ k := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm k r]
        have hks : ((z⁻¹) ^ k) ^ s = ((z⁻¹) ^ s) ^ k := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm k s]
        rw [hkr, hks, ← mul_pow]
      _ = 0 := sum_powers_eq_zero hw hwn

theorem sum_geometricSum {n q : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hq0 : 0 < q) (hqn : q < n) :
    (∑ k ∈ range n, geometricSum q (z ^ k)) = (n : ℂ) := by
  unfold geometricSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ r ∈ range q, if r = 0 then (n : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hr0 : r = 0
      · subst r
        simp
      · rw [ite_eq_right hr0]
        exact sum_deckCharacter_eq_zero hz (Nat.pos_of_ne_zero hr0)
          (lt_trans (mem_range.mp hr) hqn)
    _ = (n : ℂ) := by simp [hq0]

/-- Parseval for the actual length-q polynomial, proved by a finite double sum. -/
theorem sum_geometricSum_pair {n q : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hn : 0 < n) (hqn : q < n) :
    (∑ k ∈ range n, geometricSum q (z ^ k) * geometricSum q ((z⁻¹) ^ k)) =
      (n : ℂ) * (q : ℂ) := by
  calc
    _ = ∑ k ∈ range n, ∑ r ∈ range q,
        ∑ s ∈ range q, (z ^ k) ^ r * ((z⁻¹) ^ k) ^ s := by
      apply Finset.sum_congr rfl
      intro k _
      unfold geometricSum
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
    _ = ∑ r ∈ range q, ∑ s ∈ range q,
        ∑ k ∈ range n, (z ^ k) ^ r * ((z⁻¹) ^ k) ^ s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    _ = ∑ r ∈ range q, ∑ s ∈ range q, if r = s then (n : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      exact sum_character_pair hz hn (lt_trans (mem_range.mp hr) hqn)
        (lt_trans (mem_range.mp hs) hqn)
    _ = ∑ _r ∈ range q, (n : ℂ) := by
      apply Finset.sum_congr rfl
      intro r hr
      simp [hr]
    _ = (n : ℂ) * (q : ℂ) := by simp [mul_comm]

private theorem sum_cosinePolynomial {n q : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hq0 : 0 < q) (hqn : q < n) :
    (∑ k ∈ range n, cosinePolynomial q (z ^ k)) = 0 := by
  simp only [cosinePolynomial, ← inv_pow, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib,
    sum_deckCharacter_eq_zero hz hq0 hqn, sum_deckCharacter_eq_zero hz.inv hq0 hqn]
  simp

theorem sum_firstCoefficient {n q : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hq0 : 0 < q) (hqn : q < n) :
    (∑ k ∈ nonIdentity n, firstCoefficient q (z ^ k)) = (n : ℂ) := by
  have hn : 0 < n := lt_trans hq0 hqn
  rw [sum_nonIdentity hn]
  simp only [firstCoefficient, Finset.sum_sub_distrib, sum_cosinePolynomial hz hq0 hqn,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_zero,
    pow_zero, cosinePolynomial_one, sub_self]

theorem sum_cscPolynomial {n q : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hq0 : 0 < q) (hqn : q < n) :
    (∑ k ∈ nonIdentity n, cscPolynomial q (z ^ k)) =
      2 * (q : ℂ) * ((n : ℂ) - (q : ℂ)) := by
  have hn : 0 < n := lt_trans hq0 hqn
  rw [sum_nonIdentity hn]
  simp only [pow_zero, cscPolynomial_one]
  have hall : (∑ k ∈ range n, cscPolynomial q (z ^ k)) =
      2 * ((n : ℂ) * (q : ℂ)) := by
    simp only [cscPolynomial, ← inv_pow]
    rw [← Finset.mul_sum, sum_geometricSum_pair hz hn hqn]
  rw [hall]
  ring

theorem sum_cotPolynomial {n q : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hq0 : 0 < q) (hqn : q < n) :
    (∑ k ∈ nonIdentity n, cotPolynomial q (z ^ k)) =
      (n : ℂ) - 2 * (q : ℂ) := by
  have hn : 0 < n := lt_trans hq0 hqn
  rw [sum_nonIdentity hn]
  simp only [pow_zero, cotPolynomial_one]
  have hinv : (∑ k ∈ range n, geometricSum q ((z ^ k)⁻¹)) = (n : ℂ) := by
    simpa only [← inv_pow] using sum_geometricSum hz.inv hq0 hqn
  have hall : (∑ k ∈ range n, cotPolynomial q (z ^ k)) = (n : ℂ) := by
    simp only [cotPolynomial, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_geometricSum hz hq0 hqn, hinv, sum_cosinePolynomial hz hq0 hqn,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  rw [hall]

/-- The second polynomial is the exact Laurent-rational heat coefficient off identity. -/
theorem cscPolynomial_eq_coefficient (q : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    cscPolynomial q z = cscCoefficient q z := by
  have hi1 : z⁻¹ ≠ 1 := by
    intro h
    apply hz1
    have hi := congrArg (fun w : ℂ => w⁻¹) h
    simpa only [inv_inv, inv_one] using hi
  have hd : (1 - z) * (1 - z⁻¹) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hz1.symm) (sub_ne_zero.mpr hi1.symm)
  apply (eq_div_iff hd).mpr
  change (2 * (geometricSum q z * geometricSum q z⁻¹)) * ((1 - z) * (1 - z⁻¹)) = _
  calc
    _ = 2 * (((1 - z) * geometricSum q z) * ((1 - z⁻¹) * geometricSum q z⁻¹)) := by ring
    _ = 2 * ((1 - z ^ q) * (1 - (z⁻¹) ^ q)) := by
      rw [geometricSum_mul, geometricSum_mul]
    _ = 2 * (1 - z ^ q - (z⁻¹) ^ q + z ^ q * (z⁻¹) ^ q) := by ring
    _ = 2 * (2 - z ^ q - (z⁻¹) ^ q) := by
      rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
      ring

/-- The third polynomial is the exact Laurent-rational heat coefficient off identity. -/
theorem cotPolynomial_eq_coefficient (q : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    cotPolynomial q z = cotCoefficient q z := by
  have hA : (z - 1) * geometricSum q z = z ^ q - 1 := by
    calc
      _ = -((1 - z) * geometricSum q z) := by ring
      _ = -(1 - z ^ q) := by rw [geometricSum_mul]
      _ = z ^ q - 1 := by ring
  have hB : (z - 1) * geometricSum q z⁻¹ = z * (1 - (z⁻¹) ^ q) := by
    calc
      _ = z * ((1 - z⁻¹) * geometricSum q z⁻¹) := by
        rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hz0]
      _ = z * (1 - (z⁻¹) ^ q) := by rw [geometricSum_mul]
  apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (sub_ne_zero.mpr hz1))).mpr
  change (geometricSum q z + geometricSum q z⁻¹ + (z ^ q + (z⁻¹) ^ q) / 2 - 1) *
    (2 * (z - 1)) = _
  calc
    _ = 2 * ((z - 1) * geometricSum q z) + 2 * ((z - 1) * geometricSum q z⁻¹) +
      (z ^ q + (z⁻¹) ^ q - 2) * (z - 1) := by ring
    _ = 2 * (z ^ q - 1) + 2 * (z * (1 - (z⁻¹) ^ q)) +
      (z ^ q + (z⁻¹) ^ q - 2) * (z - 1) := by rw [hA, hB]
    _ = (z ^ q - (z⁻¹) ^ q) * (z + 1) := by ring

/-- All three required finite coefficients, with nonprimitive q allowed. -/
theorem finite_sector_sums {n q : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hq0 : 0 < q) (hqn : q < n) :
    (∑ k ∈ nonIdentity n, firstCoefficient q (z ^ k)) = (n : ℂ) ∧
    (∑ k ∈ nonIdentity n, cscCoefficient q (z ^ k)) =
      2 * (q : ℂ) * ((n : ℂ) - (q : ℂ)) ∧
    (∑ k ∈ nonIdentity n, cotCoefficient q (z ^ k)) =
      (n : ℂ) - 2 * (q : ℂ) := by
  have hn : 0 < n := lt_trans hq0 hqn
  have hz0 : z ≠ 0 := (hz.isUnit (Nat.ne_of_gt hn)).ne_zero
  refine ⟨sum_firstCoefficient hz hq0 hqn, ?_, ?_⟩
  · rw [← sum_cscPolynomial hz hq0 hqn]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hk0, hkn⟩ := mem_erase.mp hk
    exact (cscPolynomial_eq_coefficient q (pow_ne_zero _ hz0)
      (hz.pow_ne_one_of_pos_of_lt hk0 (mem_range.mp hkn))).symm
  · rw [← sum_cotPolynomial hz hq0 hqn]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hk0, hkn⟩ := mem_erase.mp hk
    exact (cotPolynomial_eq_coefficient q (pow_ne_zero _ hz0)
      (hz.pow_ne_one_of_pos_of_lt hk0 (mem_range.mp hkn))).symm

/-- The original compatible holonomy supplies the strict q range; no coprimality is added. -/
theorem compatible_character_bounds {n ell : ℕ} {omega : ℝ}
    (hn : 0 < n) (homega0 : 0 < omega) (homega : omega < 1 / 2)
    (hcompatible : (n : ℝ) * omega = (ell : ℝ)) :
    0 < 2 * ell ∧ 2 * ell < n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hell0 : 0 < (ell : ℝ) := by rw [← hcompatible]; exact mul_pos hnR homega0
  have helln : 2 * (ell : ℝ) < (n : ℝ) := by
    have h := mul_lt_mul_of_pos_left homega hnR
    rw [hcompatible] at h
    nlinarith
  constructor
  · have h : 0 < (2 * ell : ℕ) := by exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) hell0)
    exact h
  · exact_mod_cast helln

/-- The chosen power is exactly the original physical root character exp(4*pi*i*omega). -/
theorem deckRoot_character_eq {n ell : ℕ} {omega : ℝ}
    (hn : 0 < n) (hcompatible : (n : ℝ) * omega = (ell : ℝ)) :
    (deckRoot n) ^ (2 * ell) =
      Complex.exp (4 * (Real.pi : ℂ) * Complex.I * (omega : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hC : (n : ℂ) * (omega : ℂ) = (ell : ℂ) := by exact_mod_cast hcompatible
  rw [deckRoot, ← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  push_cast
  rw [← hC]
  field_simp [hnC]
  ring

/-- Actual compatible SOURCE specialization, supplying the primitive normal generator. -/
theorem actual_source_sector_sums {n ell : ℕ} {omega : ℝ}
    (hn : 0 < n) (homega0 : 0 < omega) (homega : omega < 1 / 2)
    (hcompatible : (n : ℝ) * omega = (ell : ℝ)) :
    (∑ k ∈ nonIdentity n, firstCoefficient (2 * ell) ((deckRoot n) ^ k)) = (n : ℂ) ∧
    (∑ k ∈ nonIdentity n, cscCoefficient (2 * ell) ((deckRoot n) ^ k)) =
      2 * ((2 * ell : ℕ) : ℂ) * ((n : ℂ) - ((2 * ell : ℕ) : ℂ)) ∧
    (∑ k ∈ nonIdentity n, cotCoefficient (2 * ell) ((deckRoot n) ^ k)) =
      (n : ℂ) - 2 * ((2 * ell : ℕ) : ℂ) := by
  obtain ⟨hq0, hqn⟩ := compatible_character_bounds hn homega0 homega hcompatible
  exact finite_sector_sums (deckRoot_isPrimitiveRoot hn) hq0 hqn

#print axioms finite_sector_sums
#print axioms compatible_character_bounds
#print axioms deckRoot_character_eq
#print axioms actual_source_sector_sums

end KnotHolonomy.ContractRevision20261109.SourceFiniteFourier

end

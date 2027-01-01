import KnotHolonomy.ContractRevision20261109.SourceFiniteFourier

/-!
Euler and half-angle bridge for the finite native SOURCE heat coefficients.

This module proves literal real trigonometric finite sums from the already
verified Laurent-rational identities. The normal root is `exp (2*pi*I/n)`;
the character exponent `q = 2*ell` is not required to be primitive.

The final density identities are exact finite algebra for the displayed N4
expression. They do not identify a heat kernel, an operator domain, a local
trace, or an analytic index with that expression.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open scoped BigOperators
open Finset

namespace KnotHolonomy.ContractRevision20261109.SourceHeatFourierBridge

open SourceFiniteFourier

/-- The actual complex rotation through the real angle `theta`. -/
def rotation (theta : ℝ) : ℂ := Complex.exp ((theta : ℂ) * Complex.I)

theorem rotation_ne_zero (theta : ℝ) : rotation theta ≠ 0 :=
  Complex.exp_ne_zero _

theorem rotation_euler (theta : ℝ) :
    rotation theta = (Real.cos theta : ℂ) + (Real.sin theta : ℂ) * Complex.I :=
  Complex.exp_ofReal_mul_I theta

theorem rotation_inv (theta : ℝ) : (rotation theta)⁻¹ = rotation (-theta) := by
  unfold rotation
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem rotation_pow (q : ℕ) (theta : ℝ) :
    (rotation theta) ^ q = rotation ((q : ℝ) * theta) := by
  unfold rotation
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem rotation_pow_add_inv_pow (q : ℕ) (theta : ℝ) :
    (rotation theta) ^ q + ((rotation theta)⁻¹) ^ q =
      2 * (Real.cos ((q : ℝ) * theta) : ℂ) := by
  rw [inv_pow, rotation_pow, rotation_inv, rotation_euler, rotation_euler]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem rotation_pow_sub_inv_pow (q : ℕ) (theta : ℝ) :
    (rotation theta) ^ q - ((rotation theta)⁻¹) ^ q =
      2 * Complex.I * (Real.sin ((q : ℝ) * theta) : ℂ) := by
  rw [inv_pow, rotation_pow, rotation_inv, rotation_euler, rotation_euler]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem rotation_add_inv (theta : ℝ) :
    rotation theta + (rotation theta)⁻¹ = 2 * (Real.cos theta : ℂ) := by
  simpa only [pow_one, Nat.cast_one, one_mul] using rotation_pow_add_inv_pow 1 theta

theorem rotation_sub_inv (theta : ℝ) :
    rotation theta - (rotation theta)⁻¹ = 2 * Complex.I * (Real.sin theta : ℂ) := by
  simpa only [pow_one, Nat.cast_one, one_mul] using rotation_pow_sub_inv_pow 1 theta

theorem rotation_half_sq (theta : ℝ) : rotation (theta / 2) ^ 2 = rotation theta := by
  rw [rotation_pow]
  congr 1
  norm_num
  ring

theorem rotation_add_one (theta : ℝ) :
    rotation theta + 1 =
      2 * (Real.cos (theta / 2) : ℂ) * rotation (theta / 2) := by
  calc
    _ = rotation (theta / 2) *
        (rotation (theta / 2) + (rotation (theta / 2))⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ (rotation_ne_zero _), ← pow_two, rotation_half_sq]
    _ = _ := by rw [rotation_add_inv]; ring

theorem rotation_sub_one (theta : ℝ) :
    rotation theta - 1 =
      2 * Complex.I * (Real.sin (theta / 2) : ℂ) * rotation (theta / 2) := by
  calc
    _ = rotation (theta / 2) *
        (rotation (theta / 2) - (rotation (theta / 2))⁻¹) := by
      rw [mul_sub, mul_inv_cancel₀ (rotation_ne_zero _), ← pow_two, rotation_half_sq]
    _ = _ := by rw [rotation_sub_inv]; ring

theorem rotation_half_denominator (theta : ℝ) :
    (1 - rotation theta) * (1 - (rotation theta)⁻¹) =
      4 * (Real.sin (theta / 2) : ℂ) ^ 2 := by
  have hhalf : Real.cos theta = 1 - 2 * Real.sin (theta / 2) ^ 2 := by
    convert Real.cos_two_mul_eq_one_sub (theta / 2) using 1
    congr 1
    ring
  calc
    _ = 1 - rotation theta - (rotation theta)⁻¹ +
        rotation theta * (rotation theta)⁻¹ := by ring
    _ = 2 - (rotation theta + (rotation theta)⁻¹) := by
      rw [mul_inv_cancel₀ (rotation_ne_zero _)]; ring
    _ = 4 * (Real.sin (theta / 2) : ℂ) ^ 2 := by
      rw [rotation_add_inv, hhalf]
      push_cast
      ring

/-- Euler's formula identifies the first Laurent coefficient pointwise. -/
theorem firstCoefficient_rotation (q : ℕ) (theta : ℝ) :
    firstCoefficient q (rotation theta) =
      ((1 - Real.cos ((q : ℝ) * theta) : ℝ) : ℂ) := by
  unfold firstCoefficient cosinePolynomial
  rw [rotation_pow_add_inv_pow]
  push_cast
  ring

/-- The factor four in the normal determinant cancels the numerator factor four. -/
theorem cscCoefficient_rotation (q : ℕ) (theta : ℝ) :
    cscCoefficient q (rotation theta) =
      (((1 - Real.cos ((q : ℝ) * theta)) / Real.sin (theta / 2) ^ 2 : ℝ) : ℂ) := by
  unfold cscCoefficient
  rw [rotation_half_denominator]
  calc
    _ = (4 * (1 - (Real.cos ((q : ℝ) * theta) : ℂ))) /
        (4 * (Real.sin (theta / 2) : ℂ) ^ 2) := by
      congr 1
      calc
        _ = 4 - 2 * ((rotation theta) ^ q + ((rotation theta)⁻¹) ^ q) := by ring
        _ = _ := by rw [rotation_pow_add_inv_pow]; ring
    _ = (1 - (Real.cos ((q : ℝ) * theta) : ℂ)) /
        (Real.sin (theta / 2) : ℂ) ^ 2 := by
      exact mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)
    _ = _ := by push_cast; rfl

/-- The sign of the cotangent coefficient follows from the positive rotation. -/
theorem cotCoefficient_rotation (q : ℕ) (theta : ℝ) :
    cotCoefficient q (rotation theta) =
      ((Real.sin ((q : ℝ) * theta) * Real.cot (theta / 2) : ℝ) : ℂ) := by
  unfold cotCoefficient
  rw [rotation_pow_sub_inv_pow, rotation_add_one, rotation_sub_one]
  calc
    _ = ((4 * Complex.I * rotation (theta / 2)) *
        ((Real.sin ((q : ℝ) * theta) : ℂ) * (Real.cos (theta / 2) : ℂ))) /
        ((4 * Complex.I * rotation (theta / 2)) * (Real.sin (theta / 2) : ℂ)) := by
      congr 1 <;> ring
    _ = ((Real.sin ((q : ℝ) * theta) : ℂ) * (Real.cos (theta / 2) : ℂ)) /
        (Real.sin (theta / 2) : ℂ) := by
      exact mul_div_mul_left _ _ (mul_ne_zero
        (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.I_ne_zero)
        (rotation_ne_zero _))
    _ = _ := by rw [Real.cot_eq_cos_div_sin]; push_cast; ring

/-- The positive angle of the k-th element of the actual normal deck group. -/
def deckAngle (n k : ℕ) : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)

theorem deckRoot_pow_eq_rotation (n k : ℕ) :
    (deckRoot n) ^ k = rotation (deckAngle n k) := by
  rw [deckRoot_pow_eq_exp, rotation, deckAngle]
  congr 1
  push_cast
  ring

/-- Every actual nonidentity deck sector has a nonsingular half-angle denominator. -/
theorem deckAngle_half_sin_ne_zero {n k : ℕ} (hn : 0 < n)
    (hk : k ∈ nonIdentity n) : Real.sin (deckAngle n k / 2) ≠ 0 := by
  obtain ⟨hk0, hkn⟩ := Finset.mem_erase.mp hk
  have hz1 : rotation (deckAngle n k) ≠ 1 := by
    rw [← deckRoot_pow_eq_rotation]
    exact (deckRoot_isPrimitiveRoot hn).pow_ne_one_of_pos_of_lt hk0 (mem_range.mp hkn)
  intro hs
  apply hz1
  have h := rotation_sub_one (deckAngle n k)
  simp only [hs, Complex.ofReal_zero, mul_zero, zero_mul] at h
  exact sub_eq_zero.mp h

/-- The actual compatible character has the physical angle 4*pi*omega*k. -/
theorem compatible_character_angle {n ell : ℕ} {omega : ℝ}
    (hn : 0 < n) (hcompatible : (n : ℝ) * omega = (ell : ℝ)) (k : ℕ) :
    ((2 * ell : ℕ) : ℝ) * deckAngle n k = 4 * Real.pi * omega * (k : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold deckAngle
  push_cast
  rw [← hcompatible]
  field_simp [hn0]
  ring

/-- The three literal real trigonometric sums, with no coprimality requirement. -/
theorem real_sector_sums {n q : ℕ} (hn : 0 < n) (hq0 : 0 < q) (hqn : q < n) :
    (∑ k ∈ nonIdentity n, (1 - Real.cos ((q : ℝ) * deckAngle n k))) = (n : ℝ) ∧
    (∑ k ∈ nonIdentity n,
      (1 - Real.cos ((q : ℝ) * deckAngle n k)) / Real.sin (deckAngle n k / 2) ^ 2) =
      2 * (q : ℝ) * ((n : ℝ) - (q : ℝ)) ∧
    (∑ k ∈ nonIdentity n,
      Real.sin ((q : ℝ) * deckAngle n k) * Real.cot (deckAngle n k / 2)) =
      (n : ℝ) - 2 * (q : ℝ) := by
  obtain ⟨hfirst, hcsc, hcot⟩ := finite_sector_sums (deckRoot_isPrimitiveRoot hn) hq0 hqn
  simp only [deckRoot_pow_eq_rotation, firstCoefficient_rotation,
    cscCoefficient_rotation, cotCoefficient_rotation] at hfirst hcsc hcot
  constructor
  · exact_mod_cast hfirst
  constructor
  · exact_mod_cast hcsc
  · exact_mod_cast hcot

/-- The original compatible holonomy supplies q=2*ell and the strict character range. -/
theorem actual_source_real_sector_sums {n ell : ℕ} {omega : ℝ}
    (hn : 0 < n) (homega0 : 0 < omega) (homega : omega < 1 / 2)
    (hcompatible : (n : ℝ) * omega = (ell : ℝ)) :
    (∑ k ∈ nonIdentity n, (1 - Real.cos (((2 * ell : ℕ) : ℝ) * deckAngle n k))) =
      (n : ℝ) ∧
    (∑ k ∈ nonIdentity n,
      (1 - Real.cos (((2 * ell : ℕ) : ℝ) * deckAngle n k)) /
        Real.sin (deckAngle n k / 2) ^ 2) =
      2 * ((2 * ell : ℕ) : ℝ) * ((n : ℝ) - ((2 * ell : ℕ) : ℝ)) ∧
    (∑ k ∈ nonIdentity n,
      Real.sin (((2 * ell : ℕ) : ℝ) * deckAngle n k) * Real.cot (deckAngle n k / 2)) =
      (n : ℝ) - 2 * ((2 * ell : ℕ) : ℝ) := by
  obtain ⟨hq0, hqn⟩ := compatible_character_bounds hn homega0 homega hcompatible
  exact real_sector_sums hn hq0 hqn

/-- The displayed scalar component of N4; no heat-operator identification is hidden here. -/
def sectorDensity (q : ℕ) (theta x y c : ℝ) : ℝ :=
  (1 - Real.cos ((q : ℝ) * theta)) * (x + y / Real.sin (theta / 2) ^ 2) -
    4 * Real.sin ((q : ℝ) * theta) * Real.cot (theta / 2) * c

/-- Exact finite summation of the N4 expression for arbitrary real components. -/
theorem sum_sectorDensity {n q : ℕ} (hn : 0 < n) (hq0 : 0 < q) (hqn : q < n)
    (x y c : ℝ) :
    (∑ k ∈ nonIdentity n, sectorDensity q (deckAngle n k) x y c) =
      (n : ℝ) * x + 2 * (q : ℝ) * ((n : ℝ) - (q : ℝ)) * y -
        4 * ((n : ℝ) - 2 * (q : ℝ)) * c := by
  obtain ⟨hfirst, hcsc, hcot⟩ := real_sector_sums hn hq0 hqn
  calc
    _ = (∑ k ∈ nonIdentity n, (1 - Real.cos ((q : ℝ) * deckAngle n k)) * x) +
        (∑ k ∈ nonIdentity n,
          ((1 - Real.cos ((q : ℝ) * deckAngle n k)) /
            Real.sin (deckAngle n k / 2) ^ 2) * y) -
        (∑ k ∈ nonIdentity n,
          (Real.sin ((q : ℝ) * deckAngle n k) * Real.cot (deckAngle n k / 2)) * (4 * c)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold sectorDensity
      ring
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hfirst, hcsc, hcot]
      ring

/-- The finite part of the closed scalar correction after q=2*ell and integral(y)=Q/n.
This is an algebraic identity in the named scalar values, not a proof of those integrals. -/
theorem actual_source_normalized_density_sum {n ell : ℕ} {omega : ℝ}
    (hn : 0 < n) (homega0 : 0 < omega) (homega : omega < 1 / 2)
    (hcompatible : (n : ℝ) * omega = (ell : ℝ)) (chi Q C : ℝ) :
    (∑ k ∈ nonIdentity n,
      sectorDensity (2 * ell) (deckAngle n k) chi (Q / (n : ℝ)) C) / (n : ℝ) =
      chi + 4 * omega * (1 - 2 * omega) * Q + 4 * (4 * omega - 1) * C := by
  obtain ⟨hq0, hqn⟩ := compatible_character_bounds hn homega0 homega hcompatible
  rw [sum_sectorDensity hn hq0 hqn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  push_cast
  rw [← hcompatible]
  field_simp [hn0]
  ring

#print axioms cscCoefficient_rotation
#print axioms cotCoefficient_rotation
#print axioms deckAngle_half_sin_ne_zero
#print axioms compatible_character_angle
#print axioms actual_source_real_sector_sums
#print axioms actual_source_normalized_density_sum

end KnotHolonomy.ContractRevision20261109.SourceHeatFourierBridge

end

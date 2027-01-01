import RotatedSecond

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

open scoped BigOperators

namespace Knot036.Gaussian

local notation "X" => (MvPolynomial.X : Fin 4 → Poly)

private theorem deriv_coord_mul (j k : Fin 4) (p : Poly) :
    MvPolynomial.pderiv j (X k * p) =
      X k * MvPolynomial.pderiv j p + (if j = k then p else 0) := by
  rw [MvPolynomial.pderiv_mul]
  by_cases h : j = k
  · subst k
    simp [add_comm]
  · simp [h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

theorem grad_X_mul (j k : Fin 4) (p : Poly) :
    grad j (X k * p) = X k * grad j p + (if j = k then p else 0) := by
  have h :
      X k * ((1 / 2 : ℝ) • (X j * p)) = (1 / 2 : ℝ) • (X j * (X k * p)) := by
    rw [Algebra.mul_smul_comm, mul_left_comm (X k) (X j)]
  simp only [grad, deriv_coord_mul, mul_sub, h]
  abel

private theorem sum_coordinate_case (k : Fin 4) (p : Poly) :
    (∑ j : Fin 4, if j = k then p else 0) = p := by
  rw [Fintype.sum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

private theorem euler_coord_mul (k : Fin 4) (p : Poly) :
    euler (X k * p) = X k * euler p + X k * p := by
  have hTerm (j : Fin 4) :
      X j * MvPolynomial.pderiv j (X k * p) =
        X k * (X j * MvPolynomial.pderiv j p) + (if j = k then X k * p else 0) := by
    rw [deriv_coord_mul, mul_add, mul_left_comm (X j) (X k)]
    by_cases h : j = k
    · subst j
      simp
    · simp [h]
  simp only [euler, hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_coordinate_case]

private theorem laplace_coord_mul (k : Fin 4) (p : Poly) :
    laplace (X k * p) = X k * laplace p + (2 : ℝ) • MvPolynomial.pderiv k p := by
  have hTerm (j : Fin 4) :
      MvPolynomial.pderiv j (MvPolynomial.pderiv j (X k * p)) =
        X k * MvPolynomial.pderiv j (MvPolynomial.pderiv j p) +
          (if j = k then (2 : ℝ) • MvPolynomial.pderiv k p else 0) := by
    rw [deriv_coord_mul, map_add, deriv_coord_mul]
    by_cases h : j = k
    · subst j
      simp [two_smul, add_assoc]
    · simp [h]
  simp only [laplace, hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_coordinate_case]

theorem transport_one_X (j : Fin 4) : transport 1 (X j) = (2 : ℝ) • X j := by
  have he : euler (X j) = X j := by
    unfold euler
    rw [Fintype.sum_eq_single j]
    · simp
    · intro i hi
      simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hi)]
  have hl : laplace (X j) = 0 := by
    unfold laplace
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : i = j
    · subst i
      simp
    · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hi)]
  simp only [transport, Nat.cast_one, one_smul, he, hl, smul_zero, sub_zero, two_smul]

theorem transport_two_X_mul (j : Fin 4) (p : Poly) :
    transport 2 (X j * p) = X j * transport 1 p - (4 : ℝ) • grad j p := by
  simp only [transport, euler_coord_mul, laplace_coord_mul, grad, Nat.cast_one, Nat.cast_ofNat,
    one_smul, smul_add, smul_sub, smul_smul, mul_add, mul_sub, Algebra.mul_smul_comm]
  norm_num <;> abel

theorem transport_two_XX (j k : Fin 4) :
    transport 2 (X j * X k) = (4 : ℝ) • (X j * X k - (if j = k then 1 else 0)) := by
  have hg : grad j (X k) =
      (if j = k then 1 else 0) - (1 / 2 : ℝ) • (X j * X k) := by
    by_cases h : j = k
    · subst k
      simp [grad]
    · simp [grad, h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
  rw [transport_two_X_mul, transport_one_X, hg]
  simp only [Algebra.mul_smul_comm, smul_sub, smul_smul]
  have hHalf : (4 : ℝ) * (1 / 2 : ℝ) = 2 := by norm_num
  have hFour : (4 : ℝ) • (X j * X k) =
      (2 : ℝ) • (X j * X k) + (2 : ℝ) • (X j * X k) := by
    rw [← add_smul] <;> norm_num
  rw [hHalf, hFour]
  abel

def geoOp (D : Fin 4 → Fin 4 → Poly) (b : Fin 4 → ℝ) (p : Poly) : Poly :=
  (-(2 : ℝ)) • (∑ j, ∑ k, D j k * grad j (grad k p)) +
    (2 : ℝ) • (∑ j, MvPolynomial.C (b j) * grad j p)

private theorem gradient_additive (j : Fin 4) (p q : Poly) :
    grad j (p + q) = grad j p + grad j q := by
  simp only [grad, map_add, mul_add, smul_add, add_sub_add_comm]

private theorem gradient_homogeneous (j : Fin 4) (r : ℝ) (p : Poly) :
    grad j (r • p) = r • grad j p := by
  simp only [grad, Derivation.map_smul, Algebra.mul_smul_comm, smul_sub]
  rw [smul_comm (1 / 2 : ℝ) r (X j * p)]

def geoOp_linear (D : Fin 4 → Fin 4 → Poly) (b : Fin 4 → ℝ) : Poly →ₗ[ℝ] Poly where
  toFun := geoOp D b
  map_add' p q := by
    simp only [geoOp, gradient_additive, mul_add, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' r p := by
    simp only [geoOp, RingHom.id_apply, gradient_homogeneous, Algebra.mul_smul_comm,
      ← Finset.smul_sum, smul_add, smul_comm (-(2 : ℝ)) r, smul_comm (2 : ℝ) r]

theorem geoOp_linear_apply (D : Fin 4 → Fin 4 → Poly) (b : Fin 4 → ℝ) (p : Poly) :
    geoOp_linear D b p = geoOp D b p := rfl

theorem geoOp_X (D : Fin 4 → Fin 4 → Poly) (b : Fin 4 → ℝ) (p : Poly)
    (h : ∀ j l, D j l = D l j) (k : Fin 4) :
    geoOp D b (X k * p) = X k * geoOp D b p -
      (4 : ℝ) • (∑ j, D j k * grad j p) + (2 : ℝ) • (MvPolynomial.C (b k) * p) := by
  let S : Poly := ∑ j, D j k * grad j p
  have hGrad (j l : Fin 4) :
      grad j (grad l (X k * p)) = X k * grad j (grad l p) +
        (if j = k then grad l p else 0) + (if l = k then grad j p else 0) := by
    rw [grad_X_mul l k, gradient_additive, grad_X_mul j k]
    by_cases hl : l = k
    · simp [hl]
    · simp [hl, grad]
  have hLeft : (∑ j, ∑ l, D j l * (if j = k then grad l p else 0)) = S := by
    rw [Fintype.sum_eq_single k]
    · simp only [if_pos rfl, S]
      exact Finset.sum_congr rfl (fun l _ => congrArg (fun a : Poly => a * grad l p) (h k l))
    · intro j hj
      simp [hj]
  have hRight : (∑ j, ∑ l, D j l * (if l = k then grad j p else 0)) = S := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_eq_single k]
    · simp
    · intro l hl
      simp [hl]
  have hPrincipalBase :
      (∑ j, ∑ l, D j l * (X k * grad j (grad l p))) =
        X k * (∑ j, ∑ l, D j l * grad j (grad l p)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl
      (fun l _ => mul_left_comm (D j l) (X k) _))
  have hPrincipal :
      (∑ j, ∑ l, D j l * grad j (grad l (X k * p))) =
        X k * (∑ j, ∑ l, D j l * grad j (grad l p)) + S + S := by
    simp only [hGrad, mul_add, Finset.sum_add_distrib, hPrincipalBase, hLeft, hRight]
  have hDriftSingle : (∑ j, MvPolynomial.C (b j) * (if j = k then p else 0)) =
      MvPolynomial.C (b k) * p := by
    rw [Fintype.sum_eq_single k]
    · simp
    · intro j hj
      simp [hj]
  have hDriftBase : (∑ j, MvPolynomial.C (b j) * (X k * grad j p)) =
      X k * (∑ j, MvPolynomial.C (b j) * grad j p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_left_comm (MvPolynomial.C (b j)) (X k) _)
  have hDrift : (∑ j, MvPolynomial.C (b j) * grad j (X k * p)) =
      X k * (∑ j, MvPolynomial.C (b j) * grad j p) + MvPolynomial.C (b k) * p := by
    simp only [grad_X_mul, mul_add, Finset.sum_add_distrib, hDriftBase, hDriftSingle]
  have hJoin : (-(2 : ℝ)) • S + (-(2 : ℝ)) • S = -((4 : ℝ) • S) := by
    rw [← add_smul, ← neg_smul] <;> norm_num
  change geoOp D b (X k * p) = X k * geoOp D b p -
    (4 : ℝ) • S + (2 : ℝ) • (MvPolynomial.C (b k) * p)
  rw [geoOp, geoOp, hPrincipal, hDrift]
  simp only [smul_add, mul_add, Algebra.mul_smul_comm]
  rw [sub_eq_add_neg, ← hJoin]
  abel

#print axioms grad_X_mul
#print axioms transport_one_X
#print axioms transport_two_X_mul
#print axioms transport_two_XX
#print axioms geoOp
#print axioms geoOp_linear
#print axioms geoOp_linear_apply
#print axioms geoOp_X

end Knot036.Gaussian

end

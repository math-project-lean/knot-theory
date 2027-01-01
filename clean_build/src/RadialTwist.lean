import TwistTrace

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {I : Type*}

private theorem radial_grad_add (k : Fin 4) (p q : Poly) :
    grad k (p + q) = grad k p + grad k q := by
  simp only [grad, map_add, mul_add, smul_add, add_sub_add_comm]

private theorem radial_grad_smul (k : Fin 4) (r : ℝ) (p : Poly) :
    grad k (r • p) = r • grad k p := by
  simp only [grad, Derivation.map_smul, Algebra.mul_smul_comm, smul_sub]
  rw [smul_comm (1 / 2 : ℝ) r (MvPolynomial.X k * p)]

def radialAct (A : Fin 4 → I → I → Poly) (i j : I) : Poly →ₗ[ℝ] Poly where
  toFun := fun p => (2 : ℝ) • (∑ k, A k i j * grad k p)
  map_add' p q := by
    simp only [radial_grad_add, mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' r p := by
    change (2 : ℝ) • (∑ k, A k i j * grad k (r • p)) =
      r • ((2 : ℝ) • (∑ k, A k i j * grad k p))
    simp only [radial_grad_smul, Algebra.mul_smul_comm, ← Finset.smul_sum]
    exact smul_comm (2 : ℝ) r (∑ k, A k i j * grad k p)

theorem radialAct_apply (A : Fin 4 → I → I → Poly) (i j : I) (p : Poly) :
    radialAct A i j p = (2 : ℝ) • (∑ k, A k i j * grad k p) := rfl

theorem radialAct_const (A : Fin 4 → I → I → Poly)
    (h : ∀ i j, ∑ k, A k i j * MvPolynomial.X k = 0) (i j : I) (r : ℝ) :
    radialAct A i j (MvPolynomial.C r) = 0 := by
  have hTerm (k : Fin 4) :
      A k i j * grad k (MvPolynomial.C r) =
        (-(1 / 2 : ℝ)) • ((A k i j * MvPolynomial.X k) * MvPolynomial.C r) := by
    simp only [grad, MvPolynomial.pderiv_C, zero_sub, neg_smul, mul_neg,
      Algebra.mul_smul_comm, mul_assoc]
  simp only [radialAct_apply, hTerm, ← Finset.smul_sum, ← Finset.sum_mul,
    h i j, zero_mul, smul_zero]

theorem radialAct_trace [Fintype I] (A : Fin 4 → I → I → Poly)
    (h : ∀ k, ∑ i, A k i i = 0) (p : Poly) :
    ∑ i, radialAct A i i p = 0 := by
  simp only [radialAct_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hTerm (k : Fin 4) : (∑ i, A k i i * grad k p) = 0 := by
    rw [← Finset.sum_mul, h k, zero_mul]
  simp only [hTerm, Finset.sum_const_zero, smul_zero]

def radialField (F : Fin 4 → Fin 4 → I → I → ℝ) (k : Fin 4) (i j : I) : Poly :=
  ∑ l, MvPolynomial.C (F k l i j) * MvPolynomial.X l

theorem radialField_radial (F : Fin 4 → Fin 4 → I → I → ℝ)
    (hF : ∀ k l i j, F k l i j = -F l k i j) (i j : I) :
    ∑ k, radialField F k i j * MvPolynomial.X k = 0 := by
  simp only [radialField, Finset.sum_mul]
  let term (k l : Fin 4) : Poly :=
    (MvPolynomial.C (F k l i j) * MvPolynomial.X l) * MvPolynomial.X k
  change (∑ k, ∑ l, term k l) = 0
  have hTerm (k l : Fin 4) : term l k = -term k l := by
    dsimp [term]
    rw [hF l k i j, map_neg, neg_mul, neg_mul]
    exact congrArg (fun t : Poly => -t) (mul_right_comm _ _ _)
  let total : Poly := ∑ k, ∑ l, term k l
  change total = 0
  have hTotal : total = -total := calc
    total = ∑ k, ∑ l, term l k := Finset.sum_comm
    _ = -total := by
      change (∑ k, ∑ l, term l k) = -(∑ k, ∑ l, term k l)
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun l _ => hTerm k l)
  have hDouble : (2 : ℝ) • total = 0 := calc
    (2 : ℝ) • total = total + total := two_smul ℝ total
    _ = total + -total := congrArg (fun t => total + t) hTotal
    _ = 0 := add_neg_cancel total
  exact (smul_eq_zero_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)).mp hDouble

theorem radialField_trace [Fintype I] (F : Fin 4 → Fin 4 → I → I → ℝ)
    (hTrace : ∀ k l, ∑ i, F k l i i = 0) (k : Fin 4) :
    ∑ i, radialField F k i i = 0 := by
  simp only [radialField]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  rw [← Finset.sum_mul, ← map_sum (MvPolynomial.C : ℝ →+* Poly), hTrace k l, map_zero,
    zero_mul]

theorem radialField_divergence (F : Fin 4 → Fin 4 → I → I → ℝ)
    (hF : ∀ k l i j, F k l i j = -F l k i j) (i j : I) :
    ∑ k, MvPolynomial.pderiv k (radialField F k i j) = 0 := by
  have hDiag (k : Fin 4) : F k k i j = 0 := by
    linarith only [hF k k i j]
  have hDerivative (k : Fin 4) :
      MvPolynomial.pderiv k (radialField F k i j) = MvPolynomial.C (F k k i j) := by
    simp only [radialField, map_sum, MvPolynomial.pderiv_C_mul]
    refine (Fintype.sum_eq_single k ?_).trans ?_
    · intro l hl
      rw [MvPolynomial.pderiv_X_of_ne hl, mul_zero]
    · rw [MvPolynomial.pderiv_X_self, mul_one]
  simp only [hDerivative, hDiag, map_zero, Finset.sum_const_zero]

#print axioms radialAct
#print axioms radialAct_apply
#print axioms radialAct_const
#print axioms radialAct_trace
#print axioms radialField
#print axioms radialField_radial
#print axioms radialField_trace
#print axioms radialField_divergence

end Knot036.Gaussian

end

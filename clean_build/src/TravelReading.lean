import LaplaceData036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1650000

open scoped BigOperators Matrix

namespace Knot036.Chart

open Gaussian
open MvPolynomial

def evalRows (P : ℕ → KernelMatrix Row) (m : ℕ) (z : Rect) : Band :=
  Matrix.of fun i j => MvPolynomial.eval z (P m i j)

private theorem eval_diag (p : Poly) (z : Rect) (i j : Row) :
    eval z (diagP p i j) = ((eval z p) • (1 : Band)) i j := by
  by_cases h : i = j
  · subst j
    simp [diagP, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  · simp [diagP, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, h, Ne.symm h]

private theorem eval_linear (W : M4 Row) (z : Rect) (i j : Row) :
    eval z (linearP W i j) = (∑ k, z k • W k) i j := by
  simp only [linearP, map_sum, map_mul, eval_C, eval_X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem eval_quadratic (U : M44 Row) (z : Rect) (i j : Row) :
    eval z (quadraticP U i j) = (∑ k, ∑ l, (z k * z l) • U k l) i j := by
  simp only [quadraticP, map_sum, map_mul, eval_C, eval_X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => mul_comm _ _))

private theorem wprod_direction (W : M4 Row) (z : Rect) :
    (∑ k, ∑ l, (z k * z l) • wprod W k l) =
      (∑ k, z k • W k) * (∑ k, z k • W k) := by
  simp only [Finset.sum_mul, Finset.mul_sum, wprod, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (z j) (z i)]

variable {α : ℝ} {W : M4 Row} {U : M44 Row} {V : Band} {p q : Poly}
  {P : ℕ → KernelMatrix Row}

theorem evalRows_zero (ht : travelSolved α W U V p q P) (z : Rect) :
    evalRows P 0 z = α • (1 : Band) := by
  apply Matrix.ext
  intro i j
  change eval z (P 0 i j) = _
  rw [ht.1, scalarId_entry, eval_diag, eval_C]

theorem evalRows_one (ht : travelSolved α W U V p q P) (z : Rect) :
    evalRows P 1 z = (eval z p) • (1 : Band) - α • (∑ k, z k • W k) := by
  apply Matrix.ext
  intro i j
  change eval z (P 1 i j) = _
  rw [ht.2.1]
  simp only [parallelOne, map_sub, map_mul, eval_C, eval_diag, eval_linear,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

theorem evalRows_two (ht : travelSolved α W U V p q P) (z : Rect) :
    evalRows P 2 z = (eval z q) • (1 : Band) - (eval z p) • (∑ k, z k • W k) +
      α • ((1 / 2 : ℝ) • ((∑ k, z k • W k) * (∑ k, z k • W k) -
        ∑ j, ∑ k, (z j * z k) • U j k) - V) := by
  apply Matrix.ext
  intro i j
  change eval z (P 2 i j) = _
  rw [ht.2.2 i j]
  simp only [parallelTwo, map_add, map_sub, map_neg, map_mul, eval_C, eval_diag,
    eval_linear, eval_quadratic, wprod_direction, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul] <;> ring

private theorem rect_direction (z : Rect) : (∑ k : Fin 4, z k • unit k) = rectPlane z := by
  change (∑ k : Fin 4, (rectPlane z) k • unit k) = rectPlane z
  simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (rectPlane z)

theorem connMatrix_direction (C : FibreConn) (z : Rect) :
    (∑ k, z k • connMatrix C k) = fibreMatrix (C 0 (rectPlane z)) := by
  have h : C 0 (rectPlane z) = ∑ k, z k • C 0 (unit k) := by
    rw [← rect_direction z]
    simp only [map_sum, map_smul]
  simp only [h, connMatrix, fibreMatrix_sum, fibreMatrix_smul]

theorem connDerivative_direction (C : FibreConn) (z : Rect) :
    (∑ j, ∑ k, (z j * z k) • connDerivative C j k) =
      fibreMatrix (fderiv ℝ C 0 (rectPlane z) (rectPlane z)) := by
  let D := fderiv ℝ C 0
  have h : D (rectPlane z) (rectPlane z) =
      ∑ j, ∑ k, (z j * z k) • D (unit j) (unit k) := by
    rw [← rect_direction z]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (z j) (z i)]
  change (∑ j, ∑ k, (z j * z k) • fibreMatrix (D (unit j) (unit k))) =
    fibreMatrix (D (rectPlane z) (rectPlane z))
  simp only [h, fibreMatrix_sum, fibreMatrix_smul]

#print axioms evalRows
#print axioms evalRows_zero
#print axioms evalRows_one
#print axioms evalRows_two
#print axioms connMatrix_direction
#print axioms connDerivative_direction

end Knot036.Chart

end

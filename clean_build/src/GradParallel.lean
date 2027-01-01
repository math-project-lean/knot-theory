import TransportLine
import CommonRow036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2450000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped BigOperators Matrix
namespace Knot036.Gaussian


open MvPolynomial
variable {I : Type*} [Fintype I] [DecidableEq I]
  {J : Jet I} {D D' : Geo} {b : Drift} {b' : Fin 4 → Poly} {W : M4 I} {U : M44 I} {V : Matrix I I ℝ}

theorem grad_sum036 {κ : Type*} [Fintype κ] (j : Fin 4) (f : κ → Poly) :
    grad j (∑ k, f k) = ∑ k, grad j (f k) := by
  simp only [grad,map_sum,Finset.mul_sum,Finset.smul_sum, Finset.sum_sub_distrib]

theorem grad_const036 (k : Fin 4) (a : ℝ) (p : Poly) :
    grad k (C a * p) = C a * grad k p := by
  simp [grad,Derivation.leibniz,MvPolynomial.smul_eq_C_mul]
  ring

theorem grad_linearP (k : Fin 4) (W : M4 I) (u j : I) :
    grad k (linearP W u j) =
      C (W k u j) - C (1/2:ℝ) * (X k * linearP W u j) := by
  have he : pderiv k (linearP W u j) = C (W k u j) := by
    simp [linearP,Derivation.leibniz,pderiv_X,Pi.single_apply,mul_ite]
  rw [grad,he,MvPolynomial.smul_eq_C_mul]

theorem quad_product (W : M4 I) (i j : I) :
    (∑ u, ∑ k, C (W k i u) * (X k * linearP W u j)) =
      quadraticP (wprod W) i j := by
  simp only [linearP,quadraticP,wprod,Matrix.mul_apply,map_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul]
  ring

theorem diag_product (W : M4 I) (i j : I) :
    (∑ u, ∑ k, C (W k i u) * C (W k u j)) =
      (C (wdiag (wprod W) i j) : Poly) := by
  simp only [wdiag,wprod,Matrix.sum_apply,Matrix.mul_apply,map_sum,map_mul]
  exact Finset.sum_comm

theorem gradParallel (a : ℝ) (p : Poly) (W : M4 I) (i j : I) :
    matrixGrad (ccMatrix W) (parallelOne a p W) i j =
      (∑ k, C (W k i j) * grad k p) -
      C a * (C (wdiag (wprod W) i j) - C (1/2:ℝ) * quadraticP (wprod W) i j) := by
  have hd : (∑ u, ∑ k, C (W k i u) * grad k (diagP p u j)) =
      ∑ k, C (W k i j) * grad k p := by
    rw [Fintype.sum_eq_single j]
    · simp only [diagP, ite_true]
    · intro u hu
      simp [diagP, hu, grad]
  have e (k : Fin 4) (f g : Poly) : grad k (f - g) = grad k f - grad k g := by
    simp only [grad,map_sub,mul_sub,smul_sub]
    abel
  unfold matrixGrad
  simp only [ccMatrix,parallelOne,e,grad_const036,grad_linearP,mul_sub,Finset.sum_sub_distrib,hd]
  rw [← quad_product, ← diag_product]
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ u, ∑ k, (C (W k i u) : Poly) * (C a * C (W k u j))) =
      ∑ u, ∑ k, C a * (C (W k i u) * C (W k u j)) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  have h2 : (∑ u, ∑ k, C (W k i u) * (C a * (C (1/2:ℝ) * (X k * linearP W u j)))) =
      ∑ u, ∑ k, C a * (C (1/2:ℝ) * (C (W k i u) * (X k * linearP W u j))) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1,h2]

theorem drift_radial (D : Geo) (W : M4 I) (U : M44 I) (i j : I) :
    (∑ k, connDrift D W U i j k * X k) =
      (∑ k, wmixed D W i j k * X k) + quadraticP U i j := by
  simp only [connDrift,quadraticP,add_mul,Finset.sum_add_distrib,Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun k l => C (U l k i j) * (X l * X k))]
#print axioms grad_sum036
#print axioms grad_const036
#print axioms grad_linearP
#print axioms quad_product
#print axioms diag_product
#print axioms gradParallel
#print axioms drift_radial
end Knot036.Gaussian
end

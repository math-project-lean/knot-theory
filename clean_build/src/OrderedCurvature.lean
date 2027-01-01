import DiracData036
import SkewSum

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1650000

open Set
open Topology
open scoped BigOperators

namespace Knot036.Chart

open Gaussian

private theorem sum_ordered_pairs {E : Type*} [AddCommMonoid E] (m : Fin 4 → Fin 4 → E) :
    (∑ i, ∑ j, m i j) =
      (∑ i, m i i) + ∑ p, (m (diracPairFirst p) (diracPairSecond p) +
        m (diracPairSecond p) (diracPairFirst p)) := by
  norm_num [Fin.sum_univ_succ, diracPairFirst, diracPairSecond] <;> abel

theorem ordered_curvature {A a : FirstMatrix} {G : MetricArray} {W : Set Plane}
    (h : scalarSecond A a G W) (h0 : (0 : Plane) ∈ W) (hg : standardMetric G)
    (P : Fin 4 → Fin 4 → FlatOp) :
    (∑ i, ∑ j, A i 0 * a j 0 * P i j) =
      -(∑ i, P i i) + ∑ p, A (diracPairFirst p) 0 * a (diracPairSecond p) 0 *
        (P (diracPairFirst p) (diracPairSecond p) - P (diracPairSecond p) (diracPairFirst p)) := by
  let m (i j : Fin 4) : FlatOp := A i 0 * a j 0 * P i j
  have hDiag (i : Fin 4) : A i 0 * a i 0 = -(1 : FlatOp) := by
    have hi := h 0 h0 i i
    rw [hg i i, if_pos rfl, mul_one] at hi
    have hTwice : (2 : ℝ) • (A i 0 * a i 0) = (-(2 : ℝ)) • (1 : FlatOp) :=
      (two_smul ℝ _).trans hi
    have hp : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    have hn : (1 / 2 : ℝ) * (-(2 : ℝ)) = -1 := by norm_num
    apply fibreMatrix_injective
    apply Matrix.ext
    intro u v
    have e := congrArg (fun L : FlatOp => fibreMatrix L u v) hi
    simp only [fibreMatrix_add,Matrix.add_apply,fibreMatrix_smul,Matrix.smul_apply,
      smul_eq_mul,fibreMatrix_one,fibreMatrix_neg,Matrix.neg_apply] at e ⊢
    linarith
  have hOff (i j : Fin 4) (hij : i ≠ j) : A i 0 * a j 0 = -(A j 0 * a i 0) := by
    apply eq_neg_of_add_eq_zero_left
    have e := h 0 h0 i j
    rw [hg i j, if_neg hij, mul_zero] at e
    exact e.trans (zero_smul ℝ (1:FlatOp))
  have hDiagSum : (∑ i, m i i) = -(∑ i, P i i) := by
    apply fibreMatrix_injective
    simp only [m,hDiag,fibreMatrix_sum,fibreMatrix_mul,fibreMatrix_neg,fibreMatrix_one,
      neg_mul,one_mul,Finset.sum_neg_distrib]
  have hPair (p : Fin 6) : m (diracPairFirst p) (diracPairSecond p) +
      m (diracPairSecond p) (diracPairFirst p) =
        A (diracPairFirst p) 0 * a (diracPairSecond p) 0 *
          (P (diracPairFirst p) (diracPairSecond p) - P (diracPairSecond p) (diracPairFirst p)) := by
    have hNe : diracPairSecond p ≠ diracPairFirst p := by
      fin_cases p <;> decide
    apply fibreMatrix_injective
    simp only [m,hOff _ _ hNe,fibreMatrix_add,fibreMatrix_mul,fibreMatrix_sub,fibreMatrix_neg,
      neg_mul,sub_eq_add_neg,mul_add,mul_neg]
  change (∑ i, ∑ j, m i j) = _
  rw [sum_ordered_pairs, hDiagSum]
  exact congrArg (fun T : FlatOp => -(∑ i, P i i) + T)
    (Finset.sum_congr rfl (fun p _ => hPair p))

theorem curvature_contraction {A a : FirstMatrix} {G : MetricArray} {W : Set Plane}
    (h : scalarSecond A a G W) (h0 : (0 : Plane) ∈ W) (hg : standardMetric G) (C : FibreConn) :
    (∑ i, ∑ j, A i 0 * a j 0 *
      (fderiv ℝ C 0 (unit i) (unit j) + C 0 (unit i) * C 0 (unit j))) =
        -(∑ i, (fderiv ℝ C 0 (unit i) (unit i) + C 0 (unit i) * C 0 (unit i))) +
          symbolPotential A a C := by
  let P (i j : Fin 4) : FlatOp :=
    fderiv ℝ C 0 (unit i) (unit j) + C 0 (unit i) * C 0 (unit j)
  have hRead (i j : Fin 4) :
      P i j - P j i = connectionField C 0 (unit i) (unit j) := by
    simp only [P, connectionField, add_sub_add_comm]
  change (∑ i, ∑ j, A i 0 * a j 0 * P i j) = -(∑ i, P i i) + symbolPotential A a C
  rw [ordered_curvature h h0 hg P]
  simp only [hRead, symbolPotential]

#print axioms ordered_curvature
#print axioms curvature_contraction

end Knot036.Chart

end

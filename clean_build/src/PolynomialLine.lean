import Mathlib.Analysis.Calculus.Deriv.Add
import HSPair
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Chain rule for evaluation of a multivariate polynomial on a differentiable curve. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped BigOperators

namespace Knot036.Gaussian

theorem polynomial_chain (p : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ → ℝ)
    (v : Fin 4 → ℝ) (s : ℝ) (h : ∀ i, HasDerivAt (x i) (v i) s) :
    HasDerivAt (fun t => MvPolynomial.eval (fun i => x i t) p)
      (∑ i, v i * MvPolynomial.eval (fun j => x j s) (MvPolynomial.pderiv i p)) s := by
  refine MvPolynomial.induction_on (motive := fun q : MvPolynomial (Fin 4) ℝ =>
    HasDerivAt (fun t => MvPolynomial.eval (fun i => x i t) q)
      (∑ i, v i * MvPolynomial.eval (fun j => x j s) (MvPolynomial.pderiv i q)) s) p ?_ ?_ ?_
  · intro a
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, mul_zero,
      Finset.sum_const_zero] using (hasDerivAt_const s a)
  · intro a b ha hb
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact HasDerivAt.add ha hb
  · intro a i ha
    have hX : (∑ j, v j * MvPolynomial.eval (fun k => x k s)
        (MvPolynomial.pderiv j (MvPolynomial.X i))) = v i := by
      calc
        _ = v i * MvPolynomial.eval (fun k => x k s)
            (MvPolynomial.pderiv i (MvPolynomial.X i)) :=
          Finset.sum_eq_single i
            (fun j _ hji => by
              rw [MvPolynomial.pderiv_X_of_ne hji.symm, map_zero, mul_zero])
            (by simp)
        _ = _ := by rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
    have hProduct : (∑ j, v j * MvPolynomial.eval (fun k => x k s)
        (MvPolynomial.pderiv j (a * MvPolynomial.X i))) =
        (∑ j, v j * MvPolynomial.eval (fun k => x k s) (MvPolynomial.pderiv j a)) *
          x i s + MvPolynomial.eval (fun k => x k s) a * v i := by
      calc
        _ = ∑ j, ((v j * MvPolynomial.eval (fun k => x k s) (MvPolynomial.pderiv j a)) *
            x i s + MvPolynomial.eval (fun k => x k s) a *
              (v j * MvPolynomial.eval (fun k => x k s)
                (MvPolynomial.pderiv j (MvPolynomial.X i)))) := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X]
          ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hX]
    rw [hProduct]
    simp only [map_mul, MvPolynomial.eval_X]
    exact ha.mul (h i)

theorem polynomial_deriv (p : MvPolynomial (Fin 4) ℝ) (x v : Fin 4 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (fun i => x i + t * v i) p)
      (∑ i, v i * MvPolynomial.eval (fun j => x j + s * v j) (MvPolynomial.pderiv i p)) s := by
  apply polynomial_chain p (fun i t => x i + t * v i) v s
  intro i
  simpa only [id_eq,one_mul] using ((hasDerivAt_id' s).mul_const (v i)).const_add (x i)

#print axioms polynomial_chain
#print axioms polynomial_deriv

end Knot036.Gaussian
end

import PolynomialLine
import GaussianJet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Gaussian

def bell (x : Fin 4 → ℝ) : ℝ :=
  Real.exp (-(∑ i, x i ^ 2) / 4)

def grad (i : Fin 4) (p : Poly) : Poly :=
  MvPolynomial.pderiv i p - (1 / 2 : ℝ) • (MvPolynomial.X i * p)

def packet (p : Poly) (x : Fin 4 → ℝ) : ℝ :=
  bell x * MvPolynomial.eval x p

private theorem bell_chain (x : Fin 4 → ℝ → ℝ) (v : Fin 4 → ℝ) (s : ℝ)
    (h : ∀ i, HasDerivAt (x i) (v i) s) :
    HasDerivAt (fun t => bell (fun i => x i t))
      (bell (fun i => x i s) * (-(1 / 2 : ℝ) * ∑ i, v i * x i s)) s := by
  have hsquares : HasDerivAt (fun t => ∑ i, x i t ^ 2)
      (∑ i, (v i * x i s + x i s * v i)) s := by
    exact HasDerivAt.fun_sum (fun i _ => by simp only [pow_two]; exact (h i).mul (h i))
  have hcoeff : -(∑ i, (v i * x i s + x i s * v i)) / 4 =
      -(1 / 2 : ℝ) * ∑ i, v i * x i s := by
    have hsymm : (∑ i, x i s * v i) = ∑ i, v i * x i s := by
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    rw [Finset.sum_add_distrib, hsymm]
    ring
  have hexponent : HasDerivAt (fun t => -(∑ i, x i t ^ 2) / 4)
      (-(1 / 2 : ℝ) * ∑ i, v i * x i s) s := by
    rw [← hcoeff]
    exact hsquares.neg.div_const 4
  exact hexponent.exp

theorem packet_chain (p : Poly) (x : Fin 4 → ℝ → ℝ) (v : Fin 4 → ℝ) (s : ℝ)
    (h : ∀ i, HasDerivAt (x i) (v i) s) :
    HasDerivAt (fun t => packet p (fun i => x i t))
      (∑ i, v i * packet (grad i p) (fun j => x j s)) s := by
  let y : Fin 4 → ℝ := fun i => x i s
  have hcoeff : (∑ i, v i * packet (grad i p) y) =
      (bell y * (-(1 / 2 : ℝ) * ∑ i, v i * y i)) * MvPolynomial.eval y p +
        bell y * (∑ i, v i * MvPolynomial.eval y (MvPolynomial.pderiv i p)) := by
    calc
      _ = ∑ i, (((bell y * (-(1 / 2 : ℝ))) * MvPolynomial.eval y p) * (v i * y i) +
          bell y * (v i * MvPolynomial.eval y (MvPolynomial.pderiv i p))) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [packet, grad, MvPolynomial.smul_eq_C_mul, map_sub, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
  change HasDerivAt (fun t => packet p (fun i => x i t)) (∑ i, v i * packet (grad i p) y) s
  rw [hcoeff]
  exact (bell_chain x v s h).mul (polynomial_chain p x v s h)

theorem packet_partial (p : Poly) (x : Fin 4 → ℝ) (i : Fin 4) (s : ℝ) :
    HasDerivAt (fun t => packet p (fun j => x j + if j = i then t else 0))
      (packet (grad i p) (fun j => x j + if j = i then s else 0)) s := by
  let curve : Fin 4 → ℝ → ℝ := fun j t => x j + if j = i then t else 0
  let slope : Fin 4 → ℝ := fun j => if j = i then 1 else 0
  have hcurve : ∀ j, HasDerivAt (curve j) (slope j) s := by
    intro j
    by_cases hj : j = i
    · simpa only [curve, slope, ite_eq_left hj] using (hasDerivAt_id' s).const_add (x j)
    · simpa only [curve, slope, ite_eq_right hj] using (hasDerivAt_const s (x j + 0))
  have hsum : (∑ j, slope j * packet (grad j p) (fun k => curve k s)) =
      packet (grad i p) (fun k => curve k s) := by
    calc
      _ = slope i * packet (grad i p) (fun k => curve k s) :=
        Finset.sum_eq_single i (fun j _ hj => by simp [slope, hj]) (by simp)
      _ = _ := by simp [slope]
  change HasDerivAt (fun t => packet p (fun j => curve j t))
    (packet (grad i p) (fun j => curve j s)) s
  rw [← hsum]
  exact packet_chain p curve slope s hcurve

#print axioms bell
#print axioms grad
#print axioms packet
#print axioms packet_chain
#print axioms packet_partial

end Knot036.Gaussian
end

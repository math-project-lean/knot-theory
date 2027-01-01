import JetColumn
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000

variable {I : Type*} [Fintype I]

def Jet.correctionOp (J : Jet I) (r : ℕ) (F : I → (Fin 4 → ℝ) → ℝ) (h : ℝ)
    (x : Fin 4 → ℝ) (i : I) : ℝ :=
  ∑ b, (-(h ^ (r + 1)) * (∑ j, ∑ k,
      MvPolynomial.eval (fun l => x l / h) (J.second r i b j k) *
        «partial» j («partial» k (F b)) x) +
    h ^ r * (∑ j, MvPolynomial.eval (fun l => x l / h) (J.first r i b j) *
      «partial» j (F b) x) +
    (if r = 0 then 0 else h ^ (r - 1) *
      MvPolynomial.eval (fun l => x l / h) (J.potential (r - 1) i b) * F b x))

theorem Jet.correctionOp_bundle (J : Jet I) (N r : ℕ) (p : ℕ → I → Poly) (h : ℝ)
    (x : Fin 4 → ℝ) (i : I) :
    J.correctionOp r (fun b => bundle N (fun m => p m b) h) h x i =
      ∑ m ∈ Finset.range (N + 1), J.term r (p m) m h x i := by
  simp only [Jet.correctionOp, Jet.term, bundle_second, bundle_partial]
  unfold bundle
  rw [Finset.sum_comm (s := Finset.range (N + 1)) (t := (Finset.univ : Finset I))]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · simp only [Finset.mul_sum]
      exact Finset.sum_comm_cycle
    · simp only [Finset.mul_sum]
      exact Finset.sum_comm
  · by_cases hr : r = 0
    · simp only [if_pos hr, Finset.sum_const_zero]
    · simp only [if_neg hr, Finset.mul_sum]

def Jet.heat (J : Jet I) (N : ℕ) (p : ℕ → I → Poly) (h : ℝ) (x : Fin 4 → ℝ) (i : I) : ℝ :=
  deriv (fun t => bundle N (fun m => p m i) (Real.sqrt t) x) (h ^ 2) -
    (∑ j, «partial» j («partial» j (bundle N (fun m => p m i) h)) x) +
    (∑ r ∈ Finset.range N, J.correctionOp r (fun b => bundle N (fun m => p m b) h) h x i)

theorem Jet.heat_read (J : Jet I) (N : ℕ) (p : ℕ → I → Poly) (h : ℝ) (x : Fin 4 → ℝ)
    (i : I) (hh : 0 < h) :
    J.heat N p h x i = packet (error N J.correct p h i) (fun j => x j / h) / (2 * h ^ 6) := by
  let F : ℝ → ℝ := fun s => bundle N (fun m => p m i) s x
  have hbundle : HasDerivAt F
      (∑ m ∈ Finset.range (N + 1), deriv (fun s => scaled m (p m i) s x) h) h := by
    unfold F bundle
    exact HasDerivAt.fun_sum (fun m _ =>
      (scaled_hasDerivAt m (p m i) h x hh).differentiableAt.hasDerivAt)
  have hpoint : Real.sqrt (h ^ 2) = h := Real.sqrt_sq hh.le
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * h)) (h ^ 2) := by
    simpa only [hpoint] using Real.hasDerivAt_sqrt (pow_ne_zero 2 (ne_of_gt hh))
  have hF : HasDerivAt F (deriv F h) (Real.sqrt (h ^ 2)) := by
    rw [hpoint]
    exact hbundle.differentiableAt.hasDerivAt
  have htime : deriv (fun t => bundle N (fun m => p m i) (Real.sqrt t) x) (h ^ 2) =
      (1 / (2 * h)) * deriv (fun s => bundle N (fun m => p m i) s x) h := by
    calc
      _ = deriv F h * (1 / (2 * h)) := (hF.comp (h ^ 2) hsqrt).deriv
      _ = _ := mul_comm _ _
  have hterms :
      (∑ r ∈ Finset.range N, J.correctionOp r (fun b => bundle N (fun m => p m b) h) h x i) =
        ∑ m ∈ Finset.range (N + 1), ∑ r ∈ Finset.range N, J.term r (p m) m h x i := by
    simp only [Jet.correctionOp_bundle]
    exact Finset.sum_comm
  unfold Jet.heat
  rw [htime, hterms]
  exact J.expansion N p h x i hh

#print axioms Jet.correctionOp
#print axioms Jet.correctionOp_bundle
#print axioms Jet.heat
#print axioms Jet.heat_read

end Knot036.Gaussian
end

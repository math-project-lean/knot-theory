import Mathlib.Analysis.InnerProductSpace.PiL2


/-! Finite-dimensional positivity and scaling of the literal value/first-
derivative quadratic energy. The original Fourier-energy readback stays
in P053FirstJetCoercivity, which imports these unchanged algebraic facts. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function
open scoped Topology BigOperators
namespace P053.FirstJetCoercivity
variable (d r : ℕ)
def energy (w : ((EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin r))))) : ℝ := ‖w.1‖^2 + ∑ j : Fin d, ‖w.2 ((EuclideanSpace.basisFun (Fin d) ℝ) j)‖^2
theorem energy_nonneg (w : ((EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin r))))) : 0 ≤ energy d r w :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
theorem energy_eq_zero (w : ((EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin r))))) (hw : energy d r w = 0) : w = 0 := by
  have hn : ‖w.1‖^2 ≤ energy d r w :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h0 : w.1 = 0 := norm_eq_zero.mp (by
    rw [hw] at hn
    exact sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
  have hj (j : Fin d) : w.2 ((EuclideanSpace.basisFun (Fin d) ℝ) j) = 0 := by
    have hj : ‖w.2 ((EuclideanSpace.basisFun (Fin d) ℝ) j)‖^2 ≤ ∑ k : Fin d, ‖w.2 ((EuclideanSpace.basisFun (Fin d) ℝ) k)‖^2 :=
      Finset.single_le_sum
        (f := fun k : Fin d => ‖w.2 ((EuclideanSpace.basisFun (Fin d) ℝ) k)‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hs : (∑ k : Fin d, ‖w.2 ((EuclideanSpace.basisFun (Fin d) ℝ) k)‖^2) ≤ energy d r w := le_add_of_nonneg_left (sq_nonneg _)
    have hz := hj.trans hs
    rw [hw] at hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
  apply Prod.ext h0
  apply ContinuousLinearMap.coe_injective
  apply ((EuclideanSpace.basisFun (Fin d) ℝ)).toBasis.ext
  intro j
  exact hj j
theorem energy_scale (a : ℝ) (w : ((EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin r))))) : energy d r (a • w) = a^2 * energy d r w := by
  unfold energy
  simp only [Prod.smul_fst,Prod.smul_snd,ContinuousLinearMap.smul_apply,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum,mul_add]

#print axioms energy
#print axioms energy_nonneg
#print axioms energy_eq_zero
#print axioms energy_scale
end P053.FirstJetCoercivity

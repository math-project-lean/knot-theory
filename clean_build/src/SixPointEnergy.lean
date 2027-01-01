import PhysicalSymbol
import KnotHolonomy.FullContracts20261013.ASDGeometry

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace Knot036.Cutoff
open KnotHolonomy.FullContracts20261013.ASDGeometry
open Knot036.Gaussian
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8100
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def slots : (Fin 2 → Fin 4) ≃ (Fin 4 × Fin 4) where
  toFun f := (f 0,f 1)
  invFun p := ![p.1,p.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem six_square (s : Fin 4 → Fin 4 → E)
    (h : ∀ i j, s i j = -s j i) (hd : ∀ i, s i i = 0) :
    (1 / 2 : ℝ) * (∑ p : Fin 2 → Fin 4, ‖s (p 0) (p 1)‖ ^ 2) =
      ∑ k, ‖s (pairFirst k) (pairSecond k)‖ ^ 2 := by
  have hp : (∑ p : Fin 2 → Fin 4, ‖s (p 0) (p 1)‖ ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, ‖s i j‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun i j => ‖s i j‖ ^ 2)]
    exact Fintype.sum_equiv slots _ _ (by intro p; rfl)
  rw [hp]
  norm_num [Fin.sum_univ_succ, pairFirst, pairSecond, hd]
  rw [h 1 0, h 2 0, h 3 0, h 3 2, h 1 3, h 2 1]
  simp only [norm_neg]
  ring

private theorem projected_square (t : E) :
    ‖Real.sqrt 2 • ((1/2 : ℝ) • t)‖ ^ 2 = (1/2 : ℝ) * ‖t‖ ^ 2 := by
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem six_point_energy (c : Fin 4 → ℝ) (a : Fin 4 → E)
    (d : E) (s : Fin 4 → Fin 4 → E)
    (h : ∀ i j, s i j = -s j i) (hd : ∀ i, s i i = 0)
    (ht : d = - ∑ i, c i • a i)
    (hs : ∀ k, s (pairFirst k) (pairSecond k) = Real.sqrt 2 • ((1/2 : ℝ) •
      (physicalW c a (pairFirst k) (pairSecond k) +
       physicalW c a (pairFirst (complementaryPair k)) (pairSecond (complementaryPair k))))) :
    ‖d‖ ^ 2 + (1/2 : ℝ) * (∑ p : Fin 2 → Fin 4, ‖s (p 0) (p 1)‖ ^ 2) =
    (∑ i, c i ^ 2) * ∑ j, ‖a j‖ ^ 2 := by
  rw [six_square s h hd, ht, norm_neg, ← physicalSym_norm_sq]
  simp only [hs, projected_square]
  norm_num [physicalSym, Fin.sum_univ_succ, pairFirst, pairSecond, complementaryPair]
  rw [add_comm (physicalW c a 2 3), add_comm (physicalW c a 3 1),
    add_comm (physicalW c a 1 2)]
  ring

#print axioms six_square
#print axioms six_point_energy
end Knot036.Cutoff
end

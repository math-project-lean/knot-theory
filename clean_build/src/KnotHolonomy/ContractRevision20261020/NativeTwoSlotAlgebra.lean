import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! Algebraic two-slot identities. No norm or auxiliary inner product is
put on an original tangent fiber. These rules expand its actual multilinear
map in the original coordinate frame. -/
noncomputable section
open Function
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra

variable (V W : Type*) [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

def oneSlotLinear :
    MultilinearMap ℝ (fun _ : Fin 1 => V) W →ₗ[ℝ] (V →ₗ[ℝ] W) where
  toFun T := T.toLinearMap 0 0
  map_add' T S := by
    apply LinearMap.ext
    intro v
    rfl
  map_smul' a T := by
    apply LinearMap.ext
    intro v
    rfl

def twoSlotLinear (T : MultilinearMap ℝ (fun _ : Fin 2 => V) W) :
    V →ₗ[ℝ] V →ₗ[ℝ] W := (oneSlotLinear V W).comp T.curryLeft

theorem twoSlotLinear_apply (T : MultilinearMap ℝ (fun _ : Fin 2 => V) W) (v w : V) :
    twoSlotLinear V W T v w = T ![v,w] := by
  change T (Fin.cons v (Function.update 0 0 w)) = T ![v,w]
  apply congrArg T
  funext i
  fin_cases i <;> rfl

theorem twoSlot_sum {r : ℕ} (T : MultilinearMap ℝ (fun _ : Fin 2 => V) W)
    (a b : Fin r → ℝ) (X : Fin r → V) :
    T ![∑ i : Fin r, a i • X i, ∑ j : Fin r, b j • X j] =
      ∑ i : Fin r, ∑ j : Fin r, (a i * b j) • T ![X i,X j] := by
  rw [← twoSlotLinear_apply V W]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul, twoSlotLinear_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem sum_antisymmetric_reindex {r : ℕ} (a b : Fin r → ℝ) (Z : Fin r → Fin r → W) :
    (∑ i : Fin r, (b i • (∑ k : Fin r, a k • Z k i) -
      a i • (∑ k : Fin r, b k • Z k i))) =
      ∑ k : Fin r, ∑ i : Fin r, (a k * b i) • (Z k i - Z i k) := by
  simp only [Finset.smul_sum, smul_smul, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]

#print axioms twoSlot_sum
#print axioms sum_antisymmetric_reindex

end KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra

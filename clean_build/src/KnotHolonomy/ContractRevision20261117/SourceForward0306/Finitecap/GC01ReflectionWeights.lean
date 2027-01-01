import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteFlow
import Mathlib.LinearAlgebra.Vandermonde
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def reflectionNode (N : ℕ) (j : Fin (N+1)) : ℝ := -((j.val : ℝ)+1)

theorem reflectionNode_injective (N : ℕ) : Function.Injective (reflectionNode N) := by
  intro i j h
  apply Fin.ext
  have hreal : (i.val : ℝ) = (j.val : ℝ) := by
    unfold reflectionNode at h
    linarith
  exact_mod_cast hreal

theorem reflectionNode_negative (N : ℕ) (j : Fin (N+1)) : reflectionNode N j < 0 := by
  unfold reflectionNode
  have h : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  linarith

def reflectionJetMatrix (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  (Matrix.vandermonde (reflectionNode N)).transpose

theorem reflectionJetMatrix_det_ne_zero (N : ℕ) : (reflectionJetMatrix N).det ≠ 0 := by
  unfold reflectionJetMatrix
  rw [Matrix.det_transpose, Matrix.det_vandermonde]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro h
  have heq := reflectionNode_injective N h
  have hij : i < j := Finset.mem_Ioi.mp hj
  exact (ne_of_gt hij) heq

def reflectionWeights (N : ℕ) : Fin (N+1) → ℝ :=
  Matrix.mulVec (reflectionJetMatrix N)⁻¹ (fun _ => 1)

theorem reflectionWeights_moments (N : ℕ) (k : Fin (N+1)) :
    ∑ j : Fin (N+1), reflectionWeights N j * (reflectionNode N j) ^ k.val = 1 := by
  have hunit : IsUnit (reflectionJetMatrix N).det :=
    isUnit_iff_ne_zero.mpr (reflectionJetMatrix_det_ne_zero N)
  have hmul : Matrix.mulVec (reflectionJetMatrix N) (reflectionWeights N) = (fun _ => 1) := by
    unfold reflectionWeights
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hk := congrFun hmul k
  change (∑ j : Fin (N+1), (reflectionNode N j) ^ k.val * reflectionWeights N j) = 1 at hk
  simpa only [mul_comm] using hk

#print axioms reflectionJetMatrix_det_ne_zero
#print axioms reflectionWeights_moments
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

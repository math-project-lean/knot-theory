import DeckTrace036
import FrameParallel
import TwinAlgebra

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


theorem frame_metric_pos (R : Plane → Frame4) (y : Plane) (i : Fin 4) :
    0 < frameMetric (frameMap R) i i y := by
  let L : Plane →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (R y).toContinuousLinearMap
  have H : ∃ j : Fin 4, L (unit j) ≠ 0 := by
    by_contra! h
    let v := (R y).symm (unit i)
    have hv : (∑ j : Fin 4, v j • unit j) = v := by
      simpa only [unit,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using!
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
    have h' : L v = 0 := by
      rw [← hv]
      simp only [map_sum, map_smul, h,smul_zero, Finset.sum_const_zero]
    have hc : L v = 1 := by
      change R y ((R y).symm (unit i)) i = 1
      rw [ContinuousLinearEquiv.apply_symm_apply]
      simp [unit]
    exact one_ne_zero (hc.symm.trans h')
  obtain ⟨j,hj⟩ := H
  change 0 < ∑ k : Fin 4, L (unit k) * L (unit k)
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩

theorem trace_intertwine (a b H Z : FlatOp) (r : ℝ) (hr : r ≠ 0)
    (ha : a*b + a*b = r • (1:FlatOp)) (hb : b*a + b*a = r • (1:FlatOp))
    (he : a * H = Z * a) : flatTr H = flatTr Z := by
  have ht : flatTr (b*a*H) = flatTr (a*b*Z) := by
    rw [mul_assoc,he,← mul_assoc,flatTr_triple b Z a,flatTr_triple Z a b]
  have h : flatTr ((r • (1:FlatOp)) * H) = flatTr ((r • (1:FlatOp)) * Z) := by
    conv_lhs => rw [← hb]
    conv_rhs => rw [← ha]
    rw [add_mul, add_mul, map_add,map_add,ht]
  rw [op_smul_mul,op_smul_mul,one_mul,one_mul,map_smul,map_smul] at h
  exact mul_left_cancel₀ hr h

theorem fixed_trace (R : Plane → Frame4) (H Z : ZeroMatrix) (δ : TangentMat)
    (h₀ : ∀ v : Plane, δ v 0 = v 0) (y : Plane) (hf : δ y = y)
    (he : ∀ t : Fin 4,
      (∑ j, δ (unit j) t • frameSymbol primary (frameMap R) j y) * H y =
        Z y * frameSymbol primary (frameMap R) t (δ y)) : deckTrace H y = deckTrace Z y := by
  let a := frameSymbol primary (frameMap R)
  let b := frameSymbol secondary (frameMap R)
  let r := -(2:ℝ) * frameMetric (frameMap R) 0 0 y
  have hr : r ≠ 0 := mul_ne_zero (by norm_num) (frame_metric_pos R y 0).ne'
  have hu : (∑ j, δ (unit j) 0 • a j y) = a 0 y := by
    rw [Finset.sum_eq_single (0:Fin 4)]
    · rw [h₀]
      simp [unit]
    · intro i _ hi
      rw [h₀]
      simp [unit, Ne.symm hi]
      exact zero_smul ℝ (a i y)
    · simp
  have h : a 0 y * H y = Z y * a 0 y := by
    have h := he 0
    rw [hf] at h
    exact (congrArg (· * H y) hu.symm).trans h
  exact trace_intertwine (a 0 y) (b 0 y) (H y) (Z y) r hr
    (frame_clifford primary secondary primary_clifford (frameMap R) univ y (mem_univ _) 0 0)
    (frame_clifford secondary primary secondary_clifford (frameMap R) univ y (mem_univ _) 0 0) h

#print axioms frame_metric_pos
#print axioms trace_intertwine
#print axioms fixed_trace
end Knot036.Chart
end

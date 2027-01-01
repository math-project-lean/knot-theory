import NeutralOp036
import OriginalTerm036

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace Knot036.Trivial
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets GG29Construction
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 11500
universe u v
open Knot036.Gaussian

open Knot036.Chart

theorem neutral_source_value (R : Plane → Frame4) (Γ : TangentConn) (h : Plane → ℝ)
    (K : Connection RGB) (z v : Plane) (u : Fibre) :
    srcConn R Γ h (0 : Connection RGB) z v u =
    srcConn R Γ h K z v u - spread (K z v) u := by
  rw [srcConn,srcConn,sumConn_apply,sumConn_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, Pi.zero_apply,ContinuousLinearMap.zero_apply,map_zero]
  abel

theorem neutral_term (R : Plane → Frame4) (Γ : TangentConn) (h : Plane → ℝ)
    (K : Connection RGB) (a : FirstMatrix) (b : ZeroMatrix) (U : Set Plane)
    (ha : ∀ j, EqOn (a j) (frameSymbol primary (frameMap R) j) U)
    (hb : EqOn b (diracTerm (frameSymbol primary (frameMap R)) (srcConn R Γ h K)) U) :
    EqOn (eraseColour a b K)
      (diracTerm (frameSymbol primary (frameMap R)) (srcConn R Γ h 0)) U := by
  intro z hz
  apply ContinuousLinearMap.ext
  intro w
  rw [eraseColour,ContinuousLinearMap.sub_apply,hb hz]
  simp only [extra,diracTerm,originalForm,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha j hz,neutral_source_value,map_sub]
#print axioms neutral_source_value
#print axioms neutral_term
end Knot036.Trivial
end

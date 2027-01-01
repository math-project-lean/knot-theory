import SpinCommutant
import SpinSymbol
import ExtraDerivative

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


def eraseColour (A : FirstMatrix) (B : ZeroMatrix) (C : Connection RGB) : ZeroMatrix :=
  fun z => B z - extra A (originalForm C) z

theorem restore (A : FirstMatrix) (B : ZeroMatrix) (C : Connection RGB) :
    coupled A (eraseColour A B C) (originalForm C) = B := by
  funext z
  rw [coupled_eq, eraseColour, sub_add_cancel]

theorem erase_smooth {U : Set Plane} {A : FirstMatrix} {B : ZeroMatrix}
    {C : Connection RGB} (ha : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (hb : ContDiffOn ℝ ∞ B U) (hc : ContDiffOn ℝ ∞ C U) :
    ContDiffOn ℝ ∞ (eraseColour A B C) U :=
  hb.sub (extra_smooth U A _ ha (fun _ => hc.clm_apply contDiffOn_const))

theorem erase_spin (A : FirstMatrix) (B : ZeroMatrix) (C : Connection RGB)
    (z : Plane) (hA : ∀ j, IsSpin (A j z)) (G : Fibre → Fin 4 → Fibre)
    (hG : ∀ K v j, G (spread K v) j = spread K (G v j))
    (h : ∀ v, B z v = ∑ j, A j z (G v j + spread (C z (unit j)) v)) :
    IsSpin (eraseColour A B C z) := by
  have he (v : Fibre) : eraseColour A B C z v = ∑ j, A j z (G v j) := by
    simp only [eraseColour, extra, originalForm, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, h, map_add,
      Finset.sum_add_distrib,add_sub_cancel_right]
  apply spin_of_commutes
  intro K v
  rw [he,he,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hG]
  exact congrArg (fun L : FlatOp => L (G v j)) ((hA j).commute K)
#print axioms eraseColour
#print axioms restore
#print axioms erase_smooth
#print axioms erase_spin
end Knot036.Chart
end

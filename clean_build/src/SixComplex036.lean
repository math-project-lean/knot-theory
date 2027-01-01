import TwoSupport036
import SmoothSplit036
import CapRetract036
import SectorLift036
import ExtendClosed036
import SigmaCap036
import EntryCharts036
import ExitAct036
import TopLocal036
import RetainedLift
import RetainedClosedIntegral
import OriginalSamples
import RightCapTarget
import CapSamples
import RankTurn
import IncomingSlots
import ChannelLaws036
import SmoothEnds036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

namespace Knot036.Tail

open scoped BigOperators Matrix RealInnerProductSpace
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry

def components (e : Fin 4 → Plane) (a : PE 2) (k : Fin 6) : ℂ :=
  a ![e (pairFirst k), e (pairSecond k)]

private theorem components_swap (a : PE 2) (u v : Plane) : a ![u, v] = -a ![v, u] := by
  have h := a.toAlternatingMap.map_swap ![v, u] (by decide : (0 : Fin 2) ≠ 1)
  convert h using 1
  apply congrArg a
  funext j
  fin_cases j <;> rfl

private theorem wedge_components (e : Fin 4 → Plane) (a b : PE 2) :
    SC03.complexWedge₂₂ a b e =
      ∑ k : Fin 6, components e a k * components e b (complementaryPair k) := by
  rw [SC03.complexWedge₂₂_apply, components_swap b (e 1) (e 3), components_swap a (e 1) (e 3)]
  norm_num [components, Fin.sum_univ_succ, pairFirst, pairSecond, complementaryPair] <;> ring

theorem components_wedge (e : Fin 4 → Plane) (a b : PE 2) :
    (SC03.complexWedge₂₂ ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap a)
      b e).re =
      ∑ k : Fin 6, inner ℝ (components e a k) (components e b (complementaryPair k)) := by
  rw [wedge_components]
  change Complex.reCLM
    (∑ k : Fin 6, components e ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap a)
      k * components e b (complementaryPair k)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  let x := components e a k
  let y := components e b (complementaryPair k)
  change (star x * y).re = inner ℝ x y
  simp [Complex.inner, Complex.mul_re] <;> ring

theorem components_energy (e : Fin 4 → Plane) (a : PE 2) :
    (1 / 2 : ℝ) * (∑ p : Fin 2 → Fin 4, ‖a (fun i => e (p i))‖ ^ 2) =
      ∑ k, ‖components e a k‖ ^ 2 := by
  have hTuple (p : Fin 2 → Fin 4) : (fun i => e (p i)) = ![e (p 0), e (p 1)] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hTuple]
  exact Knot036.Cutoff.six_square (fun i j => a ![e i, e j])
    (fun i j => components_swap a (e i) (e j))
    (fun i => a.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide))

theorem components_zero (R : Frame4) (a : PE 2)
    (h : ∀ k, components (frameVector R) a k = 0) : a = 0 :=
  Knot036.Coh.six_vanish a R h

#print axioms components
#print axioms components_wedge
#print axioms components_energy
#print axioms components_zero

end Knot036.Tail
end

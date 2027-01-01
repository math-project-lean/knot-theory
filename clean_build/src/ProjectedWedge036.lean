import FiniteBranch036
import SegmentPotential036
import ProjectedHomotopy036
import DualSpan036
import NeutralStrip036
import SC25RationalImageCycle
import OX07OrdinaryDRReadback
import OX07NativeComparison
import OX07FirstIntegration
import SC25BoundaryClockGerm
import SC25PositiveScalarLocal
import SC25CenteredCubeGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT03
import CutAtlas036
import KernelCount036
import RestoreCore036
import PointPDE036
import Portion036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT07
import SmoothHarmonic036
import ChartConeLift036
import FlatTargetPosting036
import FlatPostedDerivative036
import RetainedLift
import FlatSourceMatch036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

namespace Knot036.Coh

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open Knot036.Chart

private theorem swap_two {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q : NativeAlternating 4 2 Z) (u v : Plane) :
    q ![u, v] = -q ![v, u] := by
  have h := q.toAlternatingMap.map_swap ![v, u] (by decide : (0 : Fin 2) ≠ 1)
  convert h using 1
  apply congrArg q
  funext j
  fin_cases j <;> rfl

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem six_inner (a b : Fin 4 → Fin 4 → W)
    (ha : ∀ i j, a i j = -a j i) (hb : ∀ i j, b i j = -b j i)
    (hda : ∀ i, a i i = 0) (hdb : ∀ i, b i i = 0) :
    (1/2 : ℝ) * (∑ p : Fin 2 → Fin 4, inner ℝ (a (p 0) (p 1)) (b (p 0) (p 1))) =
      ∑ k, inner ℝ (a (pairFirst k) (pairSecond k)) (b (pairFirst k) (pairSecond k)) := by
  have ha' := Knot036.Cutoff.six_square a ha hda
  have hb' := Knot036.Cutoff.six_square b hb hdb
  have hab := Knot036.Cutoff.six_square (fun i j => a i j + b i j)
    (by
      intro i j
      rw [ha i j, hb i j]
      abel)
    (by intro i; rw [hda i, hdb i, add_zero])
  simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum] at hab
  linarith only [ha', hb', hab]

theorem projected_wedge (T S H : NativeAlternating 4 2 W)
    (β α : Plane [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → Plane) (b : W)
    (hβ : ∀ u v, β ![u, v] = (↑(inner ℝ b (T ![u, v])) : ℂ))
    (hα : ∀ u v, S ![u, v] = (α ![u, v]).re • b)
    (ha : ∀ u v, (α ![u, v]).im = 0)
    (ht : ∀ k : Fin 6, T ![e (pairFirst (complementaryPair k)),
        e (pairSecond (complementaryPair k))] = T ![e (pairFirst k), e (pairSecond k)])
    (hh : ∀ k : Fin 6, H ![e (pairFirst k), e (pairSecond k)] =
      S ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))]) :
    (1/2 : ℝ) * (∑ k : Fin 2 → Fin 4, inner ℝ (T (fun j => e (k j)))
      ((Real.sqrt 2 • ((1/2 : ℝ) • (S + H))) (fun j => e (k j)))) =
        Real.sqrt 2 * (SC03.complexWedge₂₂ α β e).re := by
  let U : NativeAlternating 4 2 W := Real.sqrt 2 • ((1/2 : ℝ) • (S + H))
  let t (k : Fin 6) := T ![e (pairFirst k), e (pairSecond k)]
  let a (k : Fin 6) := (α ![e (pairFirst k), e (pairSecond k)]).re
  let c (k : Fin 6) := inner ℝ b (t k)
  let p := complementaryPair
  have hp (k : Fin 6) : p (p k) = k := by fin_cases k <;> rfl
  have hFixed (k : Fin 6) : c (p k) = c k := congrArg (inner ℝ b) (ht k)
  have hTuple (k : Fin 2 → Fin 4) : (fun j => e (k j)) = ![e (k 0), e (k 1)] := by
    funext j
    fin_cases j <;> rfl
  change (1/2 : ℝ) * (∑ k : Fin 2 → Fin 4, inner ℝ (T (fun j => e (k j)))
      (U (fun j => e (k j)))) = _
  simp_rw [hTuple]
  rw [six_inner (fun i j => T ![e i, e j]) (fun i j => U ![e i, e j])
    (fun i j => swap_two T (e i) (e j)) (fun i j => swap_two U (e i) (e j))
    (fun i => T.map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide))
    (fun i => U.map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide))]
  have hSlot (k : Fin 6) :
      inner ℝ (t k) (U ![e (pairFirst k), e (pairSecond k)]) =
        (Real.sqrt 2 / 2) * (c k * a k + c k * a (p k)) := by
    change inner ℝ (t k) (Real.sqrt 2 • ((1/2 : ℝ) •
      (S ![e (pairFirst k), e (pairSecond k)] + H ![e (pairFirst k), e (pairSecond k)]))) = _
    rw [hh k, hα, hα]
    have hComm : inner ℝ (t k) b = c k := real_inner_comm _ _
    simp only [inner_add_right, real_inner_smul_right, hComm]
    change Real.sqrt 2 * ((1/2 : ℝ) * (a k * c k + a (p k) * c k)) = _
    ring
  have hWedge : (SC03.complexWedge₂₂ α β e).re = ∑ k, a k * c (p k) := by
    rw [SC03.complexWedge₂₂_apply, swap_two β (e 1) (e 3), swap_two α (e 1) (e 3)]
    simp only [mul_neg, neg_mul, sub_neg_eq_add, Complex.add_re, Complex.mul_re, hβ, ha,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    norm_num [a, c, t, p, Fin.sum_univ_succ, pairFirst, pairSecond, complementaryPair]
    <;> ring
  have hDiagonal : (∑ k, c k * a k) = ∑ k, a k * c (p k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hFixed k, mul_comm]
  have hReindex : (∑ k, c k * a (p k)) = ∑ k, a k * c (p k) := by
    let swap : Fin 6 ≃ Fin 6 := ⟨p, p, hp, hp⟩
    apply Fintype.sum_equiv swap
    intro k
    change c k * a (p k) = a (p k) * c (p (p k))
    rw [hp k, mul_comm]
  change (∑ k : Fin 6, inner ℝ (t k) (U ![e (pairFirst k), e (pairSecond k)])) = _
  simp_rw [hSlot]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hWedge, hDiagonal, hReindex]
  ring

#print axioms projected_wedge

end Knot036.Coh
end

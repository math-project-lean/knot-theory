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
open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

namespace Knot036.Coh

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open Knot036.Chart

private theorem wedge_slots (β : Plane [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → Plane) :
    SC03.complexWedge₂₂ β β e =
      ∑ k : Fin 6, β ![e (pairFirst k), e (pairSecond k)] *
        β ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] := by
  have hSwap : β ![e 1, e 3] = -β ![e 3, e 1] := by
    have h := β.toAlternatingMap.map_swap ![e 3, e 1] (by decide : (0 : Fin 2) ≠ 1)
    convert h using 1
    apply congrArg β
    funext j
    fin_cases j <;> rfl
  rw [SC03.complexWedge₂₂_apply, hSwap]
  norm_num [Fin.sum_univ_succ, pairFirst, pairSecond, complementaryPair] <;> ring

theorem signed_wedge {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : NativeAlternating 4 2 W) (β : Plane [⋀^Fin 2]→L[ℝ] ℂ)
    (e : Fin 4 → Plane) (L : W →ₗ[ℝ] ℝ)
    (hβ : ∀ u v : Plane, β ![u, v] = (↑(L (T ![u, v])) : ℂ))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ k : Fin 6,
      T ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] =
        σ • T ![e (pairFirst k), e (pairSecond k)]) :
    σ * (SC03.complexWedge₂₂ β β e).re =
      ∑ k : Fin 6, (L (T ![e (pairFirst k), e (pairSecond k)])) ^ 2 := by
  let c (k : Fin 6) : ℝ := L (T ![e (pairFirst k), e (pairSecond k)])
  have hC (k : Fin 6) : c (complementaryPair k) = σ * c k := by
    simpa only [c, map_smul, smul_eq_mul] using congrArg L (hs k)
  have hSquare : σ * σ = 1 := by
    rcases hσ with h | h <;> norm_num [h]
  have hW : (SC03.complexWedge₂₂ β β e).re =
      ∑ k : Fin 6, c k * c (complementaryPair k) := by
    rw [wedge_slots]
    change Complex.reCLM (∑ k : Fin 6, β ![e (pairFirst k), e (pairSecond k)] *
      β ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))]) = _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Complex.reCLM_apply, hβ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, c]
  change σ * (SC03.complexWedge₂₂ β β e).re = ∑ k : Fin 6, c k ^ 2
  rw [hW, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hC k]
  calc
    σ * (c k * (σ * c k)) = (σ * σ) * c k ^ 2 := by ring
    _ = _ := by rw [hSquare, one_mul]

#print axioms signed_wedge

end Knot036.Coh
end

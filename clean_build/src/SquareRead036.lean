import SixVanish036
import StarSlots036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import SignedWedge036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import FrameMarked036
import UnitCup036
import ChartRay036
import ChartDivergence036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart Knot036.Trivial Knot036.Forms OX07
open GG29Construction

universe u v

open KnotHolonomy.FullContracts20261013.ASDGeometry
open Knot036.Box
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (R : Frame4) (C : Y ≃ₗᵢ[ℝ] RGB) (T H : NativeAlternating 4 2 Y)

def TestSquares (a : RGB → ℝ) : Prop :=
  (∀ b, 0 ≤ a b) ∧ ((∀ b, a b = 0) → T = 0)

theorem slots_square (hR : 0 < LinearMap.det R.toLinearEquiv.toLinearMap)
    (hH : ∀ k : Fin 6, H ![R (unit (pairFirst k)), R (unit (pairSecond k))] =
      T ![R (unit (pairFirst (complementaryPair k))), R (unit (pairSecond (complementaryPair k)))])
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : H = σ • T)
    (β : RGB → Plane [⋀^Fin 2]→L[ℝ] ℂ) (a : RGB → ℝ)
    (hβ : ∀ b u v, β b ![u,v] = (↑(inner ℝ b (C (T ![u,v]))) : ℂ))
    (ha : ∀ b, a b = σ * (SC03.complexWedge₂₂ (β b) (β b) unit).re) :
    TestSquares T a := by
  let e := fun k => R (unit k)
  let t : Fin 6 → RGB := fun k => C (T ![e (pairFirst k), e (pairSecond k)])
  have he (k : Fin 6) :
      T ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] =
      σ • T ![e (pairFirst k), e (pairSecond k)] := by
    refine (hH k).symm.trans ?_
    rw [hs]
    rfl
  have hx (b : RGB) :
      a b * LinearMap.det R.toLinearEquiv.toLinearMap =
        ∑ k, (inner ℝ b (t k))^2 := by
    let L : Y →ₗ[ℝ] ℝ := (innerSL ℝ b).toLinearMap.comp C.toLinearEquiv.toLinearMap
    rw [ha, mul_assoc,← top_frame]
    exact signed_wedge T (β b) e L (hβ b) σ hσ he
  constructor
  · intro b
    refine nonneg_of_mul_nonneg_left ?_ hR
    rw [hx]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro hz
    apply six_vanish T R
    intro k
    have hzero := hx (t k)
    rw [hz,zero_mul] at hzero
    have heq : (inner ℝ (t k) (t k))^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero.symm k (Finset.mem_univ _)
    have h₀ : t k = 0 := inner_self_eq_zero.mp (sq_eq_zero_iff.mp heq)
    exact C.injective (h₀.trans (map_zero C).symm)

#print axioms TestSquares
#print axioms slots_square
end Knot036.Coh
end

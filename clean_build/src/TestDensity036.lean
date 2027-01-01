import ThreeTest036
import StarSlots036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import OneTest036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import ProjectedWedge036
import NativeChain036
import SurfaceRep036
import TestCoefficient036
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

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem test_fibre {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] (U : Set Plane) (hu : IsOpen U)
    (F : Plane → W' →L[ℝ] Fibre) (hF : ContDiffOn ℝ ∞ F U)
    (s : Plane → W') (hs : ContDiff ℝ ∞ s) (hk : HasCompactSupport s) (ht : tsupport s ⊆ U) :
    TestIn U (fun z => F z (s z)) := by
  have hsub : tsupport (fun z => F z (s z)) ⊆ tsupport s := by
    apply closure_mono
    intro z hz h
    exact hz (by change s z = 0 at h; show F z (s z) = 0; rw [h,map_zero])
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans ht⟩
  intro z
  by_cases hz : z ∈ tsupport s
  · exact (hF.contDiffAt (hu.mem_nhds (ht hz))).clm_apply hs.contDiffAt
  · apply (contDiffAt_const (c := (0 : Fibre))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    change F y (s y) = 0
    rw [show s y = 0 from hy,map_zero]

theorem test_density (T S H H' : NativeAlternating 4 2 W)
    (β α : Plane [⋀^Fin 2]→L[ℝ] ℂ) (R : Frame4) (C : W ≃ₗᵢ[ℝ] RGB) (b : RGB)
    (h c a : ℝ) (p q : W)
    (hp : p = 0)
    (ha : a = h ^ 2 * (inner ℝ p q + (1/2:ℝ) *
      ∑ k : Fin 2 → Fin 4, inner ℝ (T (fun j => R (unit (k j))))
        ((Real.sqrt 2 • ((1/2:ℝ) • (S+H))) (fun j => R (unit (k j))))))
    (hc : h^2 * LinearMap.det R.toLinearEquiv.toLinearMap = c)
    (hβ : ∀ u v, β ![u,v] = (↑(inner ℝ b (C (T ![u,v]))) : ℂ))
    (hα : ∀ u v, S ![u,v] = (α ![u,v]).re • C.symm b ∧ (α ![u,v]).im = 0)
    (ht : H' = T)
    (ht' : ∀ k : Fin 6, H' ![R (unit (pairFirst k)),R (unit (pairSecond k))] =
      T ![R (unit (pairFirst (complementaryPair k))),R (unit (pairSecond (complementaryPair k)))])
    (hh : ∀ k : Fin 6, H ![R (unit (pairFirst k)),R (unit (pairSecond k))] =
      S ![R (unit (pairFirst (complementaryPair k))),R (unit (pairSecond (complementaryPair k)))]) :
    a = (c * Real.sqrt 2) * (SC03.complexWedge₂₂ α β unit).re := by
  let e := fun j => R (unit j)
  have hβ' (u v : Plane) : β ![u,v] = (↑(inner ℝ (C.symm b) (T ![u,v])) : ℂ) := by
    rw [hβ,← C.inner_map_map (C.symm b) (T ![u,v]), C.apply_symm_apply]
  subst H'
  have h0 := projected_wedge T S H β α e (C.symm b) hβ'
    (fun u v => (hα u v).1) (fun u v => (hα u v).2) (fun k => (ht' k).symm) hh
  rw [ha,hp,inner_zero_left,zero_add,← hc]
  have htop : (SC03.complexWedge₂₂ α β e).re =
      (SC03.complexWedge₂₂ α β unit).re * LinearMap.det R.toLinearEquiv.toLinearMap :=
    top_frame _ _
  rw [htop] at h0
  refine (congrArg (fun x => h^2 * x) h0).trans ?_
  ring

#print axioms test_fibre
#print axioms test_density
end Knot036.Coh
end

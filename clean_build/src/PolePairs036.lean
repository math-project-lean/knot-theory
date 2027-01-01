import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import TrivialKernel036
import SlidePoint036
import SignedWedge036
import AngularLocations036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import OneTest036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import ClockNormalization036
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
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000

namespace Knot036.Membrane

open Topology Set Function
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapSlitSheets
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapOriginBall

@[reducible] private def sphereTopologyP : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

attribute [local instance] sphereTopologyP

section

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (e f : CapSlitCoverFiber x d n) {p q : CapSurface x} (γ : Path p p) (η : Path q q)

local notation "amplitude" => capIntersectionAmplitude x d
local notation "firstSphere" => capFiniteAngularSphereMap x d n hn e amplitude
  (capIntersectionAmplitude_pos x d) (capIntersectionAmplitude_bound x d) γ
local notation "secondSphere" => capFiniteAngularSphereMap x d n hn f (2 * amplitude)
  (capIntersectionDouble_pos x d) (capIntersectionDouble_bound x d) η

def coincidences : Set (TauCeti.Sphere2 × TauCeti.Sphere2) :=
  {v | (firstSphere).toFun v.1 = (secondSphere).toFun v.2}

def sharedSheets : Set (Bool × Bool) :=
  {c | capFiniteBodyIndex x d n e c.1 = capFiniteBodyIndex x d n f c.2}

private theorem pole_injective : Function.Injective pole := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact False.elim (TauCeti.Sphere2.north_ne_south h.symm)
  · exact False.elim (TauCeti.Sphere2.north_ne_south h)
  · rfl

private theorem cover_origin_projection (s : CapSlitCoverFiber x d n) :
    (capBranchedProjection x d n (capCoverInclusion x d n s.val)).val = 0 := by
  let z : OriginBall := ⟨0, by norm_num [OriginBall, Metric.mem_ball]⟩
  have he : originBallSheet x d n s z = capCoverInclusion x d n s.val :=
    originBallSheet_zero x d n s
  rw [← he]
  exact originBallSheet_projection x d n s z

private def polePairMap (c : ↥(sharedSheets x d n e f)) :
    ↥(coincidences x d n hn e f γ η) :=
  ⟨(pole c.val.1, pole c.val.2), by
    have hsheet : capFiniteBodyIndex x d n e c.val.1 = capFiniteBodyIndex x d n f c.val.2 :=
      c.property
    have hF := pole_value x d n hn e amplitude (capIntersectionAmplitude_pos x d)
      (capIntersectionAmplitude_bound x d) γ c.val.1
    have hG := pole_value x d n hn f (2 * amplitude) (capIntersectionDouble_pos x d)
      (capIntersectionDouble_bound x d) η c.val.2
    exact hF.trans ((congrArg (fun s : CapSlitCoverFiber x d n =>
      capCoverInclusion x d n s.val) hsheet).trans hG.symm)⟩

private theorem polePair_bijective : Function.Bijective (polePairMap x d n hn e f γ η) := by
  constructor
  · intro c c' h
    have hpair : (pole c.val.1, pole c.val.2) = (pole c'.val.1, pole c'.val.2) :=
      congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (pole_injective (congrArg Prod.fst hpair))
      (pole_injective (congrArg Prod.snd hpair)))
  · intro w
    have h : (firstSphere).toFun w.val.1 = (secondSphere).toFun w.val.2 := w.property
    obtain ⟨b₀, _, _, horigin⟩ :=
      capFiniteAngularSpheres_intersection x d n hn amplitude (2 * amplitude)
        (capIntersectionAmplitude_pos x d) (capIntersectionDouble_pos x d)
        (capIntersectionAmplitude_bound x d) (capIntersectionDouble_bound x d)
        (capIntersectionAmplitudes_ne x d) e f γ η w.val.1 w.val.2 h
    let project := fun v : CapFilledCarrier x d n => (capBranchedProjection x d n v).val
    have hFzero : project ((firstSphere).toFun w.val.1) = 0 :=
      (congrArg project horigin).trans (cover_origin_projection x d n
        (capFiniteBodyIndex x d n e b₀))
    have hGzero : project ((secondSphere).toFun w.val.2) = 0 :=
      (congrArg project h.symm).trans hFzero
    obtain ⟨b, hb⟩ := pole_detect x d n hn e amplitude (capIntersectionAmplitude_pos x d)
      (capIntersectionAmplitude_bound x d) γ w.val.1 hFzero
    obtain ⟨c, hc⟩ := pole_detect x d n hn f (2 * amplitude) (capIntersectionDouble_pos x d)
      (capIntersectionDouble_bound x d) η w.val.2 hGzero
    have hF := pole_value x d n hn e amplitude (capIntersectionAmplitude_pos x d)
      (capIntersectionAmplitude_bound x d) γ b
    have hG := pole_value x d n hn f (2 * amplitude) (capIntersectionDouble_pos x d)
      (capIntersectionDouble_bound x d) η c
    have hi : capCoverInclusion x d n (capFiniteBodyIndex x d n e b).val =
        capCoverInclusion x d n (capFiniteBodyIndex x d n f c).val :=
      hF.symm.trans ((congrArg (fun z => (firstSphere).toFun z) hb.symm).trans
        (h.trans ((congrArg (fun z => (secondSphere).toFun z) hc).trans hG)))
    have hs : (b, c) ∈ sharedSheets x d n e f := Subtype.ext (Sum.inl.inj hi)
    exact ⟨⟨(b, c), hs⟩, Subtype.ext (Prod.ext hb.symm hc.symm)⟩

def polePairs : ↥(sharedSheets x d n e f) ≃ ↥(coincidences x d n hn e f γ η) :=
  Equiv.ofBijective (polePairMap x d n hn e f γ η) (polePair_bijective x d n hn e f γ η)

theorem polePairs_apply (c : ↥(sharedSheets x d n e f)) :
    (polePairs x d n hn e f γ η c).val = (pole c.val.1, pole c.val.2) := rfl

end

#print axioms coincidences
#print axioms sharedSheets
#print axioms polePairs
#print axioms polePairs_apply

end Knot036.Membrane

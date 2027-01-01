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
import PolarLifting036
import CrossInduction036
import CastTwo036
import FrameMarked036
import AngularLeg036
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

open Topology Set
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapSlitSheets
open SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass SourceCapAngularNormalBox
open SourceCapAngularMembrane SourceCapSmallRadialBody SourceCapSmallConePair
open SourceActualCapRadialCurtain

@[reducible] private def sphereTop : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

@[reducible] private def coreTop (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTop coreTop

private theorem leg_time_continuous (b : Bool) : Continuous (legTime b) := by
  have h₂ : Continuous (fun t : unitInterval => t.val / 2) :=
    continuous_subtype_val.div_const _
  have h₄ : Continuous (fun t : unitInterval => t.val / 4) :=
    continuous_subtype_val.div_const _
  cases b
  · exact (continuous_const.sub h₄).subtype_mk _
  · exact h₂.subtype_mk _

open KnotHolonomy.ContractRevision20261109.SourceCapFiniteLocalNormal

def legClock (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {p : CapSurface x}
    (γ : Path p p) (b : Bool) : C(unitInterval × Circle, unitInterval) where
  toFun q := legTime b ((smallBodyTime x d).toFun
    (((capInteriorCoreCircle x d γ).toFun q.2).val, q.1))
  continuous_toFun := by
    have hc : Continuous (fun q : unitInterval × Circle =>
        ((capInteriorCoreCircle x d γ).toFun q.2).val) :=
      continuous_subtype_val.comp
        ((capInteriorCoreCircle x d γ).continuous_toFun.comp continuous_snd)
    exact (leg_time_continuous b).comp
      ((smallBodyTime x d).continuous_toFun.comp (hc.prodMk continuous_fst))

theorem leg_zero (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {p : CapSurface x}
    (γ : Path p p) (b : Bool) (z : Circle) :
    ((legClock x d γ b).toFun (0,z)).val = if b then 0 else 1 := by
  let q := ((capInteriorCoreCircle x d γ).toFun z).val
  have hzero : ((smallBodyTime x d).toFun (q, (0 : unitInterval))).val = 0 := by
    change (0 : ℝ) / 4 / capRadialScale x d q = 0
    simp only [zero_div]
  change (legTime b ((smallBodyTime x d).toFun (q,0))).val = if b then 0 else 1
  cases b
  · change 1 - ((smallBodyTime x d).toFun (q,0)).val / 4 = 1
    rw [hzero, zero_div, sub_zero]
  · change ((smallBodyTime x d).toFun (q,0)).val / 2 = 0
    rw [hzero, zero_div]

theorem leg_inside (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {p : CapSurface x}
    (γ : Path p p) (b : Bool) (t : unitInterval) (z : Circle) (h : 0 < t.val) :
    0 < ((legClock x d γ b).toFun (t,z)).val ∧
      ((legClock x d γ b).toFun (t,z)).val < 1 := by
  let q := ((capInteriorCoreCircle x d γ).toFun z).val
  let u := (smallBodyTime x d).toFun (q,t)
  have hu : 0 < u.val := by
    change 0 < t.val / 4 / capRadialScale x d q
    exact div_pos (div_pos h (by norm_num)) (capRadialScale_pos x d q)
  have hu' : u.val < 1 := smallBodyTime_lt_one x d q t
  change 0 < (legTime b u).val ∧ (legTime b u).val < 1
  cases b
  · change 0 < 1 - u.val / 4 ∧ 1 - u.val / 4 < 1
    constructor <;> linarith
  · change 0 < u.val / 2 ∧ u.val / 2 < 1
    constructor <;> linarith

theorem leg_link (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {p : CapSurface x}
    (γ : Path p p) (b : Bool) (n : ℕ) (hn : 0 < n) (e : CapSlitCoverFiber x d n)
    (a : ℝ) (ha : 0 < a) (haw : a ≤ capAngularBoxWidth x d) (t : unitInterval) (z : Circle) :
    (capFiniteAngularSphereMap x d n hn e a ha haw γ).toFun
      (TauCeti.suspensionToSphere.toFun ((legClock x d γ b).toFun (t,z),z)) =
    (capSmallAngularDisk x d n (capFiniteBodyIndex x d n e b) (capFiniteBodyOffset a b)
      (capOriginalInteriorCircle x d γ)).toFun (polarDiskPoint t z) := by
  let q := ((capInteriorCoreCircle x d γ).toFun z).val
  let u := (smallBodyTime x d).toFun (q,t)
  exact (leg_read x d n hn e a ha haw γ b u (smallBodyTime_lt_one x d q t) z).trans
    (capSmallAngularDisk_finite_body x d n e a ha haw γ b t z).symm

end Knot036.Membrane

#print axioms Knot036.Membrane.legClock
#print axioms Knot036.Membrane.leg_zero
#print axioms Knot036.Membrane.leg_inside
#print axioms Knot036.Membrane.leg_link

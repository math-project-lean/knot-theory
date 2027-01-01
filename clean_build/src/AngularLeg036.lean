import MakeScalar036
import ThreeTest036
import StarSlots036
import RetainedLift
import VerticalPart036
import FlatSourceMatch036
import GradientReading036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import TargetReading036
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
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapAngularNormalBox SourceCapAngularCylinderFamily SourcePathCylinderHomotopy
open SourceCapAngularMembrane


@[reducible] private def sphereTop : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTop (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTop coreTop

def legTime (b : Bool) (t : unitInterval) : unitInterval :=
  if b then
    ⟨t.val / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
  else
    ⟨1 - t.val / 4, ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩

private theorem joined_legs {X : Type*} [TopologicalSpace X] {p q r s : X}
    (A : Path p q) (B : Path q r) (C : Path s r) (b : Bool)
    (t : unitInterval) (ht : t.val < 1) :
    (A.trans (B.trans C.symm)) (legTime b t) = if b then A t else C t := by
  cases b
  · change (A.trans (B.trans C.symm)) (legTime false t) = C t
    let u : unitInterval :=
      ⟨1 - t.val / 2, ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
    have hfirst : ¬ (legTime false t).val ≤ 1 / 2 := by
      change ¬ 1 - t.val / 4 ≤ 1 / 2
      linarith [t.property.2]
    have hu (h : 2 * (legTime false t).val - 1 ∈ Icc (0 : ℝ) 1) :
        (⟨2 * (legTime false t).val - 1, h⟩ : unitInterval) = u := by
      apply Subtype.ext
      change 2 * (1 - t.val / 4) - 1 = 1 - t.val / 2
      ring
    rw [Path.trans_apply A, dite_eq_right hfirst, hu]
    have hsecond : ¬ u.val ≤ 1 / 2 := by
      change ¬ 1 - t.val / 2 ≤ 1 / 2
      linarith
    have hv (h : 2 * u.val - 1 ∈ Icc (0 : ℝ) 1) :
        (⟨2 * u.val - 1, h⟩ : unitInterval) = unitInterval.symm t := by
      apply Subtype.ext
      change 2 * (1 - t.val / 2) - 1 = 1 - t.val
      ring
    rw [Path.trans_apply B, dite_eq_right hsecond, hv]
    simpa only [Path.symm_apply, Function.comp_apply, unitInterval.symm_symm]
  · change (A.trans (B.trans C.symm)) (legTime true t) = A t
    have hfirst : (legTime true t).val ≤ 1 / 2 := by
      change t.val / 2 ≤ 1 / 2
      linarith [t.property.2]
    have hu (h : 2 * (legTime true t).val ∈ Icc (0 : ℝ) 1) :
        (⟨2 * (legTime true t).val, h⟩ : unitInterval) = t := by
      apply Subtype.ext
      change 2 * (t.val / 2) = t.val
      ring
    rw [Path.trans_apply A, dite_eq_left hfirst, hu]

theorem leg_read (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (hn : 0 < n) (e : CapSlitCoverFiber x d n) (a : ℝ) (ha : 0 < a)
    (haw : a ≤ capAngularBoxWidth x d) {p : CapSurface x} (γ : Path p p)
    (b : Bool) (t : unitInterval) (ht : t.val < 1) (c : Circle) :
    (capFiniteAngularSphereMap x d n hn e a ha haw γ).toFun
        (TauCeti.suspensionToSphere.toFun (legTime b t, c)) =
      capFiniteBodyPoint x d n a ha haw e b ((capInteriorCoreCircle x d γ).toFun c) t := by
  let L := capInteriorCoreCircle x d γ
  refine (pathSphereMap_suspension (capAngularSlicePath x d n hn e a ha haw L 1)
    (legTime b t,c)).trans ?_
  refine (capAngularSlicePath_apply x d n hn e a ha haw L 1 (legTime b t) c).trans ?_
  rw [capAngularCylinderFamily_apply, capAngularFamilyJoinedPath, joined_legs _ _ _ b t ht]
  cases b <;> first
  | rfl
  | change (capAngularFamilyBody x d n hn (capFiniteBodyIndex x d n e _)
      (capFiniteBodyOffset a _) (capFiniteBodyOffset_ribbon x d a ha haw _)
      (capInteriorCoreCircle x d γ)) (t, 1, c) = _
    rw [capAngularFamilyBody_apply]
    rfl

end Knot036.Membrane

#print axioms Knot036.Membrane.legTime
#print axioms Knot036.Membrane.leg_read

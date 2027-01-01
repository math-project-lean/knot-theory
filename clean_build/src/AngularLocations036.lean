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

open Topology Set Function
open scoped unitInterval
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapSlitSheets
open SourceCapAngularNormalBox SourceCapAngularCone SourceActualCapRadialCurtain
open SourceCapAngularCylinderFamily SourceCapFiniteRepresentativeLocation
open SourceCapFinitePieceSeparation SourceCapAngularSphereClass SourcePathCylinderHomotopy
open SourceActualCurtainRibbonInjectivity SourceCapClockwiseDeck SourceCapInwardAngularSlit


@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTopologyM (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTopologyM coreTopologyM

noncomputable def pole (b : Bool) : TauCeti.Sphere2 :=
  if b then TauCeti.Sphere2.north else TauCeti.Sphere2.south

private theorem body_time_zero
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (e : CapSlitCoverFiber x d n) (a : ℝ) (haw : ‖a‖ ≤ curtainRibbonWidth x d)
    (L : C(Circle, CapInteriorCore x d)) (t : unitInterval) (w : Circle)
    (h : (capBranchedProjection x d n
      ((capAngularFamilyBodyPath x d n hn e a haw L t) (1, w))).val = 0) :
    (t : ℝ) = 0 := by
  change (capBranchedProjection x d n
    (capAngularFamilyBody x d n hn e a haw L (t, 1, w))).val = 0 at h
  rw [capAngularFamilyBody_apply, capFiniteBody_projection] at h
  have hp := capRadialScale_pos x d (L w).val
  have hnorm := angularRadialPoint_norm x d (L w).val a
    (capRadialScale x d (L w).val * (t : ℝ)) (mul_nonneg hp.le t.2.1)
  rw [h, norm_zero] at hnorm
  exact (mul_eq_zero.mp hnorm.symm).resolve_left hp.ne'

private theorem strip_nonzero
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (e : CapSlitCoverFiber x d n) (a : ℝ) (ha : 0 < a)
    (haw : a ≤ capAngularBoxWidth x d) (L : C(Circle, CapInteriorCore x d))
    (t : unitInterval) (w : Circle) :
    (capBranchedProjection x d n
      ((capAngularFamilyStripPath x d n hn e a ha haw L t) (1, w))).val ≠ 0 := by
  change (capBranchedProjection x d n
    (capAngularFamilyStrip x d n hn e a ha haw L (t, 1, w))).val ≠ 0
  rw [capAngularFamilyStrip_apply, capFiniteStrip_projection]
  have he (u : ℝ × ℝ) (hsq : u.1 ^ 2 + u.2 ^ 2 = a ^ 2) :
      capAngularNormalPoint x d (L w).val u ≠ 0 := by
    have hu : ‖u.1‖ ≤ a := by
      rw [Real.norm_eq_abs]
      by_contra! h
      have hpos : 0 < (|u.1| - a) * (|u.1| + a) :=
        mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos (abs_nonneg _) ha)
      nlinarith only [hpos, sq_abs u.1, hsq, sq_nonneg u.2]
    have hb := hu.trans haw
    have hpos := capAngularNormalPoint_radius_pos x d (L w).val u hb
    have hnorm := capAngularNormalPoint_norm x d (L w).val u hb
    intro hz
    rw [hz, norm_zero] at hnorm
    exact hpos.ne' hnorm.symm
  exact he _ (capOutwardSemicircle_square x d a ha haw t)

theorem pole_value
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (e : CapSlitCoverFiber x d n) (a : ℝ) (ha : 0 < a)
    (haw : a ≤ capAngularBoxWidth x d) {p : CapSurface x} (γ : Path p p) (b : Bool) :
    (capFiniteAngularSphereMap x d n hn e a ha haw γ).toFun (pole b) =
      capCoverInclusion x d n (capFiniteBodyIndex x d n e b).val := by
  let P := capAngularSlicePath x d n hn e a ha haw (capInteriorCoreCircle x d γ) 1
  cases b with
  | false =>
    have hh := pathSphereMap_suspension P ((1:unitInterval),(1:Circle))
    rw [(TauCeti.suspensionToSphere_eq_south_iff _).2 rfl,Path.target] at hh
    exact hh
  | true =>
    have hh := pathSphereMap_suspension P ((0:unitInterval),(1:Circle))
    rw [(TauCeti.suspensionToSphere_eq_north_iff _).2 rfl,Path.source] at hh
    exact hh

theorem pole_detect
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (e : CapSlitCoverFiber x d n) (a : ℝ) (ha : 0 < a)
    (haw : a ≤ capAngularBoxWidth x d) {p : CapSurface x} (γ : Path p p)
    (z : TauCeti.Sphere2)
    (hz : (capBranchedProjection x d n
      ((capFiniteAngularSphereMap x d n hn e a ha haw γ).toFun z)).val = 0) :
    ∃ b, z = pole b := by
  obtain ⟨⟨t, w⟩, rfl⟩ := TauCeti.suspensionToSphere_surjective z
  let L := capInteriorCoreCircle x d γ
  have hpos : ‖a‖ ≤ curtainRibbonWidth x d := by
    simpa [capFiniteBodyOffset] using capFiniteBodyOffset_ribbon x d a ha haw true
  have hneg : ‖-a‖ ≤ curtainRibbonWidth x d := by
    simpa [capFiniteBodyOffset] using capFiniteBodyOffset_ribbon x d a ha haw false
  have hJoin : (capBranchedProjection x d n
      ((capAngularFamilyJoinedPath x d n hn e a ha haw L t) (1, w))).val = 0 := by
    have hr := (pathSphereMap_suspension (capAngularSlicePath x d n hn e a ha haw L 1) (t,w)).trans
      ((capAngularSlicePath_apply x d n hn e a ha haw L 1 t w).trans
      (capAngularCylinderFamily_apply x d n hn e a ha haw L 1 t w))
    exact (congrArg (fun y => (capBranchedProjection x d n y).val) hr.symm).trans hz
  rw [capAngularFamilyJoinedPath, Path.trans_apply] at hJoin
  split at hJoin
  · have hclock : 2 * (t : ℝ) = 0 :=
      body_time_zero x d n hn e a hpos L _ w hJoin
    have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith only [hclock])
    exact ⟨true, (TauCeti.suspensionToSphere_eq_north_iff (t, w)).2 ht⟩
  · rw [Path.trans_apply] at hJoin
    split at hJoin
    · exact False.elim (strip_nonzero x d n hn e a ha haw L _ w hJoin)
    · rw [Path.symm_apply] at hJoin
      have hclock : 1 - (2 * (2 * (t : ℝ) - 1) - 1) = 0 :=
        body_time_zero x d n hn (capClockwiseSlitIndex x d n e) (-a) hneg L _ w hJoin
      have ht : t = 1 := Subtype.ext (by change (t : ℝ) = 1; linarith only [hclock])
      exact ⟨false, (TauCeti.suspensionToSphere_eq_south_iff (t, w)).2 ht⟩

#print axioms pole
#print axioms pole_value
#print axioms pole_detect

end Knot036.Membrane

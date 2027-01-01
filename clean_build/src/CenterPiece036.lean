import FastBound
import GP031048Tangent
import P053RetainedScalarNormal
import SurfaceSplit036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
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


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open SourceActualCapNormalCharts
open SourceActualCapInteriorModel
open SourceCapFullDiskTransition
open SourceCapFilledProjectionNeighborhood
open SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02
open Geometry.GG02.Outgoing809
open Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open Geometry.GG02.FieldTransport809
open Geometry.GG02.NormalizedFamily809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)


open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261110
open SourceOpenInclusionSmooth001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)

open SourceActualTwoCapGluing001
open SourceActualCapAttachment
open SourceOpenCollarGluing
open SourceActualIncomingUnknotCollar001
open SourceActualIncomingBallNative001
open Geometry.GG02.OriginalWeight809
open Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809
open Geometry.GG02.OutgoingFields809
open SourceActualCapInteriorMembership
open SourceCapFilledTubeDiffeomorph
open SourceCapNativeTubeDiffeomorph
open SourceCapFullModelDiffeomorph
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "Y₀" => normalized809Family x d n S hn
local notation "gp" => GP031044Record.buildGP01 x d S.completion
local notation "lift0" => PartialDiffeomorph I₄ I₄ Plane (X₀) ∞
local instance : TopologicalSpace (X₀) := Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : ChartedSpace Plane (X₀) := GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold I₄ ∞ (X₀) := by
  k036_done GP031046.actual_original_ordinary_manifold x d n S

open SourceActualIncomingUnknotCollar001
open SourceActualIncomingBallNative001
open SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001
open SourceActualIncomingMetricWindows001
open SourceOpenCollarGluing
open SourceActualCapAttachment
open SourceOpenInclusionSmooth001
open Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809
local notation "oi" => GP031045V2.incomingInclusion x d S.completion
local notation "ol" => actualTwoCapOverlap x d S.completion


def incoming_center : incomingCapBall :=
  ⟨0,show (0 : Plane) ∈ Metric.ball 0 1 from by simp⟩

theorem center_divisor : (oi) incoming_center ∈ GP031045Divisor.quotientPhysicalDivisor x d S.completion := by
  have h₀ : (0 : Axis2) ∈ GP031048.physicalIncomingDisk := by
    change (0 : Axis2) ∈ Metric.ball 0 1
    simp
  let p : GP031048.physicalIncomingDisk := ⟨0,h₀⟩
  have h : GP031048.incomingDiskToBall p = incoming_center := by
    apply Subtype.ext
    exact map_zero GP031048.physicalPlaneIn
  rw [← h]
  exact (GP031048.incomingDiskInDivisor x d S.completion p).property

theorem center_off_retained (p : capAttachmentOriginalPiece x d S.completion) :
    (oi) incoming_center ≠ rightInclusion (ol) p := by
  intro h
  have he := (collarQuotient_eq_iff (ol) (Sum.inl (Sum.inr incoming_center)) (Sum.inr p)).mp h
  have hm : (Sum.inr incoming_center) ∈ (ol).source := he.1
  rw [actualTwoCapOverlap_source] at hm
  obtain ⟨q,hq⟩ := hm
  rcases q with q|q
  · have hb : (Sum.inl (capAttachmentCapPoint x d q) : actualTwoCapPieces x d) = Sum.inr incoming_center := hq
    cases hb
  · have hx : incoming_center ∈ incomingAttachmentCapImage x d :=
      ⟨q,Sum.inr.inj hq⟩
    have ha := (incomingAttachmentCapImage_norm_iff x d _).mp hx
    change (1 : ℝ) / 2 < ‖(0 : Plane)‖ at ha
    norm_num at ha

theorem incoming_only (β : ℝ) (k : Normalized809Index x d n S)
    (u : Axis2) (hu : axisBase u ∈ ((Y₀) β k).domain)
    (ho : ((Y₀) β k).order ≠ 1)
    (hp : ((Y₀) β k).projection (axisBase u) = (oi) incoming_center) :
    ∃ q : incomingCapBall, k = Sum.inr (Sum.inl q) ∧ u = 0 := by
  rcases k with ⟨e|p,h⟩ | (q | (⟨p,b⟩ | r))
  · exact False.elim (ho rfl)
  · let q : Outgoing809.actual962FullPiece x d n := ⟨.inr p,h⟩
    let t := OriginalWeight809.actual950OutgoingWeight x d n hn q
      (OriginalWeight809.outgoing809SignData x d n S hn q).center
    let v := (retained950NativeGauge t).symm (axisBase u)
    let c := Outgoing809.actual962PiecePoint x d n q (Outgoing809.actual962Chart x d n hn q v)
    have he := (collarQuotient_eq_iff (ol) (Sum.inl (Sum.inl c))
      (Sum.inl (Sum.inr incoming_center))).mp hp
    have hb : (Sum.inl c : actualTwoCapPieces x d) = Sum.inr incoming_center := he
    cases hb
  · refine ⟨q,rfl,?_⟩
    let z := incoming863InverseChart q (axisBase u)
    have h₀ : incomingNativeBallMap n z = incoming_center :=
      (GP031045V2.incomingInclusion_open x d S.completion).injective hp
    have he : z.val = axisBase u :=
      (openInclusionPartialDiffeomorph I₄ incomingCapBall q).toPartialEquiv.right_inv hu
    have hz : incomingNativeCover n z.val = 0 := congrArg Subtype.val h₀
    have hN := incomingNativeCover_norm n z.val
    rw [hz,he,axisBase_norm,norm_zero] at hN
    exact norm_eq_zero.mp hN.symm
  · let t := Geometry.GG02.Reentry984.retained984Weight x d n S p b.val
    let v := (retained950NativeGauge t).symm (axisBase u)
    have hv : v ∈ retained949Domain x d n S p := hu.1
    change retained949Projection x d n S p b v = _ at hp
    rw [retained949Projection,Registry809.native949Extend,dite_eq_left hv] at hp
    exact False.elim (center_off_retained x d n S
      ⟨uniformizingMap S.completion n (S.atlas.charts p).chart v,hv.2⟩ hp.symm)
  · exact False.elim (ho rfl)
#print axioms incoming_center
#print axioms center_divisor
#print axioms center_off_retained
#print axioms incoming_only
end Knot036.Chart
end

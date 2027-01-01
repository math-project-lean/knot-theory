import FrameTransfer
import WeightedMass
import MetricSymbol
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9600
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
  SourceCapBranchedCarrier SourceCapFilledHausdorff SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
  SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG41Original Geometry.GG41Product Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry P043RotationPhysicalCutoff

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "gc" => gC x d n S hn anchor w.B
local notation "gz" side:arg => gCylinder x d n S hn anchor w.B side

section Incoming
local notation "iπ" => P043PhysicalCylinderProjection.Incoming.projection n
local notation "iF" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "ig" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "iCS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S


theorem incoming_g_match : letI := iCS
    ∀ p ∈ (iF).source, (gz false) ((iπ) p) = (ig) ((iF) p) := by
  letI := iCS
  intro p hp
  have ht : p.2 < 2+w.B.gamma := by
    simpa only [P043RotationIncomingCylinderPosting.toCap_source,mem_setOf_eq] using hp
  have hCyl := incoming_g_physical x d n S hn anchor w.B p
  have hCap := P043CoreCapCylinderTransitionBand.Incoming.g_match x d n S hn anchor w.B p ht
  k036_done hCyl.symm.trans hCap

theorem incoming_gc_match (q : incomingCapBall) :
    (gc) ((Inc) (incomingNativeBallMap n q)) = (ig) (capPoint x d q) := by
  k036_done (P043RotationIncomingCapCutoff.g_cap x d n S hn anchor w.B q).symm

end Incoming

section Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn

local notation "oπ" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "oF" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor w.B hS
local notation "og" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "oCS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "Out" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "qphys" => outgoingNativeInteriorToPhysical x d n


theorem outgoing_g_match : letI := oCS
    ∀ p ∈ (oF).source, (gz true) ((oπ) p) = (og) ((oF) p) := by
  letI := oCS
  intro p hp
  have ht : p.2 < 2+w.B.gamma := by
    simpa only [P043RotationOutgoingCylinderPosting.toCap_source,mem_setOf_eq] using hp
  have hCyl := outgoing_g_physical x d n S hn anchor w.B p
  have hCap := P043CoreCapCylinderTransitionBand.Outgoing.g_match x d n S hn anchor w.B hS p ht
  k036_done hCyl.symm.trans hCap

theorem outgoing_gc_match (q : nativeAuxCapInterior x d n) :
    (gc) ((Out) ((qphys) q)) = (og) ((L) q) := by
  k036_done (P043RotationOutgoingCapCutoff.g_cap x d n S hn anchor w.B hS q).symm

end Outgoing

#print axioms incoming_g_match
#print axioms outgoing_g_match
#print axioms incoming_gc_match
#print axioms outgoing_gc_match


end Knot036.Neck
end

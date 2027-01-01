import P053E29OriginalPhysicalCylinderProjection
import GG40ActualOutgoingSignedPhysicalMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function Topology MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualBandMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceOpenCollarGluing SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingBallNative001
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41IncomingMeasure
open Geometry.GG41CollarMeasure Geometry.GG41OutgoingPhysicalMeasure
open P037IncomingAuxiliary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩

theorem incomingPhysicalBoundary_finite :
    IsFiniteMeasure (incomingPhysicalBoundaryMeasure x d S hS hn) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  unfold incomingPhysicalBoundaryMeasure normalizedCoverMeasure
  exact (Measure.map (incomingNativeSphereMap n) (incomingBoundaryMeasure x d S hS hn)).smul_finite
    (by simp [ENNReal.inv_ne_top,hn.ne'])

theorem outgoingPhysicalBoundary_finite :
    IsFiniteMeasure (outgoingPhysicalBoundaryMeasure x d n S hn anchor B) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  unfold outgoingPhysicalBoundaryMeasure normalizedCoverMeasure
  exact (Measure.map (outgoingBoundaryPhysicalProjection x d n)
    (sameOutgoingBoundaryMeasure x d n S hn anchor B)).smul_finite
    (by simp [ENNReal.inv_ne_top,hn.ne'])

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualBandMeasure

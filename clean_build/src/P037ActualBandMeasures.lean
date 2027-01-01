import P053N12OriginalPhysicalBoundaryFinite

import P037BandMeasureRestriction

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
open P037BandMeasure P037BandPoints P037WindowMeasure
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

theorem incoming_native_band :
    (P037IncomingMeasure.nativeMeasure x d n hn S hS).restrict
      (IncomingCapBand x d n hn S anchor B) =
    Measure.map (incomingCapPoint x d n hn S anchor B)
      (bandMeasure (incomingBoundaryMeasure x d S hS hn) B.gamma) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  exact restrict_subchart (P037IncomingMeasure.signedParameter x d n hn S anchor B)
    (negativeBand B.gamma B.gamma_pos) _ _ _
    (P037IncomingMeasure.signedParameter_openEmbedding x d n hn S anchor B).measurableEmbedding
    (negativeBand_measurable B.gamma B.gamma_pos)
    (negativeBand_range_measurable B.gamma B.gamma_pos)
    (P037IncomingMeasure.nativeMeasure_signed_product x d n hn S anchor B hS)
    (negativeBand_map _ B.gamma B.gamma_pos)

theorem incoming_physical_band :
    (P037IncomingMeasure.physicalMeasure x d n hn S hS).restrict
      (IncomingCapBand x d n hn S anchor B) =
    Measure.map (incomingCapPoint x d n hn S anchor B)
      (bandMeasure (incomingPhysicalBoundaryMeasure x d S hS hn) B.gamma) := by
  letI := incomingPhysicalBoundary_finite x d n hn S hS
  have hfull := P037IncomingMeasure.physicalMeasure_signed_product x d n hn S anchor B hS
  rw [← P037IncomingMeasure.signedClock_product] at hfull
  exact restrict_subchart (P037IncomingMeasure.signedParameter x d n hn S anchor B)
    (negativeBand B.gamma B.gamma_pos) _ _ _
    (P037IncomingMeasure.signedParameter_openEmbedding x d n hn S anchor B).measurableEmbedding
    (negativeBand_measurable B.gamma B.gamma_pos)
    (negativeBand_range_measurable B.gamma B.gamma_pos) hfull
    (negativeBand_map _ B.gamma B.gamma_pos)

theorem outgoingSignedParameter_openEmbedding :
    IsOpenEmbedding (actualGG40SignedWindowParameter x d n hn S anchor B) := by
  apply (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).comp
  apply IsOpenEmbedding.of_comp (fun q : OutgoingBoundary x d n × Ioo (-B.gamma) B.gamma =>
    (q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property.1⟩) :
      OutgoingBoundary x d n × Ioo (-B.gamma) B.gamma → OriginalOutgoingNativeTail x d n)
    (IsOpenEmbedding.id.prodMap (outwardClockDomain x d).isOpen.isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal

theorem outgoingSignedParameter_range :
    range (actualGG40SignedWindowParameter x d n hn S anchor B) =
      actualGG40SignedCorridor x d n hn S anchor B := by
  unfold actualGG40SignedCorridor
  ext a
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨(q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property.1⟩),
      q.2.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(q.1,⟨q.2.val,hq⟩),?_⟩
    apply congrArg (rightInclusion (outgoingActualNativeOverlap x d n hn))
    exact Prod.ext rfl (Subtype.ext rfl)

include hS in
theorem outgoing_native_band :
    (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict
      (OutgoingCapBand x d n hn S anchor B) =
    Measure.map (outgoingCapPoint x d n hn S anchor B)
      (bandMeasure (sameOutgoingBoundaryMeasure x d n S hn anchor B) B.gamma) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  have hfull := actualGG40NativeSeamMeasure_signed_product x d n hn S anchor B hS
  rw [← outgoingSignedParameter_range x d n hn S anchor B] at hfull
  exact restrict_subchart (actualGG40SignedWindowParameter x d n hn S anchor B)
    (negativeBand B.gamma B.gamma_pos) _ _ _
    (outgoingSignedParameter_openEmbedding x d n hn S anchor B).measurableEmbedding
    (negativeBand_measurable B.gamma B.gamma_pos)
    (negativeBand_range_measurable B.gamma B.gamma_pos) hfull
    (negativeBand_map _ B.gamma B.gamma_pos)

def outgoingPhysicalCapPoint (p : UnitS3 × BandOffset B.gamma) :
    ActualOutgoingAuxiliaryPhysicalCap x d :=
  actualGG40PhysicalSignedParameter x d n hn S anchor B (negativeBand B.gamma B.gamma_pos p)

include hS in
theorem outgoing_physical_band :
    (actualGG40PhysicalSeamMeasure x d n hn S anchor B).restrict
      (range (outgoingPhysicalCapPoint x d n hn S anchor B)) =
    Measure.map (outgoingPhysicalCapPoint x d n hn S anchor B)
      (bandMeasure (outgoingPhysicalBoundaryMeasure x d n S hn anchor B) B.gamma) := by
  letI := outgoingPhysicalBoundary_finite x d n hn S anchor B
  have hfull := actualGG40PhysicalSeamMeasure_signed_product x d n hn S anchor B hS
  change _ = Measure.map _ ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod
    (P037IncomingMeasure.signedClockLebesgue B.gamma)) at hfull
  rw [← P037IncomingMeasure.signedClock_product] at hfull
  exact restrict_subchart (actualGG40PhysicalSignedParameter x d n hn S anchor B)
    (negativeBand B.gamma B.gamma_pos) _ _ _
    (actualGG40PhysicalSignedParameter_openEmbedding x d n hn S anchor B).measurableEmbedding
    (negativeBand_measurable B.gamma B.gamma_pos)
    (negativeBand_range_measurable B.gamma B.gamma_pos) hfull
    (negativeBand_map _ B.gamma B.gamma_pos)

#print axioms incoming_native_band
#print axioms incoming_physical_band
#print axioms outgoing_native_band
#print axioms outgoing_physical_band
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualBandMeasure

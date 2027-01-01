import P053OriginalCapTopology

import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Compactness.LocallyCompact

/-! Local finiteness and sigma-finiteness of the literal outgoing native
and normalized physical cap measures. Compact sublevels of the actual
height supply an exhaustion; no globally finite measure is asserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function Topology Filter MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingMeasure
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceOpenCollarGluing SourceCapBranchedTopology
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01 Geometry.GG41Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The actual physical quotient is locally compact through its original
open ball/product postings, including the true seam. -/
theorem outgoingPhysical_weaklyLocallyCompact :
    WeaklyLocallyCompactSpace (ActualOutgoingAuxiliaryPhysicalCap x d) where
  exists_compact_mem_nhds z := by
    letI : LocallyCompactSpace (capAttachmentBall x d) :=
      (capAttachmentBall x d).isOpen.locallyCompactSpace
    letI : LocallyCompactSpace (outwardClockDomain x d) :=
      (outwardClockDomain x d).isOpen.locallyCompactSpace
    obtain ⟨q, rfl⟩ := collarQuotient_surjective (outgoingAuxiliaryOverlap x d) z
    rcases q with a | t
    · obtain ⟨K, hK, ha⟩ := exists_compact_mem_nhds a
      have hL := leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)
      exact ⟨leftInclusion (outgoingAuxiliaryOverlap x d) '' K,
        hK.image hL.continuous, hL.isOpenMap.image_mem_nhds ha⟩
    · obtain ⟨K, hK, ht⟩ := exists_compact_mem_nhds t
      have hR := rightInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)
      exact ⟨rightInclusion (outgoingAuxiliaryOverlap x d) '' K,
        hK.image hR.continuous, hR.isOpenMap.image_mem_nhds ht⟩

theorem outgoingPhysical_locallyCompact :
    LocallyCompactSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := by
  letI := outgoingAuxiliary_hausdorff x d
  letI := outgoingPhysical_weaklyLocallyCompact x d
  infer_instance

theorem outgoingPhysical_sigmaCompact :
    SigmaCompactSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := by
  letI := outgoingPhysical_locallyCompact x d
  letI := outgoingAuxiliary_secondCountable x d
  infer_instance

universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩

theorem outgoingNativeMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts (actualGG40NativeSeamMeasure x d n hn S anchor B) :=
  ⟨fun K hK => actualGG40NativeSeamMeasure_compact_finite x d n hn S anchor B K hK⟩

theorem outgoingNativeMeasure_locallyFinite :
    IsLocallyFiniteMeasure (actualGG40NativeSeamMeasure x d n hn S anchor B) := by
  letI := outgoingNative_weaklyLocallyCompact x d n hn
  letI := outgoingNativeMeasure_finiteOnCompacts x d n hn S anchor B
  infer_instance

theorem outgoingNativeMeasure_sigmaFinite :
    SigmaFinite (actualGG40NativeSeamMeasure x d n hn S anchor B) := by
  letI := outgoingNative_sigmaCompact x d n hn
  letI := outgoingNativeMeasure_finiteOnCompacts x d n hn S anchor B
  infer_instance

theorem outgoingPhysicalMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts (actualGG40PhysicalSeamMeasure x d n hn S anchor B) :=
  ⟨fun K hK => actualGG40PhysicalSeamMeasure_compact_finite x d n hn S anchor B K hK⟩

theorem outgoingPhysicalMeasure_locallyFinite :
    IsLocallyFiniteMeasure (actualGG40PhysicalSeamMeasure x d n hn S anchor B) := by
  letI := outgoingPhysical_weaklyLocallyCompact x d
  letI := outgoingPhysicalMeasure_finiteOnCompacts x d n hn S anchor B
  infer_instance

theorem outgoingPhysicalMeasure_sigmaFinite :
    SigmaFinite (actualGG40PhysicalSeamMeasure x d n hn S anchor B) := by
  letI := outgoingPhysical_sigmaCompact x d
  letI := outgoingPhysicalMeasure_finiteOnCompacts x d n hn S anchor B
  infer_instance

#print axioms outgoingNative_locallyCompact
#print axioms outgoingNative_sigmaCompact
#print axioms outgoingPhysical_locallyCompact
#print axioms outgoingNativeMeasure_locallyFinite
#print axioms outgoingNativeMeasure_sigmaFinite
#print axioms outgoingPhysicalMeasure_locallyFinite
#print axioms outgoingPhysicalMeasure_sigmaFinite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingMeasure

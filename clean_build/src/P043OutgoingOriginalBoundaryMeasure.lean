import P043OutgoingSameBSeamGeometry
import P043OriginalCollarSliceMeasure
import P043OutgoingCollarSliceMeasure
import P043MeasureSliceComposition
import P043ProductMeasureCancellation

/-! Identification of the SAME B's outgoing physical boundary measure
with the original patched-cone boundary measure. The seam is proved for
this B by its stored matched neighborhood, never supplied as a premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingOriginalBoundaryMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open P043OutgoingSameBSeamGeometry P043MeasureSliceComposition P043CollarMeasurePullbackTools
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance (epsilon : ℝ) :
    MeasurableSpace (retainedOriginalOpen x d S.completion epsilon) := borel _
local instance (epsilon : ℝ) :
    BorelSpace (retainedOriginalOpen x d S.completion epsilon) := ⟨rfl⟩

theorem cap_pullback (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d)
    (nu : Measure KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4) :
    Measure.comap (compactPoint x d n S epsilon hsmall)
        (actualOutgoingMeasureOnX x d S.completion nu)=
      Measure.comap (outgoingPhysicalProductCap x d epsilon hsmall) nu := by
  change Measure.comap (capInclusion x d n S ∘ capPoint x d epsilon hsmall)
    (Measure.map (capInclusion x d n S)
      (Measure.comap (outgoingAttachmentClosedPoint x d) nu))=_
  exact comap_comp_map_comap _ _ _
    (capInclusion_isOpenEmbedding x d n S).measurableEmbedding
    (capPoint_isOpenEmbedding x d epsilon hsmall).measurableEmbedding
    (outgoingAttachmentClosedPoint_isOpenEmbedding x d).measurableEmbedding nu

theorem retained_pullback (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    Measure.comap (compactPoint x d n S epsilon hsmall)
        (actualRetainedOriginalMeasureOnX x d S epsilon)=
      Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S true epsilon)
        (KnotHolonomy.P002I02.originalFullMeasure S) := by
  have hm :
      KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001.originalAmbientPhysicalMeasure S=
        KnotHolonomy.P002I02.originalFullMeasure S := rfl
  rw [compact_square]
  change Measure.comap
    (retainedOriginalInclusion x d S.completion epsilon ∘ retainedPoint x d n S epsilon hsmall)
    (Measure.map (retainedOriginalInclusion x d S.completion epsilon)
      (Measure.comap (retainedOriginalAmbientPoint x d S.completion epsilon)
        (KnotHolonomy.P002I02.originalFullMeasure S)))=_
  exact comap_comp_map_comap _ _ _
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion epsilon).measurableEmbedding
    (retainedPoint_isOpenEmbedding x d n S epsilon hsmall).measurableEmbedding
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion epsilon).measurableEmbedding _

variable (hS : S.GeometryConditions) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
include hS

theorem boundary_eq : outgoingPhysicalBoundaryMeasure x d n S hn anchor B=
    P043OriginalCollarSliceMeasure.physicalBoundaryMeasure
      (ASDGeometry.endKnot (K:=d.representative) true) (n:ℝ) := by
  obtain ⟨epsilon,hepsilon,hsmall,hseams⟩ :=
    P043SameBOriginalMeasureSeam.exists_original_seams x d n S hS hn anchor B
  have hw : epsilon≤capAttachmentWidth x d := hsmall.trans B.gamma_lt_width.le
  have hc := comap_of_restrict_eq
    (compactPoint x d n S epsilon hw)
    (compactPoint_isOpenEmbedding x d n S epsilon hw).measurableEmbedding
    (actualOutgoingMeasureOnX x d S.completion B.nu)
    (actualRetainedOriginalMeasureOnX x d S epsilon)
    (range (retainedOriginalInclusion x d S.completion epsilon))
    (actualMeasureOutgoing x d S.completion)
    (compact_range_retained x d n S epsilon hw)
    (compact_range_outgoing x d n S epsilon hw)
    (hseams epsilon hepsilon le_rfl).1
  have hphysical := (cap_pullback x d n S epsilon hw B.nu).symm.trans
    (hc.trans (retained_pullback x d n S epsilon hw))
  have hprod := (P043OutgoingCollarSliceMeasure.slice_pullback
    x d n S hn anchor B hS epsilon hsmall).symm.trans
    (hphysical.trans (P043OriginalCollarSliceMeasure.physical_pullback S hS anchor true epsilon))
  letI := outgoingAcceptedRawTimeMeasure_finite epsilon
  apply P043ProductMeasureCancellation.boundary_factor _ _
    (outgoingAcceptedRawTimeMeasure epsilon) univ _ _ hprod
  · rw [P043OriginalCollarSliceTime.raw_time_mass]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hepsilon)
  · rw [P043OriginalCollarSliceTime.raw_time_mass]
    exact ENNReal.ofReal_ne_top

#print axioms cap_pullback
#print axioms retained_pullback
#print axioms boundary_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingOriginalBoundaryMeasure

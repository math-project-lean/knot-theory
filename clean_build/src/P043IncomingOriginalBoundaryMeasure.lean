import P043IncomingSameBSeamGeometry
import P043OriginalCollarSliceMeasure
import P043MeasureSliceComposition
import P043ProductMeasureCancellation

/-! The original incoming boundary factor is identified from the same
actual compact/retained seam and a finite positive literal time slice. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingOriginalBoundaryMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure Geometry.GG41CollarMeasure
open P043IncomingSameBSeamGeometry P043MeasureSliceComposition P043CollarMeasurePullbackTools
open P043IncomingCollarSliceMeasure
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance (epsilon : ℝ) :
    MeasurableSpace (retainedOriginalOpen x d S.completion epsilon) := borel _
local instance (epsilon : ℝ) :
    BorelSpace (retainedOriginalOpen x d S.completion epsilon) := ⟨rfl⟩

theorem cap_pullback (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d)
    (nu : Measure incomingCapBall) :
    Measure.comap (compactPoint x d n S epsilon hsmall)
        (actualIncomingMeasureOnX x d S.completion nu)=
      Measure.comap (capPoint x d epsilon hsmall) nu := by
  change Measure.comap (capInclusion x d n S ∘ capPoint x d epsilon hsmall)
    (Measure.map (capInclusion x d n S) nu)=_
  exact comap_comp_map _ _
    (capInclusion_isOpenEmbedding x d n S).measurableEmbedding
    (capPoint_isOpenEmbedding x d epsilon hsmall).measurableEmbedding nu

theorem retained_pullback (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    Measure.comap (compactPoint x d n S epsilon hsmall)
        (actualRetainedOriginalMeasureOnX x d S epsilon)=
      Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S false epsilon)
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
include B

theorem boundary_eq : incomingPhysicalBoundaryMeasure x d S hS hn=
    P043OriginalCollarSliceMeasure.physicalBoundaryMeasure
      (ASDGeometry.endKnot (K:=d.representative) false) (n:ℝ) := by
  obtain ⟨epsilon,hepsilon,hsmall,hseams⟩ :=
    P043SameBOriginalMeasureSeam.exists_original_seams x d n S hS hn anchor B
  have hw : epsilon≤capAttachmentWidth x d := hsmall.trans B.gamma_lt_width.le
  have hc := comap_of_restrict_eq
    (compactPoint x d n S epsilon hw)
    (compactPoint_isOpenEmbedding x d n S epsilon hw).measurableEmbedding
    (actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn))
    (actualRetainedOriginalMeasureOnX x d S epsilon)
    (range (retainedOriginalInclusion x d S.completion epsilon))
    (actualMeasureIncoming x d S.completion)
    (compact_range_retained x d n S epsilon hw)
    (compact_range_incoming x d n S epsilon hw)
    (hseams epsilon hepsilon le_rfl).2
  have hphysical := (cap_pullback x d n S epsilon hw
    (incomingActualPhysicalMeasure x d S hn)).symm.trans
    (hc.trans (retained_pullback x d n S epsilon hw))
  have hprod := (P043IncomingCollarSliceMeasure.slice_pullback
    x d n S hS hn epsilon hw (hsmall.trans B.gamma_le_incoming)).symm.trans
    (hphysical.trans (P043OriginalCollarSliceMeasure.physical_pullback S hS anchor false epsilon))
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
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingOriginalBoundaryMeasure

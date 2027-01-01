import P043OriginalCollarSliceGeometry
import P043IncomingCollarSliceMeasure
import P043SameBOriginalMeasureSeam
import GG39bOriginalSeamReadback

/-! The unchanged incoming physical slice in the original compact and
retained charts, including the full boundary. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingSameBSeamGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open P043OutgoingCollarSliceGeometry P043IncomingCollarSliceMeasure
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

def capInclusion : incomingCapBall → ActualTwoCapAttachment x d S.completion :=
  leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inr

def parameter (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    UnitS3×outgoingSmallTime epsilon → UnitS3×capAttachmentTimeOpen x d :=
  Prod.map id (timeInclusion hsmall)

def compactPoint (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    UnitS3×outgoingSmallTime epsilon → ActualTwoCapAttachment x d S.completion :=
  capInclusion x d n S ∘ capPoint x d epsilon hsmall

def retainedPoint (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d)
    (p : UnitS3×outgoingSmallTime epsilon) :
    retainedOriginalOpen x d S.completion epsilon :=
  ⟨incomingAttachmentOriginalPoint x d S.completion (parameter x d epsilon hsmall p),
    (incoming_parameter_mem_retained_iff x d S.completion epsilon
      (parameter x d epsilon hsmall p)).mpr p.2.property.2⟩

theorem capInclusion_isOpenEmbedding : IsOpenEmbedding (capInclusion x d n S) :=
  (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).comp
    IsOpenEmbedding.inr

theorem compactPoint_isOpenEmbedding (epsilon : ℝ)
    (hsmall : epsilon≤capAttachmentWidth x d) :
    IsOpenEmbedding (compactPoint x d n S epsilon hsmall) :=
  (capInclusion_isOpenEmbedding x d n S).comp (capPoint_isOpenEmbedding x d epsilon hsmall)

theorem physical_square (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    retainedOriginalAmbientPoint x d S.completion epsilon ∘ retainedPoint x d n S epsilon hsmall=
      P043OriginalCollarSliceGeometry.physicalPoint S false epsilon := rfl

theorem retainedPoint_isOpenEmbedding (epsilon : ℝ)
    (hsmall : epsilon≤capAttachmentWidth x d) :
    IsOpenEmbedding (retainedPoint x d n S epsilon hsmall) := by
  apply IsOpenEmbedding.of_comp _
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion epsilon)
  rw [physical_square]
  exact P043OriginalCollarSliceGeometry.physicalPoint_isOpenEmbedding S false epsilon

theorem compact_square (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    compactPoint x d n S epsilon hsmall=
      retainedOriginalInclusion x d S.completion epsilon ∘ retainedPoint x d n S epsilon hsmall := by
  funext p
  exact GG39bOriginalSeam.seam_exact x d n S (.inr (parameter x d epsilon hsmall p))

theorem compact_range_retained (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    range (compactPoint x d n S epsilon hsmall)⊆
      range (retainedOriginalInclusion x d S.completion epsilon) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨retainedPoint x d n S epsilon hsmall p,
    (congrFun (compact_square x d n S epsilon hsmall) p).symm⟩

theorem compact_range_incoming (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    range (compactPoint x d n S epsilon hsmall)⊆actualMeasureIncoming x d S.completion := by
  rintro _ ⟨p,rfl⟩
  exact ⟨capPoint x d epsilon hsmall p,rfl⟩

#print axioms compact_square
#print axioms physical_square
#print axioms compact_range_incoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingSameBSeamGeometry

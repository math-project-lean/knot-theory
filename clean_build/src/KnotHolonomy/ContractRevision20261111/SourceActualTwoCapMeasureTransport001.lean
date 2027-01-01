import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMeasurePartition
import KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001
import Mathlib.MeasureTheory.Measure.Comap

/-!
Literal measure transports into the SAME full two-cap X.  Pullbacks use
measurable open embeddings and never choose an inverse anchor.  The original
piece is the actual zero extension of S.measure restricted by its original
time cut.  Pairwise physical seam identities are supplied in the next caller.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
open Set Function Filter Topology MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open SourceActualTwoCapMeasurePartition
open SourceActualOriginalNormalFiniteMeasure001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeAmbientMetricVolume

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩

def outgoingAttachmentClosedPoint (p : capAttachmentBall x d) : ClosedBall4 :=
  ⟨p.val, Metric.ball_subset_closedBall p.property⟩

theorem outgoingAttachmentClosedPoint_isOpenEmbedding :
    IsOpenEmbedding (outgoingAttachmentClosedPoint x d) := by
  let U : TopologicalSpace.Opens ClosedBall4 :=
    ⟨{y | y.val ∈ Metric.ball (0 : E4) 1}, Metric.isOpen_ball.preimage continuous_subtype_val⟩
  let e : capAttachmentBall x d ≃ₜ U :=
    { toFun := fun p => ⟨outgoingAttachmentClosedPoint x d p, p.property⟩
      invFun := fun p => ⟨p.val.val, p.property⟩
      left_inv := fun p => Subtype.ext rfl
      right_inv := fun p => Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact U.isOpen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

def outgoingAttachmentMeasure (nu : Measure ClosedBall4) : Measure (capAttachmentBall x d) :=
  Measure.comap (outgoingAttachmentClosedPoint x d) nu

theorem outgoingAttachmentMeasure_apply (nu : Measure ClosedBall4)
    (A : Set (capAttachmentBall x d)) :
    outgoingAttachmentMeasure x d nu A = nu (outgoingAttachmentClosedPoint x d '' A) :=
  (outgoingAttachmentClosedPoint_isOpenEmbedding x d).measurableEmbedding.comap_apply nu A

theorem outgoingAttachmentMeasure_finite (nu : Measure ClosedBall4) [IsFiniteMeasure nu] :
    IsFiniteMeasure (outgoingAttachmentMeasure x d nu) := by
  constructor
  rw [outgoingAttachmentMeasure_apply]
  exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top nu univ)

variable (G : Completion.Geometry d.disk)

local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (capAttachmentOriginalPiece x d G) := borel _
local instance : BorelSpace (capAttachmentOriginalPiece x d G) := ⟨rfl⟩
local instance (gamma : ℝ) : MeasurableSpace (retainedOriginalOpen x d G gamma) := borel _
local instance (gamma : ℝ) : BorelSpace (retainedOriginalOpen x d G gamma) := ⟨rfl⟩

def retainedOriginalAmbientPoint (gamma : ℝ) (p : retainedOriginalOpen x d G gamma) :
    Completion.Ambient d.disk := p.val.val

theorem retainedOriginalAmbientPoint_isOpenEmbedding (gamma : ℝ) :
    IsOpenEmbedding (retainedOriginalAmbientPoint x d G gamma) :=
  (capAttachmentOriginalPiece x d G).isOpen.isOpenEmbedding_subtypeVal.comp
    (retainedOriginalOpen x d G gamma).isOpen.isOpenEmbedding_subtypeVal

def actualOutgoingMeasureOnX (nu : Measure ClosedBall4) : Measure (ActualTwoCapAttachment x d G) :=
  Measure.map (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl)
    (outgoingAttachmentMeasure x d nu)

def actualIncomingMeasureOnX (nu : Measure incomingCapBall) : Measure (ActualTwoCapAttachment x d G) :=
  Measure.map (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr) nu

theorem actualOutgoingMeasureOnX_apply (nu : Measure ClosedBall4)
    (A : Set (ActualTwoCapAttachment x d G)) :
    actualOutgoingMeasureOnX x d G nu A =
      nu (outgoingAttachmentClosedPoint x d ''
        ((leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl) ⁻¹' A)) := by
  rw [actualOutgoingMeasureOnX,
    ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp
      IsOpenEmbedding.inl).measurableEmbedding.map_apply,
    outgoingAttachmentMeasure_apply]

theorem actualIncomingMeasureOnX_apply (nu : Measure incomingCapBall)
    (A : Set (ActualTwoCapAttachment x d G)) :
    actualIncomingMeasureOnX x d G nu A =
      nu ((leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr) ⁻¹' A) :=
  ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp
    IsOpenEmbedding.inr).measurableEmbedding.map_apply nu A

theorem actualOutgoingMeasureOnX_finite (nu : Measure ClosedBall4) [IsFiniteMeasure nu] :
    IsFiniteMeasure (actualOutgoingMeasureOnX x d G nu) := by
  letI := outgoingAttachmentMeasure_finite x d nu
  exact Measure.isFiniteMeasure_map (outgoingAttachmentMeasure x d nu)
    (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl)

theorem actualIncomingMeasureOnX_finite (nu : Measure incomingCapBall) [IsFiniteMeasure nu] :
    IsFiniteMeasure (actualIncomingMeasureOnX x d G nu) := by
  exact Measure.isFiniteMeasure_map nu (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr)

universe u
variable {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)

def retainedOriginalPhysicalMeasure (gamma : ℝ) : Measure (retainedOriginalOpen x d S.completion gamma) :=
  Measure.comap (retainedOriginalAmbientPoint x d S.completion gamma)
    (originalAmbientPhysicalMeasure S)

def actualRetainedOriginalMeasureOnX (gamma : ℝ) : Measure (ActualTwoCapAttachment x d S.completion) :=
  Measure.map (retainedOriginalInclusion x d S.completion gamma)
    (retainedOriginalPhysicalMeasure x d S gamma)

theorem retainedOriginalPhysicalMeasure_apply (gamma : ℝ)
    (A : Set (retainedOriginalOpen x d S.completion gamma)) :
    retainedOriginalPhysicalMeasure x d S gamma A =
      originalAmbientPhysicalMeasure S (retainedOriginalAmbientPoint x d S.completion gamma '' A) :=
  (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion gamma).measurableEmbedding.comap_apply _ A

theorem actualRetainedOriginalMeasureOnX_apply (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d S.completion)) :
    actualRetainedOriginalMeasureOnX x d S gamma A =
      originalAmbientPhysicalMeasure S (retainedOriginalAmbientPoint x d S.completion gamma ''
        (retainedOriginalInclusion x d S.completion gamma ⁻¹' A)) := by
  rw [actualRetainedOriginalMeasureOnX,
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion gamma).measurableEmbedding.map_apply,
    retainedOriginalPhysicalMeasure_apply]

theorem retainedOriginalPhysicalMeasure_finite (hS : S.GeometryConditions) (gamma : ℝ) :
    IsFiniteMeasure (retainedOriginalPhysicalMeasure x d S gamma) := by
  constructor
  rw [retainedOriginalPhysicalMeasure_apply]
  have hsub : retainedOriginalAmbientPoint x d S.completion gamma ''
      (univ : Set (retainedOriginalOpen x d S.completion gamma)) ⊆
      {q : Completion.Ambient d.disk | actualAttachedTime d.disk q ≤ max 0 (2 + gamma)} := by
    rintro q ⟨p, _, rfl⟩
    have hp := p.property
    change actualAttachedTime d.disk p.val.val < 2 + gamma at hp
    change actualAttachedTime d.disk p.val.val ≤ max 0 (2 + gamma)
    exact (le_of_lt hp).trans (le_max_right 0 (2 + gamma))
  exact (measure_mono hsub).trans_lt
    (originalAmbientPhysicalMeasure_compact_lt_top S hS _
      (SourceActualCompletionCompactSublevel001.actualAttachedTime_sublevel_isCompact
        d.disk (max 0 (2 + gamma)) (le_max_left 0 (2 + gamma))))

theorem actualRetainedOriginalMeasureOnX_finite (hS : S.GeometryConditions) (gamma : ℝ) :
    IsFiniteMeasure (actualRetainedOriginalMeasureOnX x d S gamma) := by
  letI := retainedOriginalPhysicalMeasure_finite x d S hS gamma
  exact Measure.isFiniteMeasure_map (retainedOriginalPhysicalMeasure x d S gamma)
    (retainedOriginalInclusion x d S.completion gamma)

#print axioms actualOutgoingMeasureOnX_apply
#print axioms actualIncomingMeasureOnX_apply
#print axioms actualRetainedOriginalMeasureOnX_apply
#print axioms retainedOriginalPhysicalMeasure_finite
end KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001

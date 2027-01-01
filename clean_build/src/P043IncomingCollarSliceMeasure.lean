import P015IncomingPhysicalCollarMeasure
import P037ActualBandMeasures
import P043OutgoingCollarSliceGeometry
import P043CollarMeasurePullbackTools

/-! The original incoming cap measure on a literal smaller physical slice.
The old whole-parameter measure is only restricted by its old raw clock. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingCollarSliceMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingMetricWindows001 SourceActualIncomingPhysicalMeasure001
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open Geometry.GG41IncomingCollarGlobal Geometry.GG41IncomingPhysicalMeasure
open Geometry.GG41CollarMeasure Geometry.GG41
open P043OutgoingCollarSliceGeometry P043CollarMeasurePullbackTools
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩

def capPoint (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    UnitS3×outgoingSmallTime epsilon → incomingCapBall :=
  incomingAttachmentCapPoint x d ∘ Prod.map id (timeInclusion hsmall)

theorem capPoint_isOpenEmbedding (epsilon : ℝ)
    (hsmall : epsilon≤capAttachmentWidth x d) :
    IsOpenEmbedding (capPoint x d epsilon hsmall) :=
  (incomingAttachmentCapPoint_isOpenEmbedding x d).comp
    (IsOpenEmbedding.id.prodMap (timeInclusion_isOpenEmbedding hsmall))

theorem time_map (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    Measure.map (timeInclusion hsmall) (outgoingAcceptedRawTimeMeasure epsilon)=
      incomingRawTimeMeasure x d epsilon := by
  have he := (timeInclusion_isOpenEmbedding hsmall).measurableEmbedding
  have hb := MeasurableEmbedding.subtype_coe (capAttachmentTimeOpen x d).isOpen.measurableSet
  have hr : range (timeInclusion hsmall)=
      (Subtype.val : capAttachmentTimeOpen x d → ℝ)⁻¹' Ioo 0 epsilon := by
    ext t
    constructor
    · rintro ⟨s,rfl⟩
      exact s.property
    · intro ht
      exact ⟨⟨t.val,ht⟩,Subtype.ext rfl⟩
  calc
    _ = Measure.map (timeInclusion hsmall)
        (Measure.comap (timeInclusion hsmall)
          (outgoingAcceptedRawTimeMeasure (capAttachmentWidth x d))) := by
      rw [timeInclusion_comap]
    _ = (outgoingAcceptedRawTimeMeasure (capAttachmentWidth x d)).restrict
        (range (timeInclusion hsmall)) := he.map_comap _
    _ = _ := by
      rw [hr]
      exact (hb.comap_restrict (volume:Measure ℝ) (Ioo 0 epsilon)).symm

theorem capPoint_range (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    incomingNativeCollarSet x d epsilon=range (capPoint x d epsilon hsmall) := by
  rw [incomingNativeCollarSet_eq]
  ext q
  constructor
  · rintro ⟨⟨y,t⟩,ht,rfl⟩
    exact ⟨(y,⟨t.val,t.property.1,ht.2⟩),rfl⟩
  · rintro ⟨⟨y,t⟩,rfl⟩
    exact ⟨(y,timeInclusion hsmall t),⟨mem_univ _,t.property.2⟩,rfl⟩

variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hn : 0<n)

theorem slice_pushforward (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d)
    (hmetric : epsilon ≤ incomingMetricUniformWidth x d) :
    Measure.map (capPoint x d epsilon hsmall)
        ((incomingPhysicalBoundaryMeasure x d S hS hn).prod
          (outgoingAcceptedRawTimeMeasure epsilon))=
      (incomingActualPhysicalMeasure x d S hn).restrict
        (range (capPoint x d epsilon hsmall)) := by
  letI := P037ActualBandMeasure.incomingPhysicalBoundary_finite x d n hn S hS
  letI := outgoingAcceptedRawTimeMeasure_finite epsilon
  have hi : MeasurableEmbedding
      (Prod.map (id:UnitS3→UnitS3) (timeInclusion hsmall)) :=
    MeasurableEmbedding.id.prodMap (timeInclusion_isOpenEmbedding hsmall).measurableEmbedding
  have hf := (incomingAttachmentCapPoint_isOpenEmbedding x d).measurableEmbedding
  calc
    _ = Measure.map (incomingAttachmentCapPoint x d)
        (Measure.map (Prod.map id (timeInclusion hsmall))
          ((incomingPhysicalBoundaryMeasure x d S hS hn).prod
            (outgoingAcceptedRawTimeMeasure epsilon))) :=
      (Measure.map_map hf.measurable hi.measurable).symm
    _ = Measure.map (incomingAttachmentCapPoint x d)
        ((incomingPhysicalBoundaryMeasure x d S hS hn).prod
          (incomingRawTimeMeasure x d epsilon)) := by
      rw [←Measure.map_prod_map _ _ measurable_id
        (timeInclusion_isOpenEmbedding hsmall).measurableEmbedding.measurable,
        Measure.map_id,time_map]
    _ = (incomingActualPhysicalMeasure x d S hn).restrict
        (incomingNativeCollarSet x d epsilon) :=
      incomingActualPhysicalMeasure_product_pushforward x d S hS hn epsilon hmetric
    _ = _ := by rw [capPoint_range x d epsilon hsmall]

theorem slice_pullback (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d)
    (hmetric : epsilon ≤ incomingMetricUniformWidth x d) :
    Measure.comap (capPoint x d epsilon hsmall) (incomingActualPhysicalMeasure x d S hn)=
      (incomingPhysicalBoundaryMeasure x d S hS hn).prod
        (outgoingAcceptedRawTimeMeasure epsilon) :=
  comap_of_map_eq_restrict _ (capPoint_isOpenEmbedding x d epsilon hsmall).measurableEmbedding
    _ _ (slice_pushforward x d n S hS hn epsilon hsmall hmetric)

#print axioms time_map
#print axioms slice_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingCollarSliceMeasure

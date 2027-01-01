import P043MeasureEmbeddingTransport
import P043CompactPhysicalMeasureReadback
import GG40ActualOutgoingSignedPhysicalMeasure

/-! Actual original outgoing cap measure inside the accepted auxiliary
physical cap. The full branched projection, original B and degree factor
are retained. Only existing P037 geometry is reused. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysicalMeasurePieces
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceOpenCollarGluing SourceFiniteCoverQuotientMeasure
open SourceCapPhysicalBoundaryMeasure
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG41Original
open P043MeasureEmbeddingTransport
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Q" => ActualOutgoingAuxiliaryPhysicalCap x d
local notation "I" => nativeAuxCapInterior x d n
local notation "C" => CapFilledCarrier x d n
local notation "P" => capBranchedProjection x d n
local instance : MeasurableSpace C := borel _
local instance : BorelSpace C := ⟨rfl⟩
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace Q := borel _
local instance : BorelSpace Q := ⟨rfl⟩
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (Geometry.GG25Canonical.originalFullBoundary x d n) := borel _
local instance : BorelSpace (Geometry.GG25Canonical.originalFullBoundary x d n) := ⟨rfl⟩

theorem cap_interior_square :
    outgoingAttachmentClosedPoint x d ∘ outgoingNativeInteriorToPhysical x d n=
      P ∘ (Subtype.val : I→C) := by
  funext a
  rfl

theorem cap_interior_preimage :
    P⁻¹' range (outgoingAttachmentClosedPoint x d)=range (Subtype.val : I→C) := by
  ext a
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨⟨a,?_⟩,rfl⟩
    change (P a).val∈capAttachmentBall x d
    have h := congrArg Subtype.val hb
    change b.val=(P a).val at h
    exact h ▸ b.property
  · rintro ⟨a,rfl⟩
    exact ⟨outgoingNativeInteriorToPhysical x d n a,rfl⟩

def native_interior_measure : Measure I := Measure.comap Subtype.val B.sigma

theorem original_cap_measure :
    outgoingAttachmentMeasure x d B.nu=
      (n:ℝ≥0∞)⁻¹ • Measure.map (outgoingNativeInteriorToPhysical x d n)
        (native_interior_measure x d n hn S anchor B) := by
  rw [actualOutgoingRetainedCorePhysicalMeasure_eq x d n hn S anchor
    B.g B.sigma B.nu B.W B.V B.physical]
  change Measure.comap (outgoingAttachmentClosedPoint x d)
    ((n:ℝ≥0∞)⁻¹ • Measure.map P B.sigma)=_
  exact (normalized_map_comap_square
    (Subtype.val : I→C) (outgoingAttachmentClosedPoint x d) P
    (outgoingNativeInteriorToPhysical x d n)
    (MeasurableEmbedding.subtype_coe (nativeAuxCapInterior x d n).isOpen.measurableSet)
    (outgoingAttachmentClosedPoint_isOpenEmbedding x d).measurableEmbedding
    (capBranchedProjection_continuous x d n).measurable
    (outgoingNativeInteriorToPhysical_continuous x d n).measurable
    (cap_interior_square x d n) (cap_interior_preimage x d n) B.sigma _).symm

theorem native_interior_component :
    Measure.map (leftInclusion (outgoingActualNativeOverlap x d n hn))
      (native_interior_measure x d n hn S anchor B)=
      Measure.map (actualOutgoingNativeClosedCoreMap x d n hn)
        (B.sigma.restrict (nativeAuxCapInterior x d n)) := by
  have hc := (actualOutgoingNativeClosedCoreMap_continuous x d n hn).measurable
  have hi : MeasurableEmbedding (Subtype.val : I→C) :=
    MeasurableEmbedding.subtype_coe (nativeAuxCapInterior x d n).isOpen.measurableSet
  have he : actualOutgoingNativeClosedCoreMap x d n hn ∘ (Subtype.val : I→C)=
      leftInclusion (outgoingActualNativeOverlap x d n hn) := by
    funext a
    simp only [Function.comp_apply,actualOutgoingNativeClosedCoreMap,dif_pos a.property]
  rw [←he,←Measure.map_map (μ := native_interior_measure x d n hn S anchor B) hc hi.measurable]
  rw [native_interior_measure,hi.map_comap,Subtype.range_coe]

theorem native_cap_le_whole :
    Measure.map (leftInclusion (outgoingActualNativeOverlap x d n hn))
      (native_interior_measure x d n hn S anchor B)≤
      actualGG40NativeSeamMeasure x d n hn S anchor B := by
  rw [native_interior_component x d n hn S anchor B]
  exact (Measure.map_mono Measure.restrict_le_self
    (actualOutgoingNativeClosedCoreMap_continuous x d n hn).measurable).trans
      (Measure.le_add_right le_rfl)

theorem cap_le_whole :
    Measure.map (leftInclusion (outgoingAuxiliaryOverlap x d))
      (outgoingAttachmentMeasure x d B.nu)≤
      actualGG40PhysicalSeamMeasure x d n hn S anchor B := by
  have hl := (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).continuous.measurable
  have hln := (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous.measurable
  have hp := (outgoingNativeToPhysical_continuous x d n hn).measurable
  have hq := (outgoingNativeInteriorToPhysical_continuous x d n).measurable
  have he : leftInclusion (outgoingAuxiliaryOverlap x d) ∘ outgoingNativeInteriorToPhysical x d n=
      outgoingNativeToPhysical x d n hn ∘ leftInclusion (outgoingActualNativeOverlap x d n hn) := by
    funext a
    exact (outgoingNativeToPhysical_on_left x d n hn a).symm
  rw [original_cap_measure x d n hn S anchor B,
    Measure.map_smul _ hl.aemeasurable,Measure.map_map hl hq,he,
    ←Measure.map_map hp hln]
  exact smul_le_smul_left _ (Measure.map_mono (native_cap_le_whole x d n hn S anchor B) hp)

theorem native_interior_full :
    B.sigma.restrict (nativeAuxCapInterior x d n)=B.sigma := by
  apply Measure.restrict_eq_self_of_ae_mem
  have h := capNorm_strict_ae_of_boundary_null x d n B.sigma
    (actualOutgoingRetainedCoreNativeMeasure_boundary_null x d n hn S anchor
      B.g B.sigma B.nu B.W B.V B.physical)
  filter_upwards [h] with a ha
  change dist (P a).val (0:E4)<1
  simpa only [dist_zero_right] using ha

theorem native_core_component :
    Measure.map (leftInclusion (outgoingActualNativeOverlap x d n hn))
      (native_interior_measure x d n hn S anchor B)=
      Measure.map (actualOutgoingNativeClosedCoreMap x d n hn) B.sigma := by
  rw [native_interior_component x d n hn S anchor B,native_interior_full x d n hn S anchor B]

theorem cap_component :
    Measure.map (leftInclusion (outgoingAuxiliaryOverlap x d))
      (outgoingAttachmentMeasure x d B.nu)=
      (n:ℝ≥0∞)⁻¹ • Measure.map (outgoingNativeToPhysical x d n hn)
        (Measure.map (actualOutgoingNativeClosedCoreMap x d n hn) B.sigma) := by
  have hl := (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).continuous.measurable
  have hln := (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous.measurable
  have hp := (outgoingNativeToPhysical_continuous x d n hn).measurable
  have hq := (outgoingNativeInteriorToPhysical_continuous x d n).measurable
  have he : leftInclusion (outgoingAuxiliaryOverlap x d) ∘ outgoingNativeInteriorToPhysical x d n=
      outgoingNativeToPhysical x d n hn ∘ leftInclusion (outgoingActualNativeOverlap x d n hn) := by
    funext a
    exact (outgoingNativeToPhysical_on_left x d n hn a).symm
  rw [original_cap_measure x d n hn S anchor B,
    Measure.map_smul _ hl.aemeasurable,Measure.map_map hl hq,he,
    ←Measure.map_map hp hln,native_core_component x d n hn S anchor B]

def tail_component : Measure Q :=
  (n:ℝ≥0∞)⁻¹ • Measure.map (outgoingNativeToPhysical x d n hn)
    (Measure.map (actualOutgoingNativeClosedTailMap x d n hn)
      (actualGG40TailNativeMeasure x d n hn S anchor B))

theorem whole_eq_cap_add_tail :
    actualGG40PhysicalSeamMeasure x d n hn S anchor B=
      Measure.map (leftInclusion (outgoingAuxiliaryOverlap x d))
        (outgoingAttachmentMeasure x d B.nu)+tail_component x d n hn S anchor B := by
  unfold actualGG40PhysicalSeamMeasure normalizedCoverMeasure actualGG40NativeSeamMeasure
  rw [Measure.map_add _ _ (outgoingNativeToPhysical_continuous x d n hn).measurable,smul_add,
    ←cap_component x d n hn S anchor B]
  rfl

#print axioms original_cap_measure
#print axioms native_interior_component
#print axioms cap_le_whole
#print axioms native_interior_full
#print axioms whole_eq_cap_add_tail
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysicalMeasurePieces

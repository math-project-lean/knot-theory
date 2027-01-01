import P015OutgoingCollarSaturation
import P015IncomingPhysicalCollarMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMeasureTransport001
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG41Original GG41ProductMeasure GG41IncomingPhysicalMeasure

local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

/-- Lebesgue measure of the literal accepted raw coordinate. -/
def outgoingAcceptedRawTimeMeasure (β : ℝ) : Measure (outgoingSmallTime β) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

theorem outgoingAcceptedTime_measurableEmbedding (β : ℝ) :
    MeasurableEmbedding (Subtype.val : outgoingSmallTime β → ℝ) :=
  MeasurableEmbedding.subtype_coe (outgoingSmallTime β).isOpen.measurableSet

theorem outgoingAcceptedRawTimeMeasure_apply (β : ℝ)
    (A : Set (outgoingSmallTime β)) (hA : MeasurableSet A) :
    outgoingAcceptedRawTimeMeasure β A = volume (Subtype.val '' A) := by
  exact (outgoingAcceptedTime_measurableEmbedding β).comap_apply (volume : Measure ℝ) A

theorem outgoingAcceptedRawTimeMeasure_finite (β : ℝ) :
    IsFiniteMeasure (outgoingAcceptedRawTimeMeasure β) := by
  constructor
  rw [outgoingAcceptedRawTimeMeasure_apply β univ MeasurableSet.univ]
  have hs : Subtype.val '' (univ : Set (outgoingSmallTime β)) ⊆ Ioo (0:ℝ) β := by
    rintro _ ⟨t,_,rfl⟩
    exact t.property
  apply lt_of_le_of_lt (measure_mono hs)
  simp [Real.volume_Ioo]

theorem outgoingAcceptedRawTimeMeasure_map (β : ℝ) :
    Measure.map (Subtype.val : outgoingSmallTime β → ℝ) (outgoingAcceptedRawTimeMeasure β) =
      (volume : Measure ℝ).restrict (Ioo 0 β) := by
  rw [outgoingAcceptedRawTimeMeasure,(outgoingAcceptedTime_measurableEmbedding β).map_comap]
  congr 1
  exact Subtype.range_coe

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

/-- The unique original native boundary volume induced by the selected g. -/
def sameOutgoingBoundaryMeasure : Measure (OutgoingBoundary x d n) :=
  outgoingBoundaryMeasure x d n hn B.g B.physical.1 B.physical.2.1 B.physical.2.2.1

theorem sameOutgoingBoundaryMeasure_finite :
    IsFiniteMeasure (sameOutgoingBoundaryMeasure x d n S hn anchor B) :=
  outgoingBoundaryMeasure_finite x d n hn B.g B.physical.1 B.physical.2.1 B.physical.2.2.1

/-- Exactly one original finite-cover normalization, pushed to the actual
physical sphere boundary. The native cover measure receives no multiplicity. -/
def outgoingPhysicalBoundaryMeasure : Measure UnitS3 :=
  normalizedCoverMeasure n (outgoingBoundaryPhysicalProjection x d n)
    (sameOutgoingBoundaryMeasure x d n S hn anchor B)

/-- The accepted product is precisely a restriction of the full original
boundary × ℝ cylinder, expressed in the raw accepted coordinate subtype. -/
theorem sameOutgoingBoundaryProduct_fullCylinder_restriction :
    Measure.map (Prod.map (id : OutgoingBoundary x d n → OutgoingBoundary x d n)
        (Subtype.val : outgoingSmallTime B.gamma → ℝ))
      ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)) =
    ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
      (univ ×ˢ Ioo 0 B.gamma) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  letI := outgoingAcceptedRawTimeMeasure_finite B.gamma
  rw [← Measure.map_prod_map _ _ measurable_id (outgoingAcceptedTime_measurableEmbedding B.gamma).measurable,
    Measure.map_id,outgoingAcceptedRawTimeMeasure_map,← Measure.prod_restrict,Measure.restrict_univ]

/-- Algebraic physical transport consumes an exact native-volume equality;
the caller supplies that equality from the actual product tensor. All remaining
normalization, full projection-preimage and SAME μ links are original identities. -/
theorem sameOutgoingPhysicalMeasure_product_of_nativeVolume
    (hσ : Measure.map (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le)
        ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)) =
      B.sigma.restrict (range (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le))) :
    Measure.map (outgoingPhysicalProductCap x d B.gamma B.gamma_lt_width.le)
      ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)) =
    B.nu.restrict (outgoingAcceptedPhysicalCollarSet x d B.gamma B.gamma_lt_width.le) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  letI := outgoingAcceptedRawTimeMeasure_finite B.gamma
  have hp := (outgoingPhysicalProductCap_continuous x d B.gamma B.gamma_lt_width.le).measurable
  have hF := (outgoingAcceptedProductCap_isOpenEmbedding x d n hn B.gamma B.gamma_lt_width.le).measurableEmbedding.measurable
  have hπ := (outgoingBoundaryPhysicalProjection_continuous x d n).measurable
  have hc := (capBranchedProjection_continuous x d n).measurable
  have hcommute : outgoingPhysicalProductCap x d B.gamma B.gamma_lt_width.le ∘
      Prod.map (outgoingBoundaryPhysicalProjection x d n) (id : outgoingSmallTime B.gamma → outgoingSmallTime B.gamma) =
      capBranchedProjection x d n ∘ outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le := by
    funext z
    exact (outgoingAcceptedProductCap_projection x d n B.gamma B.gamma_lt_width.le z).symm
  rw [sameOutgoingPhysicalMeasure_restrict_normalized x d n S hn anchor B _
      (outgoingAcceptedPhysicalCollarSet_isOpen x d B.gamma B.gamma_lt_width.le).measurableSet,
    outgoingAcceptedCollar_full_preimage x d n B.gamma B.gamma_lt_width.le,← hσ,
    outgoingPhysicalBoundaryMeasure,normalizedCoverMeasure_prod_any n _ _ _ hπ]
  unfold normalizedCoverMeasure
  rw [Measure.map_smul _ hp.aemeasurable,
    Measure.map_map hp (hπ.prodMap measurable_id),Measure.map_map hc hF,hcommute]

theorem sameOutgoingFullMu_product_of_nativeVolume
    (hσ : Measure.map (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le)
        ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)) =
      B.sigma.restrict (range (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le))) :
    B.mu.restrict (outgoingPhysicalInclusion x d S.completion ''
      (outgoingAttachmentClosedPoint x d ⁻¹' outgoingAcceptedPhysicalCollarSet x d B.gamma B.gamma_lt_width.le)) =
      actualOutgoingMeasureOnX x d S.completion
        (Measure.map (outgoingPhysicalProductCap x d B.gamma B.gamma_lt_width.le)
          ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma))) := by
  have hμ := samePhysicalMeasure_outgoing x d S B.gamma B.nu
    (incomingActualPhysicalMeasure x d S hn) B.mu B.measure_eq
  rw [originalOutgoingRestriction_image x d S.completion B.mu B.nu hμ _
    (outgoingAcceptedPhysicalCollarSet_isOpen x d B.gamma B.gamma_lt_width.le).measurableSet,
    sameOutgoingPhysicalMeasure_product_of_nativeVolume x d n S hn anchor B hσ]

#print axioms sameOutgoingBoundaryProduct_fullCylinder_restriction
#print axioms sameOutgoingPhysicalMeasure_product_of_nativeVolume
#print axioms sameOutgoingFullMu_product_of_nativeVolume

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure

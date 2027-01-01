import GG40ActualOutgoingSignedNativeMeasure
import GG40ActualOutgoingProjectionCompactPullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Topology MeasureTheory Metric
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceOpenCollarGluing SourceFiniteCoverQuotientMeasure SourceCapBranchedTopology
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01 Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (hn : 0 < n) (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local notation "Y" => originalFullBoundary x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Q" => ActualOutgoingAuxiliaryPhysicalCap x d
local notation "NativeR" => rightInclusion (outgoingActualNativeOverlap x d n hn)
local notation "PhysicalR" => rightInclusion (outgoingAuxiliaryOverlap x d)
local notation "proj" => outgoingNativeToPhysical x d n hn
local notation "ST" => Ioo (-B.gamma) B.gamma
local notation "NParam" => actualGG40SignedWindowParameter x d n hn S anchor B
local notation "NativeWindow" => actualGG40SignedCorridor x d n hn S anchor B

local instance : MeasurableSpace Y := borel _
local instance : BorelSpace Y := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace Q := borel _
local instance : BorelSpace Q := ⟨rfl⟩

private def physicalSignedToOld (t : UnitS3 × ST) : OriginalOutgoingExtendedProduct x d :=
  (t.1,⟨t.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt t.2.property.1⟩)

/-- The actual original physical posting of the signed clock, unchanged. -/
def actualGG40PhysicalSignedParameter (t : UnitS3 × ST) : Q :=
  PhysicalR (physicalSignedToOld x d n hn S anchor B t)

local notation "QParam" => actualGG40PhysicalSignedParameter x d n hn S anchor B

theorem actualGG40PhysicalSignedParameter_openEmbedding : IsOpenEmbedding QParam := by
  apply (rightInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).comp
  apply IsOpenEmbedding.of_comp (physicalSignedToOld x d n hn S anchor B)
    (IsOpenEmbedding.id.prodMap (outwardClockDomain x d).isOpen.isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal

private theorem actualGG40NativeSignedParameter_continuous : Continuous NParam :=
  (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

/-- Right-chart projection is exactly the original boundary projection times
identity in signed time, including t=0 and every actual sheet. -/
theorem actualGG40PhysicalSignedParameter_commutes :
    proj ∘ NParam =
      QParam ∘ Prod.map (outgoingBoundaryPhysicalProjection x d n) (id : ST → ST) := by
  funext t
  exact outgoingNativeToPhysical_on_tail x d n hn
    (t.1,⟨t.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt t.2.property.1⟩)

private theorem actualGG40NativeSignedParameter_range :
    range NParam = NativeWindow := by
  unfold actualGG40SignedCorridor
  ext a
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(z.1,⟨z.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt z.2.property.1⟩),
      z.2.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨(t.1,⟨t.2.val,ht⟩),?_⟩
    apply congrArg NativeR
    exact Prod.ext rfl (Subtype.ext rfl)

private theorem actualGG40PhysicalSigned_right_preimage
    (a : OriginalOutgoingNativeTail x d n) (t : UnitS3 × ST)
    (h : proj (NativeR a) = QParam t) :
    NativeR a ∈ range NParam := by
  rw [outgoingNativeToPhysical_on_tail] at h
  have ht : outgoingNativeTailToPhysical x d n a = physicalSignedToOld x d n hn S anchor B t :=
    (rightInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).injective h
  have hs := congrArg Prod.snd ht
  refine ⟨(a.1,⟨a.2.val,?_⟩),?_⟩
  · have hclock : a.2.val = t.2.val := congrArg Subtype.val hs
    rw [hclock]
    exact t.2.property
  · apply congrArg NativeR
    exact Prod.ext rfl (Subtype.ext rfl)

private theorem actualGG40PhysicalRight_is_nativeRight
    (a : nativeAuxCapInterior x d n) (t : OriginalOutgoingExtendedProduct x d)
    (h : leftInclusion (outgoingAuxiliaryOverlap x d)
      (outgoingNativeInteriorToPhysical x d n a) = PhysicalR t) :
    ∃ b : OriginalOutgoingNativeTail x d n,
      leftInclusion (outgoingActualNativeOverlap x d n hn) a = NativeR b := by
  obtain ⟨p,hp,_⟩ := (outgoingAuxiliary_left_right_iff x d _ _).mp h
  let z : ActualOutgoingFilledSeam x d n :=
    ⟨(p,a.val),(congrArg Subtype.val hp).symm⟩
  have hz : outgoingActualNativeCapLeg x d n z = a := Subtype.ext rfl
  exact ⟨outgoingActualNativeTailLeg x d n ((actualFullCollarHomeomorph x d n hn).symm z),
    (congrArg (leftInclusion (outgoingActualNativeOverlap x d n hn)) hz).symm.trans
      (outgoingOriginalNativeSeam_glues x d n hn z)⟩

/-- Full saturation of the actual physical signed chart, including its
negative overlap, branch, and zero. No choice of one native sheet. -/
theorem actualGG40PhysicalSignedWindow_full_preimage :
    proj ⁻¹' range QParam = NativeWindow := by
  rw [← actualGG40NativeSignedParameter_range x d n hn S anchor B]
  ext a
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨v,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) a
    rcases v with b | s
    · have h : leftInclusion (outgoingAuxiliaryOverlap x d)
          (outgoingNativeInteriorToPhysical x d n b) =
        PhysicalR (physicalSignedToOld x d n hn S anchor B t) := by
        exact (outgoingNativeToPhysical_on_left x d n hn b).symm.trans ht.symm
      obtain ⟨w,hw⟩ := actualGG40PhysicalRight_is_nativeRight x d n hn b _ h
      change QParam t = proj (leftInclusion (outgoingActualNativeOverlap x d n hn) b) at ht
      change leftInclusion (outgoingActualNativeOverlap x d n hn) b ∈ range NParam
      rw [hw] at ht ⊢
      exact actualGG40PhysicalSigned_right_preimage x d n hn S anchor B w t ht.symm
    · exact actualGG40PhysicalSigned_right_preimage x d n hn S anchor B s t ht.symm
  · rintro ⟨z,rfl⟩
    exact ⟨Prod.map (outgoingBoundaryPhysicalProjection x d n) (id : ST → ST) z,
      (congrFun (actualGG40PhysicalSignedParameter_commutes x d n hn S anchor B) z).symm⟩

/-- Actual physical measure of the new auxiliary cap. This is not the
measure of the original two-cap attachment μ. Normalize only here. -/
def actualGG40PhysicalSeamMeasure : Measure Q :=
  normalizedCoverMeasure n proj (actualGG40NativeSeamMeasure x d n hn S anchor B)

def actualGG40SignedClockLebesgue (β : ℝ) : Measure (Ioo (-β) β) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

private theorem actualGG40SignedClock_measurableEmbedding (β : ℝ) :
    MeasurableEmbedding (Subtype.val : Ioo (-β) β → ℝ) :=
  MeasurableEmbedding.subtype_coe isOpen_Ioo.measurableSet

private theorem actualGG40SignedClockLebesgue_finite (β : ℝ) :
    IsFiniteMeasure (actualGG40SignedClockLebesgue β) := by
  constructor
  rw [actualGG40SignedClockLebesgue,(actualGG40SignedClock_measurableEmbedding β).comap_apply]
  have hsub : Subtype.val '' (univ : Set (Ioo (-β) β)) ⊆ Ioo (-β) β := by
    rintro _ ⟨t,_,rfl⟩
    exact t.property
  apply lt_of_le_of_lt (measure_mono hsub)
  simp [Real.volume_Ioo]

private theorem signedWindowReal_range :
    range (signedWindowReal x d n hn S anchor B) =
      (univ : Set Y) ×ˢ Ioo (-B.gamma) B.gamma := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨mem_univ _,z.2.property⟩
  · intro h
    exact ⟨(p.1,⟨p.2,h.2⟩),rfl⟩

private theorem actualGG40SignedClock_product
    (lambda : Measure Y) [IsFiniteMeasure lambda] :
    Measure.comap (signedWindowReal x d n hn S anchor B) (lambda.prod (volume : Measure ℝ)) =
      lambda.prod (actualGG40SignedClockLebesgue B.gamma) := by
  letI := actualGG40SignedClockLebesgue_finite B.gamma
  have ht := actualGG40SignedClock_measurableEmbedding B.gamma
  have h : MeasurableEmbedding (signedWindowReal x d n hn S anchor B) :=
    MeasurableEmbedding.prodMap
      (hg := (MeasurableEmbedding.id : MeasurableEmbedding (id : Y → Y)))
      (hf := ht)
  apply h.map_injective
  rw [h.map_comap,signedWindowReal_range]
  change _ = Measure.map (Prod.map (id : Y → Y) (Subtype.val : ST → ℝ))
    (lambda.prod (actualGG40SignedClockLebesgue B.gamma))
  rw [← Measure.map_prod_map _ _ measurable_id ht.measurable,Measure.map_id,
    actualGG40SignedClockLebesgue,ht.map_comap,← Measure.prod_restrict,Measure.restrict_univ]
  rw [Subtype.range_coe]

/-- The whole true physical signed chart carries the degree-normalized
original boundary product; no further factor on time or choice of sheet. -/
theorem actualGG40PhysicalSeamMeasure_signed_product (hS : S.GeometryConditions) :
    (actualGG40PhysicalSeamMeasure x d n hn S anchor B).restrict (range QParam) =
      Measure.map QParam
        ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod
          (actualGG40SignedClockLebesgue B.gamma)) := by
  let lambda := sameOutgoingBoundaryMeasure x d n S hn anchor B
  let ρ := actualGG40SignedClockLebesgue B.gamma
  let p := outgoingBoundaryPhysicalProjection x d n
  let c : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹
  letI : IsFiniteMeasure lambda := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  letI : IsFiniteMeasure ρ := actualGG40SignedClockLebesgue_finite B.gamma
  have hπ : Measurable p := (outgoingBoundaryPhysicalProjection_continuous x d n).measurable
  have hP : Measurable proj := (outgoingNativeToPhysical_continuous x d n hn).measurable
  have hQ : Measurable QParam :=
    (actualGG40PhysicalSignedParameter_openEmbedding x d n hn S anchor B).continuous.measurable
  have hN : Measurable NParam := (actualGG40NativeSignedParameter_continuous x d n hn S anchor B).measurable
  have hW : MeasurableSet (range QParam) :=
    (actualGG40PhysicalSignedParameter_openEmbedding x d n hn S anchor B).isOpen_range.measurableSet
  have hl :
      c • Measure.map (Prod.map p (id : ST → ST)) (lambda.prod ρ) =
        (outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod ρ := by
    change _ = (c • Measure.map p lambda).prod ρ
    rw [Measure.prod_smul_left,← Measure.map_prod_map _ _ hπ measurable_id,Measure.map_id]
  unfold actualGG40PhysicalSeamMeasure normalizedCoverMeasure
  rw [Measure.restrict_smul,Measure.restrict_map hP hW,
      actualGG40PhysicalSignedWindow_full_preimage x d n hn S anchor B,
      actualGG40NativeSeamMeasure_signed_product x d n hn S anchor B hS,
      actualGG40SignedClock_product x d n hn S anchor B lambda,
      Measure.map_map hP hN,actualGG40PhysicalSignedParameter_commutes x d n hn S anchor B,
      ← Measure.map_map hQ (hπ.prodMap measurable_id),
      ← Measure.map_smul _ hQ.aemeasurable]
  change Measure.map QParam (c • Measure.map (Prod.map p (id : ST → ST)) (lambda.prod ρ)) = _
  rw [hl]

local notation "NCore" => actualOutgoingNativeClosedCoreMap x d n hn
local notation "NTail" => actualOutgoingNativeClosedTailMap x d n hn
local notation "Tail" => OriginalOutgoingNativeClosedTail x d n
local notation "NM" => actualGG40NativeSeamMeasure x d n hn S anchor B

private def compactTailReal (q : Tail) : Y × ℝ := (q.1,q.2.val)

private theorem compactTailReal_embedding : MeasurableEmbedding (compactTailReal x d n) :=
  MeasurableEmbedding.prodMap
    (hg := (MeasurableEmbedding.id : MeasurableEmbedding (id : Y → Y)))
    (hf := MeasurableEmbedding.subtype_coe (isClosed_Ici.measurableSet :
      MeasurableSet (Ici (0:ℝ))))

/-- Compact finiteness uses exactly the original B cap measure and its
boundary product, not a separate Radon measure assumption. -/
theorem actualGG40NativeSeamMeasure_compact_finite (K₀ : Set N) (hK : IsCompact K₀) :
    NM K₀ < ⊤ := by
  letI : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
  letI : IsFiniteMeasure B.sigma :=
    actualOutgoingRetainedCoreNativeMeasure_finite x d n hn S anchor
      B.g B.sigma B.nu B.W B.V B.physical
  let lambda := sameOutgoingBoundaryMeasure x d n S hn anchor B
  letI : IsFiniteMeasure lambda := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  let e := compactTailReal x d n
  let V₀ : Set Tail := NTail ⁻¹' K₀
  let clock : Tail → ℝ := fun q => q.2.val
  have htEmb := actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn
  have hcEmb := actualOutgoingNativeClosedCoreMap_isClosedEmbedding x d n hn
  have hcompact : IsCompact V₀ := htEmb.isCompact_preimage hK
  have htClock : Continuous clock := continuous_subtype_val.comp continuous_snd
  obtain ⟨M,hM⟩ := (hcompact.image htClock).bddAbove
  have hBound : e '' V₀ ⊆ (univ : Set Y) ×ˢ Icc 0 (max M 0) := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨mem_univ _,q.2.property,(hM ⟨q,hq,rfl⟩).trans (le_max_left _ _)⟩
  have hh : actualGG40TailNativeMeasure x d n hn S anchor B V₀ < ⊤ := by
    change Measure.comap e (lambda.prod (volume : Measure ℝ)) V₀ < ⊤
    rw [(compactTailReal_embedding x d n).comap_apply]
    apply lt_of_le_of_lt (measure_mono hBound)
    rw [Measure.prod_prod]
    apply ENNReal.mul_lt_top (measure_lt_top lambda univ)
    simp [Real.volume_Icc]
  have hra : B.sigma (NCore ⁻¹' K₀) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top B.sigma univ)
  have hMeas : MeasurableSet K₀ := hK.isClosed.measurableSet
  rw [actualGG40NativeSeamMeasure,Measure.add_apply,
    Measure.map_apply hcEmb.isEmbedding.continuous.measurable hMeas,
    Measure.map_apply htEmb.isEmbedding.continuous.measurable hMeas]
  exact ENNReal.add_lt_top.mpr ⟨hra,hh⟩

/-- The normalized actual physical measure is finite on every compact
physical set, including sets meeting the true seam and branch locus. -/
theorem actualGG40PhysicalSeamMeasure_compact_finite (K₀ : Set Q) (hK : IsCompact K₀) :
    actualGG40PhysicalSeamMeasure x d n hn S anchor B K₀ < ⊤ := by
  letI : T2Space Q := outgoingAuxiliary_hausdorff x d
  have hMeas : MeasurableSet K₀ := hK.isClosed.measurableSet
  have hc : IsCompact (proj ⁻¹' K₀) := outgoingNativeToPhysical_compact_preimage x d n hn K₀ hK
  have hN := actualGG40NativeSeamMeasure_compact_finite x d n hn S anchor B (proj ⁻¹' K₀) hc
  have hscale : (n : ℝ≥0∞)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (by exact_mod_cast hn)
  rw [actualGG40PhysicalSeamMeasure,normalizedCoverMeasure,Measure.smul_apply,
    Measure.map_apply (outgoingNativeToPhysical_continuous x d n hn).measurable hMeas]
  exact ENNReal.mul_lt_top hscale hN

#print axioms actualGG40PhysicalSignedParameter_commutes
#print axioms actualGG40PhysicalSignedWindow_full_preimage
#print axioms actualGG40PhysicalSeamMeasure
#print axioms actualGG40PhysicalSeamMeasure_signed_product
#print axioms actualGG40NativeSeamMeasure_compact_finite
#print axioms actualGG40PhysicalSeamMeasure_compact_finite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OutgoingAuxiliary

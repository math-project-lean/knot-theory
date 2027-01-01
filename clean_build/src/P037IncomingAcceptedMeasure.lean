import P037IncomingAuxiliaryMeasure
import P037ProductWindowMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory Metric
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingPhysicalMeasure001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41IncomingMeasure
open Geometry.GG41IncomingCollarGlobal Geometry.GG41IncomingPhysicalMeasure
open P037IncomingAuxiliary P037IncomingGeometry P037WindowMeasure
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local notation "N" => ActualIncomingNativeCap x d
local notation "Raw" => UnitS3 × Ioo (0:ℝ) B.gamma
local notation "lam" => incomingBoundaryMeasure x d S hS hn
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩

def acceptedOriginalParameter (q : Raw) : IncomingNativeProduct x d :=
  (q.1,⟨q.2.val,q.2.property.1,q.2.property.2.trans B.gamma_lt_width⟩)

theorem acceptedOriginalParameter_openEmbedding :
    IsOpenEmbedding (acceptedOriginalParameter x d n hn S anchor B) := by
  apply IsOpenEmbedding.of_comp (acceptedOriginalParameter x d n hn S anchor B)
    (IsOpenEmbedding.id.prodMap (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal

def acceptedCap (q : Raw) : incomingCapBall :=
  incomingAttachmentCapPoint x d (acceptedOriginalParameter x d n hn S anchor B q)

theorem acceptedCap_openEmbedding : IsOpenEmbedding (acceptedCap x d n hn S anchor B) :=
  (incomingAttachmentCapPoint_isOpenEmbedding x d).comp
    (acceptedOriginalParameter_openEmbedding x d n hn S anchor B)

theorem acceptedCap_range :
    range (acceptedCap x d n hn S anchor B)=incomingNativeCollarSet x d B.gamma := by
  ext a
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨acceptedOriginalParameter x d n hn S anchor B q,q.2.property.2,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(q.1,⟨q.2.val,q.2.property.1,hq⟩),?_⟩
    rfl

theorem rawTime_map :
    Measure.map Subtype.val (incomingRawTimeMeasure x d B.gamma) =
      (volume : Measure ℝ).restrict (Ioo 0 B.gamma) := by
  rw [incomingRawTimeMeasure,(incomingTime_measurableEmbedding x d).map_comap,
    Measure.restrict_restrict (incomingTime_measurableEmbedding x d).measurableSet_range]
  congr 1
  apply inter_eq_right.mpr
  intro t ht
  exact ⟨⟨t,ht.1,ht.2.trans B.gamma_lt_width⟩,rfl⟩

theorem acceptedOriginalParameter_measure :
    Measure.map (acceptedOriginalParameter x d n hn S anchor B) (rawMeasure lam B.gamma) =
      (lam).prod (incomingRawTimeMeasure x d B.gamma) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  letI := incomingRawTimeMeasure_finite x d B.gamma
  let f : IncomingNativeProduct x d → UnitS3 × ℝ := fun q => (q.1,q.2.val)
  have hf : MeasurableEmbedding f := MeasurableEmbedding.prodMap
    (hg := (MeasurableEmbedding.id : MeasurableEmbedding (id : UnitS3 → UnitS3)))
    (hf := incomingTime_measurableEmbedding x d)
  have hp : Measure.map f ((lam).prod (incomingRawTimeMeasure x d B.gamma)) =
      ((lam).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo 0 B.gamma) := by
    change Measure.map (Prod.map id Subtype.val) _ = _
    rw [←Measure.map_prod_map _ _ measurable_id (incomingTime_measurableEmbedding x d).measurable,
      Measure.map_id,rawTime_map x d n hn S anchor B]
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := lam) (ν := (volume : Measure ℝ)) univ (Ioo 0 B.gamma))
  apply hf.map_injective
  rw [Measure.map_map hf.measurable
    (acceptedOriginalParameter_openEmbedding x d n hn S anchor B).continuous.measurable,hp]
  change Measure.map (realMap 0 B.gamma) (rawMeasure lam B.gamma) = _
  rw [rawMeasure,(realMap_embedding (Y := UnitS3) 0 B.gamma).map_comap,realMap_range]

theorem acceptedCap_measure :
    Measure.map (acceptedCap x d n hn S anchor B) (rawMeasure lam B.gamma) =
      (incomingActualMetricVolume x d S hn).restrict (range (acceptedCap x d n hn S anchor B)) := by
  change Measure.map (incomingAttachmentCapPoint x d ∘ acceptedOriginalParameter x d n hn S anchor B) _ = _
  rw [←Measure.map_map (incomingCap_measurableEmbedding x d).measurable
      (acceptedOriginalParameter_openEmbedding x d n hn S anchor B).continuous.measurable,
    acceptedOriginalParameter_measure,
    incomingActualMetricVolume_product_pushforward x d S hS hn B.gamma B.gamma_le_incoming,
    acceptedCap_range,incomingNativeCollarSet_eq]

def negativePoint (q : Raw) : N := capPoint x d (acceptedCap x d n hn S anchor B q)

theorem negativePoint_openEmbedding : IsOpenEmbedding (negativePoint x d n hn S anchor B) :=
  (capPoint_isOpenEmbedding x d).comp (acceptedCap_openEmbedding x d n hn S anchor B)

theorem nativeMeasure_negative :
    (nativeMeasure x d n hn S hS).restrict (range (negativePoint x d n hn S anchor B)) =
      Measure.map (negativePoint x d n hn S anchor B) (rawMeasure lam B.gamma) := by
  have hs : range (negativePoint x d n hn S anchor B) ⊆ range (capPoint x d) := by
    rintro _ ⟨q,rfl⟩
    exact mem_range_self _
  have hm := (negativePoint_openEmbedding x d n hn S anchor B).isOpen_range.measurableSet
  have hp : capPoint x d ⁻¹' range (negativePoint x d n hn S anchor B) =
      range (acceptedCap x d n hn S anchor B) := by
    ext a
    exact ⟨fun ⟨q,hq⟩ => ⟨q,(capPoint_isOpenEmbedding x d).injective hq⟩,
      fun ⟨q,hq⟩ => ⟨q,congrArg (capPoint x d) hq⟩⟩
  calc
    _ = ((nativeMeasure x d n hn S hS).restrict (range (capPoint x d))).restrict
        (range (negativePoint x d n hn S anchor B)) := by
      rw [Measure.restrict_restrict hm,
        inter_eq_left.mpr hs]
    _ = _ := by
      rw [nativeMeasure_cap,Measure.restrict_map (capPoint_isOpenEmbedding x d).continuous.measurable hm,hp,
        ←acceptedCap_measure x d n hn S anchor B hS,
        Measure.map_map (capPoint_isOpenEmbedding x d).continuous.measurable
          (acceptedCap_openEmbedding x d n hn S anchor B).continuous.measurable]
      rfl

def positiveParameter (q : Raw) : ClosedTail := (q.1,⟨q.2.val,q.2.property.1.le⟩)

theorem positiveParameter_measurable : Measurable (positiveParameter x d n hn S anchor B) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk)

def positivePoint (q : Raw) : N := closedTailPoint x d (positiveParameter x d n hn S anchor B q)

theorem positivePoint_continuous : Continuous (positivePoint x d n hn S anchor B) :=
  (closedTailPoint_continuous x d).comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

theorem closedTailPoint_injective : Injective (closedTailPoint x d) := by
  intro a b hab
  have h := (tailPoint_isOpenEmbedding x d).injective hab
  exact Prod.ext (congrArg (fun q : ActualIncomingTail x d => q.1) h)
    (Subtype.ext (congrArg (fun q : ActualIncomingTail x d => q.2.val) h))

theorem positivePoint_range : range (positivePoint x d n hn S anchor B) =
    tailPoint x d '' {q : ActualIncomingTail x d | q.2.val ∈ Ioo (0:ℝ) B.gamma} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨closedTailInclusion x d (positiveParameter x d n hn S anchor B q),q.2.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(q.1,⟨q.2.val,hq⟩),?_⟩
    rfl

theorem positivePoint_range_measurable : MeasurableSet (range (positivePoint x d n hn S anchor B)) := by
  rw [positivePoint_range]
  exact ((tailPoint_isOpenEmbedding x d).isOpenMap _
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))).measurableSet

theorem positiveParameter_measure :
    Measure.map (positiveParameter x d n hn S anchor B) (rawMeasure lam B.gamma) =
      (closedTailMeasure x d n hn S hS).restrict (range (positiveParameter x d n hn S anchor B)) :=
  map_comap_through closedTailReal (positiveParameter x d n hn S anchor B)
    ((lam).prod (volume : Measure ℝ)) closedTailReal_embedding
    (positiveParameter_measurable x d n hn S anchor B) (realMap_embedding 0 B.gamma)

theorem nativeMeasure_positive :
    (nativeMeasure x d n hn S hS).restrict (range (positivePoint x d n hn S anchor B)) =
      Measure.map (positivePoint x d n hn S anchor B) (rawMeasure lam B.gamma) := by
  have hc : capPoint x d ⁻¹' range (positivePoint x d n hn S anchor B) = ∅ := by
    ext a
    constructor
    · rintro ⟨q,hq⟩
      exact (true_outward_not_cap x d a
        (closedTailInclusion x d (positiveParameter x d n hn S anchor B q)) q.2.property.1.le hq.symm).elim
    · exact False.elim
  have ht : closedTailPoint x d ⁻¹' range (positivePoint x d n hn S anchor B) =
      range (positiveParameter x d n hn S anchor B) := by
    ext a
    exact ⟨fun ⟨q,hq⟩ => ⟨q,closedTailPoint_injective x d hq⟩,
      fun ⟨q,hq⟩ => ⟨q,congrArg (closedTailPoint x d) hq⟩⟩
  have hm := positivePoint_range_measurable x d n hn S anchor B
  rw [nativeMeasure,Measure.restrict_add,
    Measure.restrict_map (capPoint_isOpenEmbedding x d).continuous.measurable hm,
    Measure.restrict_map (closedTailPoint_continuous x d).measurable hm,
    hc,ht,Measure.restrict_empty,Measure.map_zero,zero_add,
    ←positiveParameter_measure x d n hn S anchor B hS,
    Measure.map_map (closedTailPoint_continuous x d).measurable
      (positiveParameter_measurable x d n hn S anchor B)]
  rfl

def zeroPoint (y : UnitS3) : N := closedTailPoint x d (y,⟨(0:ℝ),by simp⟩)

theorem zeroPoint_continuous : Continuous (zeroPoint x d) :=
  (closedTailPoint_continuous x d).comp (continuous_id.prodMk continuous_const)

theorem zeroPoint_range_measurable : MeasurableSet (range (zeroPoint x d)) :=
  (isCompact_range (zeroPoint_continuous x d)).isClosed.measurableSet

theorem nativeMeasure_zero : nativeMeasure x d n hn S hS (range (zeroPoint x d)) = 0 := by
  have hc : capPoint x d ⁻¹' range (zeroPoint x d)=∅ := by
    ext a
    constructor
    · rintro ⟨y,hy⟩
      exact (true_outward_not_cap x d a (closedTailInclusion x d (y,⟨(0:ℝ),by simp⟩)) le_rfl hy.symm).elim
    · exact False.elim
  have ht : closedTailPoint x d ⁻¹' range (zeroPoint x d)={q : ClosedTail | q.2.val=0} := by
    ext q
    constructor
    · rintro ⟨y,hy⟩
      exact (congrArg (fun q : ClosedTail => q.2.val) (closedTailPoint_injective x d hy)).symm
    · intro hq
      exact ⟨q.1,congrArg (closedTailPoint x d) (Prod.ext rfl (Subtype.ext hq.symm))⟩
  have hz : closedTailMeasure x d n hn S hS {q : ClosedTail | q.2.val=0}=0 := by
    rw [closedTailMeasure,closedTailReal_embedding.comap_apply]
    apply le_antisymm _ (bot_le : (0:ℝ≥0∞)≤_)
    calc
      _ ≤ ((lam).prod (volume : Measure ℝ)) (univ ×ˢ ({0}:Set ℝ)) := by
        apply measure_mono
        rintro _ ⟨q,hq,rfl⟩
        exact ⟨trivial,hq⟩
      _ = 0 := by rw [Measure.prod_prod,Real.volume_singleton,mul_zero]
  rw [nativeMeasure,Measure.add_apply,
    Measure.map_apply (capPoint_isOpenEmbedding x d).continuous.measurable (zeroPoint_range_measurable x d),
    Measure.map_apply (closedTailPoint_continuous x d).measurable (zeroPoint_range_measurable x d),
    hc,ht,measure_empty,hz,zero_add]

#print axioms acceptedCap_measure
#print axioms nativeMeasure_negative
#print axioms nativeMeasure_positive
#print axioms nativeMeasure_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMeasure

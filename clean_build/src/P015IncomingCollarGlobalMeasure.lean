import P015IncomingCollarVolume

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41IncomingCollarGlobal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingPhysicalMeasure001
open SourceActualIncomingMetricWindows001
open GG41 GG41Original GG41Product GG41ProductMeasure GG41IncomingMeasure GG41CollarMeasure
open GG41IncomingCollarVolume
local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def incomingAcceptedTime (γ : ℝ) : Set (capAttachmentTimeOpen x d) := {s | s.val < γ}

theorem incomingAcceptedTime_measurable (γ : ℝ) : MeasurableSet (incomingAcceptedTime x d γ) :=
  (isOpen_lt continuous_subtype_val continuous_const).measurableSet

def incomingRawTimeMeasure (γ : ℝ) : Measure (capAttachmentTimeOpen x d) :=
  Measure.comap Subtype.val ((volume : Measure ℝ).restrict (Ioo 0 γ))

theorem incomingTime_measurableEmbedding :
    MeasurableEmbedding (Subtype.val : capAttachmentTimeOpen x d → ℝ) :=
  MeasurableEmbedding.subtype_coe (capAttachmentTimeOpen x d).isOpen.measurableSet

theorem incomingRawTimeMeasure_apply (γ : ℝ) (B : Set (capAttachmentTimeOpen x d))
    (hB : MeasurableSet B) :
    incomingRawTimeMeasure x d γ B =
      volume (Subtype.val '' (B ∩ incomingAcceptedTime x d γ)) := by
  rw [incomingRawTimeMeasure,(incomingTime_measurableEmbedding x d).comap_apply,
    Measure.restrict_apply ((incomingTime_measurableEmbedding x d).measurableSet_image.mpr hB)]
  congr 1
  ext s
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hs⟩
    exact ⟨t,⟨ht,hs.2⟩,rfl⟩
  · rintro ⟨t,⟨ht,hγ⟩,rfl⟩
    exact ⟨⟨t,ht,rfl⟩,t.property.1,hγ⟩

theorem incomingRawTimeMeasure_finite (γ : ℝ) : IsFiniteMeasure (incomingRawTimeMeasure x d γ) := by
  constructor
  rw [incomingRawTimeMeasure_apply x d γ univ MeasurableSet.univ]
  have hsub : Subtype.val '' (univ ∩ incomingAcceptedTime x d γ) ⊆ Ioo (0:ℝ) γ := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t.property.1,ht.2⟩
  apply lt_of_le_of_lt (measure_mono hsub)
  simp [Real.volume_Ioo]

theorem incomingCap_measurableEmbedding :
    MeasurableEmbedding (incomingAttachmentCapPoint x d) :=
  (incomingAttachmentCapPoint_isOpenEmbedding x d).measurableEmbedding

theorem incomingFixedParameter_at_product
    (i : IncomingChartIndex) (q : BoundaryCoord) (s : capAttachmentTimeOpen x d) :
    incomingFixedParameter x d i (originalProductCoordinates.symm (q,s.val)) =
      incomingAttachmentCapPoint x d ((incomingFixedBoundaryChart i).symm q,s) := by
  apply congrArg (incomingAttachmentCapPoint x d)
  apply Prod.ext
  · change (incomingFixedBoundaryChart i).symm
        (originalProductCoordinates (originalProductCoordinates.symm (q,s.val))).1 = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  · apply Subtype.ext
    change (incomingFixedParameterTime x d (originalProductCoordinates.symm (q,s.val))).val = s.val
    rw [incomingFixedParameterTime_value x d _ (by simpa using s.property)]
    exact congrArg Prod.snd (originalProductCoordinates.apply_symm_apply (q,s.val))

theorem incomingFixedParameter_image_product
    (i : IncomingChartIndex) (U : Set BoundaryCoord) (B : Set (capAttachmentTimeOpen x d)) :
    incomingFixedParameter x d i '' (originalProductCoordinates.symm '' (U ×ˢ (Subtype.val '' B))) =
      incomingAttachmentCapPoint x d '' (((incomingFixedBoundaryChart i).symm '' U) ×ˢ B) := by
  ext z
  constructor
  · rintro ⟨w,⟨⟨q,s⟩,⟨hq,hs⟩,rfl⟩,rfl⟩
    rcases hs with ⟨t,ht,rfl⟩
    exact ⟨((incomingFixedBoundaryChart i).symm q,t),⟨⟨q,hq,rfl⟩,ht⟩,
      (incomingFixedParameter_at_product x d i q t).symm⟩
  · rintro ⟨⟨y,t⟩,⟨⟨q,hq,rfl⟩,ht⟩,rfl⟩
    exact ⟨originalProductCoordinates.symm (q,t.val),⟨(q,t.val),⟨hq,⟨t,ht,rfl⟩⟩,rfl⟩,
      incomingFixedParameter_at_product x d i q t⟩

variable {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
  (hS : S.GeometryConditions) (hn : 0<n)

/-- Original native cap volume pulled back by the actual full collar embedding,
restricted to the unchanged accepted raw-time interval. -/
def incomingPulledCollarMeasure (γ : ℝ) : Measure (IncomingNativeProduct x d) :=
  (Measure.comap (incomingAttachmentCapPoint x d) (incomingActualMetricVolume x d S hn)).restrict
    (univ ×ˢ incomingAcceptedTime x d γ)

include hS in
theorem incomingPulledCollarMeasure_fixedRectangle
    (γ : ℝ) (hγ : γ ≤ incomingMetricUniformWidth x d)
    (i : IncomingChartIndex) (U : Set BoundaryCoord) (B : Set (capAttachmentTimeOpen x d))
    (hU : MeasurableSet U) (hB : MeasurableSet B)
    (hUt : U ⊆ (incomingFixedBoundaryChart i).target) :
    incomingPulledCollarMeasure x d S hn γ (((incomingFixedBoundaryChart i).symm '' U) ×ˢ B) =
      incomingBoundaryMeasure x d S hS hn ((incomingFixedBoundaryChart i).symm '' U) *
        incomingRawTimeMeasure x d γ B := by
  have hy : MeasurableSet ((incomingFixedBoundaryChart i).symm '' U) :=
    measurableSet_partialChart_image (incomingFixedBoundaryChart i).symm U hU hUt
  have hBt : MeasurableSet (B ∩ incomingAcceptedTime x d γ) :=
    hB.inter (incomingAcceptedTime_measurable x d γ)
  have hJ : MeasurableSet (Subtype.val '' (B ∩ incomingAcceptedTime x d γ)) :=
    (incomingTime_measurableEmbedding x d).measurableSet_image.mpr hBt
  have hJt : Subtype.val '' (B ∩ incomingAcceptedTime x d γ) ⊆ Ioo 0 (capAttachmentWidth x d) := by
    rintro _ ⟨t,ht,rfl⟩
    exact t.property
  have hJs : ∀ s ∈ Subtype.val '' (B ∩ incomingAcceptedTime x d γ),
      s < incomingMetricUniformWidth x d := by
    rintro _ ⟨t,ht,rfl⟩
    exact ht.2.trans_le hγ
  rw [incomingPulledCollarMeasure,Measure.restrict_apply (hy.prod hB)]
  have hset : (((incomingFixedBoundaryChart i).symm '' U) ×ˢ B) ∩
      (univ ×ˢ incomingAcceptedTime x d γ) =
      ((incomingFixedBoundaryChart i).symm '' U) ×ˢ (B ∩ incomingAcceptedTime x d γ) := by
    ext p
    simp only [mem_inter_iff,mem_prod,mem_univ,true_and,and_assoc]
  rw [hset,(incomingCap_measurableEmbedding x d).comap_apply,
    ← incomingFixedParameter_image_product x d i U (B ∩ incomingAcceptedTime x d γ)]
  rw [incomingActualMetricVolume_fixedRectangle x d S hS hn i U _ hU hJ hUt hJt hJs,
    incomingCylinderMeasure,Measure.prod_prod,incomingRawTimeMeasure_apply x d γ B hB]


include hS in
theorem incomingPulledCollarMeasure_restrict_fixed
    (γ : ℝ) (hγ : γ ≤ incomingMetricUniformWidth x d) (i : IncomingChartIndex) :
    (incomingPulledCollarMeasure x d S hn γ).restrict ((incomingFixedBoundaryChart i).source ×ˢ univ) =
      ((incomingBoundaryMeasure x d S hS hn).restrict (incomingFixedBoundaryChart i).source).prod
        (incomingRawTimeMeasure x d γ) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  letI := incomingRawTimeMeasure_finite x d γ
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let e := incomingFixedBoundaryChart i
  let U := e '' (A ∩ e.source)
  have hU : MeasurableSet U :=
    measurableSet_partialChart_image e _ (hA.inter e.open_source.measurableSet) inter_subset_right
  have hUt : U ⊆ e.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_source hy.2
  have hY : e.symm '' U = A ∩ e.source := by
    ext y
    constructor
    · rintro ⟨q,⟨z,hz,rfl⟩,rfl⟩
      simpa only [e.left_inv hz.2] using hz
    · intro hy
      exact ⟨e y,⟨y,hy,rfl⟩,e.left_inv hy.2⟩
  rw [Measure.restrict_apply (hA.prod hB),Measure.restrict_apply hA]
  have hset : (A ×ˢ B) ∩ (e.source ×ˢ univ) = (A ∩ e.source) ×ˢ B := by
    ext p
    simp only [mem_inter_iff,mem_prod,mem_univ,and_true]
    tauto
  change incomingPulledCollarMeasure x d S hn γ ((A ×ˢ B) ∩ (e.source ×ˢ univ)) = _
  rw [hset,← hY]
  exact incomingPulledCollarMeasure_fixedRectangle x d S hS hn γ hγ i U B hU hB hUt

include hS in
/-- The actual original native cap volume equals boundary volume times raw time
on the entire accepted collar. The finite original boundary cover includes every axis point. -/
theorem incomingPulledCollarMeasure_eq_product
    (γ : ℝ) (hγ : γ ≤ incomingMetricUniformWidth x d) :
    incomingPulledCollarMeasure x d S hn γ =
      (incomingBoundaryMeasure x d S hS hn).prod (incomingRawTimeMeasure x d γ) := by
  classical
  letI := incomingBoundaryMeasure_finite x d S hS hn
  letI := incomingRawTimeMeasure_finite x d γ
  let U := fun i : IncomingChartIndex => (incomingFixedBoundaryChart i).source ×ˢ
    (univ : Set (capAttachmentTimeOpen x d))
  have hlocal : ∀ i, (incomingPulledCollarMeasure x d S hn γ).restrict (U i) =
      ((incomingBoundaryMeasure x d S hS hn).prod (incomingRawTimeMeasure x d γ)).restrict (U i) := by
    intro i
    rw [show U i = (incomingFixedBoundaryChart i).source ×ˢ
      (univ : Set (capAttachmentTimeOpen x d)) from rfl,
      ← Measure.prod_restrict,Measure.restrict_univ]
    exact incomingPulledCollarMeasure_restrict_fixed x d S hS hn γ hγ i
  have hcover : (⋃ i, U i) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨i,hi⟩ := incomingFixedBoundaryChart_cover p.1
    exact mem_iUnion.mpr ⟨i,hi,mem_univ p.2⟩
  have h := Measure.restrict_iUnion_congr.mpr hlocal
  simpa only [hcover,Measure.restrict_univ] using h

include hS in
/-- The full canonical product pushes to the unchanged original cap-volume restriction. -/
theorem incomingActualMetricVolume_product_pushforward
    (γ : ℝ) (hγ : γ ≤ incomingMetricUniformWidth x d) :
    Measure.map (incomingAttachmentCapPoint x d)
        ((incomingBoundaryMeasure x d S hS hn).prod (incomingRawTimeMeasure x d γ)) =
      (incomingActualMetricVolume x d S hn).restrict
        (incomingAttachmentCapPoint x d '' (univ ×ˢ incomingAcceptedTime x d γ)) := by
  rw [← incomingPulledCollarMeasure_eq_product x d S hS hn γ hγ,
    incomingPulledCollarMeasure,(incomingCap_measurableEmbedding x d).restrict_comap,
    (incomingCap_measurableEmbedding x d).map_comap,
    Measure.restrict_restrict (incomingCap_measurableEmbedding x d).measurableSet_range,
    inter_eq_right.mpr (image_subset_range _ _)]

#print axioms incomingPulledCollarMeasure_fixedRectangle
#print axioms incomingPulledCollarMeasure_eq_product
#print axioms incomingActualMetricVolume_product_pushforward

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41IncomingCollarGlobal

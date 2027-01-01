import P015OutgoingPhysicalCollarMeasure
import P015SameIncomingCollarMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OriginalClockMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG41Original GG41Product GG41ProductMeasure GG41OutgoingPhysicalMeasure
open GG41IncomingMeasure GG41CollarMeasure GG41IncomingCollarGlobal

/-- Raw translation carries the exact product-band restriction to its translated
band. Its length and its original boundary factor are unchanged. -/
theorem rawTranslate_restricted_product {Y : Type*} [MeasurableSpace Y]
    (σ : Measure Y) [SFinite σ] (a β : ℝ) :
    Measure.map (rawTranslate a : Y × ℝ → Y × ℝ)
      ((σ.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo 0 β)) =
    (σ.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo a (a+β)) := by
  have hpre : (rawTranslate a : Y × ℝ → Y × ℝ) ⁻¹' (univ ×ˢ Ioo a (a+β)) =
      univ ×ˢ Ioo 0 β := by
    ext p
    change (True ∧ a<p.2+a ∧ p.2+a<a+β) ↔ (True ∧ 0<p.2 ∧ p.2<β)
    constructor <;> rintro ⟨_,h₀,h₁⟩ <;> refine ⟨trivial,?_,?_⟩ <;> linarith
  have hV : MeasurableSet ((univ : Set Y) ×ˢ Ioo a (a+β)) :=
    MeasurableSet.univ.prod measurableSet_Ioo
  have h := Measure.restrict_map (rawTranslate_measurePreserving σ a).measurable
    hV (μ := σ.prod (volume : Measure ℝ))
  rw [rawTranslate_map,hpre] at h
  exact h.symm

theorem outgoingRawTimeProduct_originalClock_restriction {Y : Type*} [MeasurableSpace Y]
    (σ : Measure Y) [SFinite σ] (β : ℝ) :
    Measure.map (fun p : Y × outgoingSmallTime β => (p.1,2+p.2.val))
      (σ.prod (outgoingAcceptedRawTimeMeasure β)) =
    (σ.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo 2 (2+β)) := by
  letI := outgoingAcceptedRawTimeMeasure_finite β
  let f : Y × outgoingSmallTime β → Y × ℝ := Prod.map id Subtype.val
  have hf : Measurable f := measurable_id.prodMap (outgoingAcceptedTime_measurableEmbedding β).measurable
  have hraw : Measure.map f (σ.prod (outgoingAcceptedRawTimeMeasure β)) =
      (σ.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo 0 β) := by
    rw [show f = Prod.map (id : Y → Y) (Subtype.val : outgoingSmallTime β → ℝ) from rfl,
      ← Measure.map_prod_map _ _ measurable_id (outgoingAcceptedTime_measurableEmbedding β).measurable,
      Measure.map_id,outgoingAcceptedRawTimeMeasure_map,← Measure.prod_restrict,Measure.restrict_univ]
  have he : (fun p : Y × outgoingSmallTime β => (p.1,2+p.2.val)) = rawTranslate 2 ∘ f := by
    funext p
    exact Prod.ext rfl (add_comm 2 p.2.val)
  rw [he,← Measure.map_map (rawTranslate_measurePreserving σ 2).measurable hf,hraw,
    rawTranslate_restricted_product]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem incomingRawTimeMeasure_original_range (γ : ℝ) (hγ : γ≤capAttachmentWidth x d) :
    Measure.map (Subtype.val : capAttachmentTimeOpen x d → ℝ) (incomingRawTimeMeasure x d γ) =
      (volume : Measure ℝ).restrict (Ioo 0 γ) := by
  ext A hA
  rw [Measure.map_apply (incomingTime_measurableEmbedding x d).measurable hA,
    incomingRawTimeMeasure_apply x d γ _ ((incomingTime_measurableEmbedding x d).measurable hA),
    Measure.restrict_apply hA]
  congr 1
  ext t
  constructor
  · rintro ⟨s,⟨ha,hg⟩,rfl⟩
    exact ⟨ha,s.property.1,hg⟩
  · rintro ⟨ha,h₀,h₁⟩
    exact ⟨⟨t,h₀,h₁.trans_le hγ⟩,⟨ha,h₁⟩,rfl⟩

theorem incomingRawTimeProduct_originalClock_restriction {Y : Type*} [MeasurableSpace Y]
    (σ : Measure Y) [SFinite σ] (γ : ℝ) (hγ : γ≤capAttachmentWidth x d) :
    Measure.map (fun p : Y × capAttachmentTimeOpen x d => (p.1,2+p.2.val))
      (σ.prod (incomingRawTimeMeasure x d γ)) =
    (σ.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo 2 (2+γ)) := by
  letI := incomingRawTimeMeasure_finite x d γ
  let f : Y × capAttachmentTimeOpen x d → Y × ℝ := Prod.map id Subtype.val
  have hf : Measurable f := measurable_id.prodMap (incomingTime_measurableEmbedding x d).measurable
  have hraw : Measure.map f (σ.prod (incomingRawTimeMeasure x d γ)) =
      (σ.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo 0 γ) := by
    rw [show f = Prod.map (id : Y → Y) (Subtype.val : capAttachmentTimeOpen x d → ℝ) from rfl,
      ← Measure.map_prod_map _ _ measurable_id (incomingTime_measurableEmbedding x d).measurable,
      Measure.map_id,incomingRawTimeMeasure_original_range x d γ hγ,
      ← Measure.prod_restrict,Measure.restrict_univ]
  have he : (fun p : Y × capAttachmentTimeOpen x d => (p.1,2+p.2.val)) = rawTranslate 2 ∘ f := by
    funext p
    exact Prod.ext rfl (add_comm 2 p.2.val)
  rw [he,← Measure.map_map (rawTranslate_measurePreserving σ 2).measurable hf,hraw,
    rawTranslate_restricted_product]

universe u
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hn : 0<n) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

theorem sameOutgoingBoundaryProduct_originalClock_restriction :
    Measure.map (fun p : OutgoingBoundary x d n × outgoingSmallTime B.gamma => (p.1,2+p.2.val))
      ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)) =
    ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
      (univ ×ˢ Ioo 2 (2+B.gamma)) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  exact outgoingRawTimeProduct_originalClock_restriction _ B.gamma

theorem sameOutgoingPhysicalBoundaryProduct_originalClock_restriction :
    Measure.map (fun p : UnitS3 × outgoingSmallTime B.gamma => (p.1,2+p.2.val))
      ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)) =
    ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
      (univ ×ˢ Ioo 2 (2+B.gamma)) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  letI : SFinite (outgoingPhysicalBoundaryMeasure x d n S hn anchor B) := by
    unfold outgoingPhysicalBoundaryMeasure
    unfold KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure.normalizedCoverMeasure
    infer_instance
  exact outgoingRawTimeProduct_originalClock_restriction _ B.gamma

theorem sameIncomingBoundaryProduct_originalClock_restriction (hS : S.GeometryConditions) :
    Measure.map (fun p : UnitS3 × capAttachmentTimeOpen x d => (p.1,2+p.2.val))
      ((incomingBoundaryMeasure x d S hS hn).prod (incomingRawTimeMeasure x d B.gamma)) =
    ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
      (univ ×ˢ Ioo 2 (2+B.gamma)) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  exact incomingRawTimeProduct_originalClock_restriction x d _ B.gamma B.gamma_lt_width.le

theorem sameIncomingPhysicalBoundaryProduct_originalClock_restriction (hS : S.GeometryConditions) :
    Measure.map (fun p : UnitS3 × capAttachmentTimeOpen x d => (p.1,2+p.2.val))
      ((incomingPhysicalBoundaryMeasure x d S hS hn).prod (incomingRawTimeMeasure x d B.gamma)) =
    ((incomingPhysicalBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
      (univ ×ˢ Ioo 2 (2+B.gamma)) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  letI : SFinite (incomingPhysicalBoundaryMeasure x d S hS hn) := by
    unfold incomingPhysicalBoundaryMeasure
    unfold KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure.normalizedCoverMeasure
    infer_instance
  exact incomingRawTimeProduct_originalClock_restriction x d _ B.gamma B.gamma_lt_width.le

#print axioms sameOutgoingBoundaryProduct_originalClock_restriction
#print axioms sameOutgoingPhysicalBoundaryProduct_originalClock_restriction
#print axioms sameIncomingBoundaryProduct_originalClock_restriction
#print axioms sameIncomingPhysicalBoundaryProduct_originalClock_restriction

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OriginalClockMeasure

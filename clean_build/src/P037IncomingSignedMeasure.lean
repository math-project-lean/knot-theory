import P037IncomingAcceptedMeasure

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
local notation "Win" => UnitS3 × Ioo (-B.gamma) B.gamma
local notation "lam" => incomingBoundaryMeasure x d S hS hn
local notation "R" => tailPoint x d
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩

theorem negativePoint_tail (q : Raw) :
    negativePoint x d n hn S anchor B q =
      R (q.1,⟨-q.2.val,neg_lt_neg (q.2.property.2.trans B.gamma_lt_width)⟩) :=
  actual_native_seam x d n (acceptedOriginalParameter x d n hn S anchor B q)

theorem negativePoint_range : range (negativePoint x d n hn S anchor B) =
    R '' {q : ActualIncomingTail x d | q.2.val ∈ Ioo (-B.gamma) 0} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨(q.1,⟨-q.2.val,neg_lt_neg (q.2.property.2.trans B.gamma_lt_width)⟩),
      ⟨neg_lt_neg q.2.property.2,neg_lt_zero.mpr q.2.property.1⟩,?_⟩
    exact (negativePoint_tail x d n hn S anchor B q).symm
  · rintro ⟨q,hq,rfl⟩
    let p : Raw := (q.1,⟨-q.2.val,neg_pos.mpr hq.2,by linarith [hq.1]⟩)
    refine ⟨p,?_⟩
    rw [negativePoint_tail]
    apply congrArg R
    exact Prod.ext rfl (Subtype.ext (neg_neg q.2.val))

theorem zeroPoint_range : range (zeroPoint x d) =
    R '' {q : ActualIncomingTail x d | q.2.val=0} := by
  ext p
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨closedTailInclusion x d (y,⟨(0:ℝ),by simp⟩),rfl,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨q.1,?_⟩
    apply congrArg R
    exact Prod.ext rfl (Subtype.ext hq.symm)

def signedParameter (q : Win) : N :=
  R (q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property.1⟩)

theorem signedParameter_openEmbedding : IsOpenEmbedding (signedParameter x d n hn S anchor B) := by
  apply (tailPoint_isOpenEmbedding x d).comp
  apply IsOpenEmbedding.of_comp (fun q : Win =>
    (q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property.1⟩) : Win → ActualIncomingTail x d)
    (IsOpenEmbedding.id.prodMap (outwardTime x d).isOpen.isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal

theorem signedParameter_range : range (signedParameter x d n hn S anchor B) =
    R '' {q : ActualIncomingTail x d | q.2.val ∈ Ioo (-B.gamma) B.gamma} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨(q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property.1⟩),q.2.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(q.1,⟨q.2.val,hq⟩),rfl⟩

theorem signedParameter_partition : range (signedParameter x d n hn S anchor B) =
    (range (negativePoint x d n hn S anchor B) ∪ range (zeroPoint x d)) ∪
      range (positivePoint x d n hn S anchor B) := by
  rw [signedParameter_range,negativePoint_range,zeroPoint_range,positivePoint_range,
    ←Set.image_union,←Set.image_union]
  congr 1
  ext q
  change (-B.gamma<q.2.val ∧ q.2.val<B.gamma) ↔
    ((-B.gamma<q.2.val ∧ q.2.val<0) ∨ q.2.val=0) ∨ (0<q.2.val ∧ q.2.val<B.gamma)
  constructor
  · rintro ⟨hl,hu⟩
    rcases lt_trichotomy q.2.val 0 with h | h | h
    · exact Or.inl (Or.inl ⟨hl,h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h,hu⟩
  · have hp : 0<B.gamma := B.gamma_pos
    rintro ((⟨hl,hu⟩ | hz) | ⟨hl,hu⟩) <;> constructor <;> linarith

private theorem tail_images_disjoint (A C : Set (ActualIncomingTail x d)) (h : Disjoint A C) :
    Disjoint (R '' A) (R '' C) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨c,hc,hca⟩
  exact Set.disjoint_left.mp h ha ((tailPoint_isOpenEmbedding x d).injective hca ▸ hc)

theorem nativeMeasure_signed :
    (nativeMeasure x d n hn S hS).restrict (range (signedParameter x d n hn S anchor B)) =
      Measure.map (negativePoint x d n hn S anchor B) (rawMeasure lam B.gamma) +
        Measure.map (positivePoint x d n hn S anchor B) (rawMeasure lam B.gamma) := by
  have hdis₁ : Disjoint (range (negativePoint x d n hn S anchor B)) (range (zeroPoint x d)) := by
    rw [negativePoint_range,zeroPoint_range]
    apply tail_images_disjoint x d
    apply Set.disjoint_left.mpr
    intro q hq hz
    exact (lt_irrefl (0:ℝ)) (hz ▸ hq.2)
  have hdis₂ : Disjoint
      (range (negativePoint x d n hn S anchor B) ∪ range (zeroPoint x d))
      (range (positivePoint x d n hn S anchor B)) := by
    rw [negativePoint_range,zeroPoint_range,positivePoint_range,←Set.image_union]
    apply tail_images_disjoint x d
    apply Set.disjoint_left.mpr
    rintro q (hq | hz) hp
    · exact (not_lt_of_ge hp.1.le) hq.2
    · exact (lt_irrefl (0:ℝ)) (hz ▸ hp.1)
  have hz : (nativeMeasure x d n hn S hS).restrict (range (zeroPoint x d))=0 :=
    Measure.restrict_eq_zero.mpr (nativeMeasure_zero x d n hn S hS)
  rw [signedParameter_partition,Measure.restrict_union hdis₂ (positivePoint_range_measurable x d n hn S anchor B),
    Measure.restrict_union hdis₁ (zeroPoint_range_measurable x d),hz,add_zero,
    nativeMeasure_negative x d n hn S anchor B hS,nativeMeasure_positive x d n hn S anchor B hS]

/-- Exact unscaled full-boundary product on the entire signed auxiliary collar,
including its null zero seam and its original inward raw-time reflection. -/
theorem nativeMeasure_signed_product :
    (nativeMeasure x d n hn S hS).restrict (range (signedParameter x d n hn S anchor B)) =
      Measure.map (signedParameter x d n hn S anchor B)
        (Measure.comap (realMap (-B.gamma) B.gamma) ((lam).prod (volume : Measure ℝ))) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  have hm := (signedParameter_openEmbedding x d n hn S anchor B).continuous.measurable
  rw [nativeMeasure_signed,←signed_time_product lam B.gamma B.gamma_pos,
    Measure.map_add _ _ hm,
    Measure.map_map hm (negativeAccepted_measurable B.gamma B.gamma_pos),
    Measure.map_map hm (positiveAccepted_measurable B.gamma B.gamma_pos)]
  congr 1
  congr 1
  funext q
  exact negativePoint_tail x d n hn S anchor B q

#print axioms nativeMeasure_signed_product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMeasure

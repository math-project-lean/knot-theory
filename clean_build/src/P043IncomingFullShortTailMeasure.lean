import P043ShortTailMeasure
import P037IncomingPhysicalSignedMeasure
import P037IncomingShortAtlas
import P039ActualCapMeasure

/-! Exact original incoming auxiliary measure on the whole short tail.
The negative collar and the complete nonnegative product half-line are
read from the same original seam measure and are disjoint. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Topology MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingFullShortTailMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingPhysicalMeasure001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41IncomingMeasure
open Geometry.GG41IncomingCollarGlobal Geometry.GG41IncomingPhysicalMeasure
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingMeasure P037WindowMeasure
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local notation "N" => ActualIncomingNativeCap x d
local notation "Raw" => UnitS3×Ioo (0:ℝ) B.gamma
local notation "Tail" => UnitS3×Ioi (-B.gamma)
local notation "P" => P037IncomingShort.shortTailPoint x d B.gamma B.gamma_lt_width.le
local notation "lam" => incomingBoundaryMeasure x d S hS hn
local notation "NM" => nativeMeasure x d n hn S hS
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩

theorem closed_range : range (closedTailPoint x d)=(range (capPoint x d))ᶜ := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact closedTailPoint_not_cap x d q
  · intro hp
    have h : p∈range (capPoint x d)∪range (tailPoint x d) := by rw [cap_tail_cover];trivial
    rcases h with hc|⟨q,rfl⟩
    · exact (hp hc).elim
    · by_cases hq : 0≤q.2.val
      · exact ⟨(q.1,⟨q.2.val,hq⟩),rfl⟩
      · have hm : q∈range (productLeg x d) := by rw [productLeg_range];exact lt_of_not_ge hq
        obtain ⟨z,rfl⟩ := hm
        exact (hp ⟨incomingAttachmentCapPoint x d z,
          (cap_tail_exact x d _ _).mpr ⟨z,rfl,rfl⟩⟩).elim

theorem closed_range_measurable : MeasurableSet (range (closedTailPoint x d)) := by
  rw [closed_range]
  exact (capPoint_isOpenEmbedding x d).isOpen_range.measurableSet.compl

theorem nativeMeasure_closedTail :
    (NM).restrict (range (closedTailPoint x d))=
      Measure.map (closedTailPoint x d) (closedTailMeasure x d n hn S hS) := by
  have hc : (capPoint x d)⁻¹' range (closedTailPoint x d)=∅ := by
    ext a
    constructor
    · rintro ⟨q,hq⟩
      exact (closedTailPoint_not_cap x d q ⟨a,hq.symm⟩).elim
    · exact False.elim
  have ht : (closedTailPoint x d)⁻¹' range (closedTailPoint x d)=univ := by
    ext q
    simp only [mem_preimage,mem_range_self,mem_univ]
  rw [nativeMeasure,Measure.restrict_add,
    Measure.restrict_map (capPoint_isOpenEmbedding x d).continuous.measurable (closed_range_measurable x d),
    Measure.restrict_map (closedTailPoint_continuous x d).measurable (closed_range_measurable x d),
    hc,ht,Measure.restrict_empty,Measure.map_zero,zero_add,Measure.restrict_univ]

theorem short_negative (q : Raw) :
    P (P043ShortTailMeasure.negative B.gamma q)=negativePoint x d n hn S anchor B q := by
  rw [negativePoint_tail]
  rfl

theorem short_nonnegative (q : ClosedTail) :
    P (P043ShortTailMeasure.nonnegative B.gamma B.gamma_pos q)=closedTailPoint x d q := rfl

theorem short_range : range P=
    range (negativePoint x d n hn S anchor B)∪range (closedTailPoint x d) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    by_cases hq : q.2.val<0
    · let a : Raw := (q.1,⟨-q.2.val,neg_pos.mpr hq,by
        have h:=q.2.property
        change -B.gamma<q.2.val at h
        linarith only [h]⟩)
      left
      refine ⟨a,?_⟩
      rw [←short_negative x d n hn S anchor B]
      apply congrArg P
      exact Prod.ext rfl (Subtype.ext (neg_neg q.2.val))
    · exact Or.inr ⟨(q.1,⟨q.2.val,le_of_not_gt hq⟩),rfl⟩
  · rintro (⟨q,rfl⟩|⟨q,rfl⟩)
    · exact ⟨P043ShortTailMeasure.negative B.gamma q,short_negative x d n hn S anchor B q⟩
    · exact ⟨P043ShortTailMeasure.nonnegative B.gamma B.gamma_pos q,rfl⟩

theorem short_partition_disjoint :
    Disjoint (range (negativePoint x d n hn S anchor B)) (range (closedTailPoint x d)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨q,hq⟩
  exact closedTailPoint_not_cap x d q ⟨acceptedCap x d n hn S anchor B a,hq.symm⟩

theorem nativeMeasure_shortTail :
    (NM).restrict (range P)=
      Measure.map P (P043ShortTailMeasure.shortMeasure lam B.gamma) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  have hp : Measurable P := (P037IncomingShort.shortTailPoint_isOpenEmbedding
    x d B.gamma B.gamma_lt_width.le).continuous.measurable
  rw [short_range,Measure.restrict_union (short_partition_disjoint x d n hn S anchor B)
      (closed_range_measurable x d),nativeMeasure_negative,nativeMeasure_closedTail,
    ←P043ShortTailMeasure.short_time_product lam B.gamma B.gamma_pos,
    Measure.map_add _ _ hp,
    Measure.map_map hp (P043ShortTailMeasure.negative_measurable (Y:=UnitS3) B.gamma),
    Measure.map_map hp (P043ShortTailMeasure.nonnegative_measurable (Y:=UnitS3) B.gamma B.gamma_pos)]
  rw [show P∘P043ShortTailMeasure.negative B.gamma=negativePoint x d n hn S anchor B from
      funext (short_negative x d n hn S anchor B),
    show P∘P043ShortTailMeasure.nonnegative B.gamma B.gamma_pos=closedTailPoint x d from rfl]
  rfl

theorem physicalNativeMeasure_shortTail :
    (P039ActualCapMeasure.Incoming.physicalNativeMeasure x d n hn S hS).restrict (range P)=
      Measure.map P ((n:ℝ≥0∞)⁻¹ • P043ShortTailMeasure.shortMeasure lam B.gamma) := by
  rw [P039ActualCapMeasure.Incoming.physicalNativeMeasure,Measure.restrict_smul,
    nativeMeasure_shortTail]
  exact (Measure.map_smul _
    (P037IncomingShort.shortTailPoint_isOpenEmbedding x d B.gamma B.gamma_lt_width.le).continuous.measurable.aemeasurable).symm

#print axioms nativeMeasure_shortTail
#print axioms physicalNativeMeasure_shortTail
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingFullShortTailMeasure

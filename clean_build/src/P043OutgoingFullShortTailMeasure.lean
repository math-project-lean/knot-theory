import P043ShortTailMeasure
import GG40ActualOutgoingSignedPhysicalMeasure
import GG40ActualOutgoingSignedSmoothZero
import P039ActualCapMeasure

/-! Exact original outgoing auxiliary measure on the whole short tail.
The retained cap contributes its already identified negative collar;
the original closed end contributes the full Lebesgue half-line. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
open Set Function Topology MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingFullShortTailMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01 Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary P037WindowMeasure
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local notation "Boundary" => originalFullBoundary x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Raw" => Boundary×Ioo (0:ℝ) B.gamma
local notation "Tail" => Boundary×Ioi (-B.gamma)
local notation "P" => actualGG40SignedTailPosting x d n hn S anchor B
local notation "Neg" => actualGG40NegativeWindowPoint x d n B.gamma B.gamma_lt_width.le hn
local notation "Eout" => actualOutgoingNativeClosedTailMap x d n hn
local notation "Ccore" => actualOutgoingNativeClosedCoreMap x d n hn
local notation "Z" => actualOutgoingNativeBoundaryZero x d n hn
local notation "lam" => sameOutgoingBoundaryMeasure x d n S hn anchor B
local notation "NM" => actualGG40NativeSeamMeasure x d n hn S anchor B
local instance : MeasurableSpace Boundary := borel _
local instance : BorelSpace Boundary := ⟨rfl⟩
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

theorem raw_product : rawMeasure lam B.gamma=
    (lam).prod (outgoingAcceptedRawTimeMeasure B.gamma) := by
  apply (realMap_embedding (Y:=Boundary) 0 B.gamma).map_injective
  rw [rawMeasure,(realMap_embedding (Y:=Boundary) 0 B.gamma).map_comap,realMap_range]
  exact (sameOutgoingBoundaryProduct_fullCylinder_restriction x d n S hn anchor B).symm

theorem nativeMeasure_closedTail :
    (NM).restrict (range Eout)=Measure.map Eout (actualGG40TailNativeMeasure x d n hn S anchor B) := by
  have hC : Measurable Ccore :=
    (actualOutgoingNativeClosedCoreMap_isClosedEmbedding x d n hn).isEmbedding.continuous.measurable
  have hE : Measurable Eout :=
    (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isEmbedding.continuous.measurable
  have hEm : MeasurableSet (range Eout) :=
    (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isClosed_range.measurableSet
  have hZm : MeasurableSet (range Z) :=
    (actualOutgoingNativeBoundaryZero_compact x d n hn).isClosed.measurableSet
  have hzero : Measure.map Ccore B.sigma (range Z)=0 := by
    have h := actualGG40NativeSeamMeasure_zero x d n hn S anchor B
    rw [actualGG40NativeSeamMeasure,Measure.add_apply] at h
    exact (add_eq_zero.mp h).1
  have hsub : Ccore⁻¹' range Eout⊆Ccore⁻¹' range Z := by
    intro a ha
    have h : Ccore a∈range Ccore∩range Eout := ⟨mem_range_self a,ha⟩
    rwa [actualOutgoingNativeCore_closedTail_inter] at h
  have hcore : (Measure.map Ccore B.sigma).restrict (range Eout)=0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [Measure.map_apply hC hEm]
    apply measure_mono_null hsub
    rwa [Measure.map_apply hC hZm] at hzero
  have ht : Eout⁻¹' range Eout=univ := by
    ext q
    simp only [mem_preimage,mem_range_self,mem_univ]
  rw [actualGG40NativeSeamMeasure,Measure.restrict_add,hcore,zero_add,
    Measure.restrict_map hE hEm,ht,Measure.restrict_univ]

theorem short_negative (q : Raw) :
    P (P043ShortTailMeasure.negative B.gamma q)=Neg q := rfl

theorem short_nonnegative (q : OriginalOutgoingNativeClosedTail x d n) :
    P (P043ShortTailMeasure.nonnegative B.gamma B.gamma_pos q)=Eout q := rfl

theorem short_range : range P=range Neg∪range Eout := by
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
    · exact ⟨P043ShortTailMeasure.negative B.gamma q,rfl⟩
    · exact ⟨P043ShortTailMeasure.nonnegative B.gamma B.gamma_pos q,rfl⟩

theorem short_partition_disjoint : Disjoint (range Neg) (range Eout) := by
  apply Set.disjoint_left.mpr
  rintro p hp ⟨q,hq⟩
  have h : Eout q∈range Neg := hq.symm ▸ hp
  change q∈Eout⁻¹' range Neg at h
  rw [actualGG40NegativeWindow_tail_preimage] at h
  exact h

include hS in
theorem nativeMeasure_shortTail :
    (NM).restrict (range P)=Measure.map P (P043ShortTailMeasure.shortMeasure lam B.gamma) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  have hp : Measurable P :=
    (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B).continuous.measurable
  have hEm : MeasurableSet (range Eout) :=
    (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isClosed_range.measurableSet
  rw [short_range,Measure.restrict_union (short_partition_disjoint x d n hn S anchor B) hEm,
    actualGG40NativeSeamMeasure_negative x d n hn S anchor B hS,nativeMeasure_closedTail,
    ←raw_product x d n hn S anchor B,
    ←P043ShortTailMeasure.short_time_product lam B.gamma B.gamma_pos,
    Measure.map_add _ _ hp,
    Measure.map_map hp (P043ShortTailMeasure.negative_measurable (Y:=Boundary) B.gamma),
    Measure.map_map hp (P043ShortTailMeasure.nonnegative_measurable (Y:=Boundary) B.gamma B.gamma_pos)]
  rw [show P∘P043ShortTailMeasure.negative B.gamma=Neg from rfl,
    show P∘P043ShortTailMeasure.nonnegative B.gamma B.gamma_pos=Eout from rfl]
  rfl

include hS in
theorem physicalNativeMeasure_shortTail :
    (P039ActualCapMeasure.Outgoing.physicalNativeMeasure x d n hn S anchor B).restrict (range P)=
      Measure.map P ((n:ℝ≥0∞)⁻¹ • P043ShortTailMeasure.shortMeasure lam B.gamma) := by
  rw [P039ActualCapMeasure.Outgoing.physicalNativeMeasure,Measure.restrict_smul,
    nativeMeasure_shortTail x d n hn S anchor B hS]
  exact (Measure.map_smul _
    (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B).continuous.measurable.aemeasurable).symm

#print axioms nativeMeasure_shortTail
#print axioms physicalNativeMeasure_shortTail
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingFullShortTailMeasure

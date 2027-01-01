import P037IncomingCapFiniteMeasure
import P037IncomingCapAction
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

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
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingBallNative001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41IncomingMeasure
open Geometry.GG41IncomingCollarGlobal Geometry.GG41IncomingPhysicalMeasure
open P037IncomingAuxiliary P037IncomingGeometry
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local notation "N" => ActualIncomingNativeCap x d
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩

abbrev ClosedTail := UnitS3 × Ici (0:ℝ)

def closedTailInclusion (q : ClosedTail) : ActualIncomingTail x d :=
  (q.1,⟨q.2.val,(neg_lt_zero.mpr (capAttachmentWidth_pos x d)).trans_le q.2.property⟩)

def closedTailPoint (q : ClosedTail) : N := tailPoint x d (closedTailInclusion x d q)

theorem closedTailPoint_continuous : Continuous (closedTailPoint x d) :=
  (tailPoint_isOpenEmbedding x d).continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

theorem closedTailPoint_height (q : ClosedTail) :
    endHeight x d (closedTailPoint x d q)=q.2.val := by
  rw [closedTailPoint,endHeight_tail]
  exact max_eq_right q.2.property

def closedTailReal (q : ClosedTail) : UnitS3 × ℝ := (q.1,q.2.val)

theorem closedTailReal_embedding : MeasurableEmbedding closedTailReal :=
  MeasurableEmbedding.prodMap
    (hg := (MeasurableEmbedding.id : MeasurableEmbedding (id : UnitS3 → UnitS3)))
    (hf := MeasurableEmbedding.subtype_coe isClosed_Ici.measurableSet)

def closedTailMeasure : Measure ClosedTail :=
  Measure.comap closedTailReal ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ))

/-- The original native cap volume plus the original full-boundary outward
product. Their supports meet only at the true zero seam, with no cap mass there. -/
def nativeMeasure : Measure N :=
  Measure.map (capPoint x d) (incomingActualMetricVolume x d S hn) +
    Measure.map (closedTailPoint x d) (closedTailMeasure x d n hn S hS)

theorem closedTailPoint_not_cap (q : ClosedTail) :
    closedTailPoint x d q ∉ range (capPoint x d) := by
  rintro ⟨a,ha⟩
  exact true_outward_not_cap x d a (closedTailInclusion x d q) q.2.property ha

theorem nativeMeasure_cap :
    (nativeMeasure x d n hn S hS).restrict (range (capPoint x d)) =
      Measure.map (capPoint x d) (incomingActualMetricVolume x d S hn) := by
  have hset := (capPoint_isOpenEmbedding x d).isOpen_range.measurableSet
  have hpre : closedTailPoint x d ⁻¹' range (capPoint x d)=∅ := by
    ext q
    exact ⟨fun h => (closedTailPoint_not_cap x d q h).elim,False.elim⟩
  have hcap : capPoint x d ⁻¹' range (capPoint x d)=univ := by
    ext q;simp only [mem_preimage,mem_range_self,mem_univ]
  rw [nativeMeasure,Measure.restrict_add,
    Measure.restrict_map (capPoint_isOpenEmbedding x d).continuous.measurable hset,
    Measure.restrict_map (closedTailPoint_continuous x d).measurable hset,
    hpre,hcap,Measure.restrict_empty,Measure.map_zero,add_zero,Measure.restrict_univ]

include B in
theorem nativeMeasure_compact_finite (K : Set N) (hK : IsCompact K) :
    nativeMeasure x d n hn S hS K < ∞ := by
  letI := originalCapVolume_finite x d n hn S anchor B hS
  letI := incomingBoundaryMeasure_finite x d S hS hn
  obtain ⟨M,hM⟩ := (hK.image (endHeight_continuous x d)).bddAbove
  have hb : closedTailReal '' (closedTailPoint x d ⁻¹' K) ⊆
      (univ : Set UnitS3) ×ˢ Icc 0 (max M 0) := by
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨trivial,q.2.property,?_⟩
    change q.2.val ≤ max M 0
    rw [←closedTailPoint_height x d q]
    exact (hM ⟨closedTailPoint x d q,hq,rfl⟩).trans (le_max_left _ _)
  have ht : closedTailMeasure x d n hn S hS (closedTailPoint x d ⁻¹' K)<∞ := by
    rw [closedTailMeasure,closedTailReal_embedding.comap_apply]
    apply lt_of_le_of_lt (measure_mono hb)
    rw [Measure.prod_prod]
    apply ENNReal.mul_lt_top (measure_lt_top _ univ)
    simp [Real.volume_Icc]
  rw [nativeMeasure,Measure.add_apply,
    Measure.map_apply (capPoint_isOpenEmbedding x d).continuous.measurable hK.isClosed.measurableSet,
    Measure.map_apply (closedTailPoint_continuous x d).measurable hK.isClosed.measurableSet]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,ht⟩

include B in
theorem nativeMeasure_finiteOnCompacts : IsFiniteMeasureOnCompacts (nativeMeasure x d n hn S hS) :=
  ⟨fun K hK => nativeMeasure_compact_finite x d n hn S anchor B hS K hK⟩

include B in
theorem nativeMeasure_locallyFinite : IsLocallyFiniteMeasure (nativeMeasure x d n hn S hS) := by
  letI := nativeMeasure_finiteOnCompacts x d n hn S anchor B hS
  infer_instance

include B in
theorem nativeMeasure_sigmaFinite : SigmaFinite (nativeMeasure x d n hn S hS) := by
  letI := nativeMeasure_finiteOnCompacts x d n hn S anchor B hS
  infer_instance

/-- Physical volume retains the actual original branched n-fold projection. -/
def physicalMeasure : Measure N :=
  normalizedCoverMeasure n (physicalProjection x d n) (nativeMeasure x d n hn S hS)

theorem physicalProjection_compact_preimage (K : Set N) (hK : IsCompact K) :
    IsCompact (physicalProjection x d n ⁻¹' K) := by
  obtain ⟨M,hM⟩ := (hK.image (endHeight_continuous x d)).bddAbove
  apply (endHeight_sublevel_compact x d M).of_isClosed_subset
    (hK.isClosed.preimage (physicalProjection_continuous x d n))
  intro p hp
  change endHeight x d p ≤ M
  rw [←physicalProjection_height x d n p]
  exact hM ⟨physicalProjection x d n p,hp,rfl⟩

include B in
theorem physicalMeasure_compact_finite (K : Set N) (hK : IsCompact K) :
    physicalMeasure x d n hn S hS K < ∞ := by
  have hp := nativeMeasure_compact_finite x d n hn S anchor B hS
    (physicalProjection x d n ⁻¹' K) (physicalProjection_compact_preimage x d n K hK)
  have hs : (n : ℝ≥0∞)⁻¹<∞ := ENNReal.inv_lt_top.mpr (by exact_mod_cast hn)
  rw [physicalMeasure,normalizedCoverMeasure,Measure.smul_apply,
    Measure.map_apply (physicalProjection_continuous x d n).measurable hK.isClosed.measurableSet]
  exact ENNReal.mul_lt_top hs hp

include B in
theorem physicalMeasure_finiteOnCompacts : IsFiniteMeasureOnCompacts (physicalMeasure x d n hn S hS) :=
  ⟨fun K hK => physicalMeasure_compact_finite x d n hn S anchor B hS K hK⟩

include B in
theorem physicalMeasure_locallyFinite : IsLocallyFiniteMeasure (physicalMeasure x d n hn S hS) := by
  letI := physicalMeasure_finiteOnCompacts x d n hn S anchor B hS
  infer_instance

include B in
theorem physicalMeasure_sigmaFinite : SigmaFinite (physicalMeasure x d n hn S hS) := by
  letI := physicalMeasure_finiteOnCompacts x d n hn S anchor B hS
  infer_instance

#print axioms nativeMeasure_cap
#print axioms nativeMeasure_locallyFinite
#print axioms nativeMeasure_sigmaFinite
#print axioms physicalMeasure_locallyFinite
#print axioms physicalMeasure_sigmaFinite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMeasure

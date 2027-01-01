import P043IncomingPhysicalMeasurePieces


/-! The actual incoming physical auxiliary measure restricts to the
original cap volume. The projected closed tail remains outside the cap,
because the original branched projection preserves its exact clock. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 180000
open Set Function MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalCapRestriction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingBallNative001
open Geometry.GG41IncomingPhysicalMeasure
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingMeasure
open P043IncomingPhysicalMeasurePieces
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
local notation "N" => ActualIncomingNativeCap x d
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩


theorem projected_closed_tail_not_cap (q : ClosedTail) :
    physicalProjection x d n (closedTailPoint x d q)∉range (capPoint x d) := by
  have he : physicalProjection x d n (closedTailPoint x d q)=
      closedTailPoint x d (incomingNativeSphereMap n q.1,q.2) :=
    physicalProjection_tail x d n (closedTailInclusion x d q)
  rw [he]
  exact closedTailPoint_not_cap x d _

theorem restrict_cap :
    (physicalMeasure x d n hn S hS).restrict (range (capPoint x d))=
      Measure.map (capPoint x d) (incomingActualPhysicalMeasure x d S hn) := by
  have hset := (capPoint_isOpenEmbedding x d).isOpen_range.measurableSet
  have hc := (capPoint_isOpenEmbedding x d).continuous.measurable
  have ht := (closedTailPoint_continuous x d).measurable
  have hp := (physicalProjection_continuous x d n).measurable
  have hpre : (physicalProjection x d n ∘ closedTailPoint x d)⁻¹'
      range (capPoint x d)=∅ := by
    ext q
    exact ⟨fun h=>(projected_closed_tail_not_cap x d n q h).elim,False.elim⟩
  have hcap : capPoint x d⁻¹' range (capPoint x d)=univ := by
    ext q
    simp only [mem_preimage,mem_range_self,mem_univ]
  rw [whole_eq_cap_add_tail x d n hn S hS,Measure.restrict_add,
    Measure.restrict_map hc hset,hcap,Measure.restrict_univ,tail_component,
    Measure.map_map hp ht,Measure.restrict_smul,
    Measure.restrict_map (hp.comp ht) hset,hpre,Measure.restrict_empty,
    Measure.map_zero,smul_zero,add_zero]

#print axioms restrict_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalCapRestriction

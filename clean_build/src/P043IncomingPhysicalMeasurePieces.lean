import P037IncomingPhysicalSignedMeasure

/-! The original incoming physical cap volume is literally a summand of
the accepted whole auxiliary physical measure. All maps and measures are
the preserved original ones; the covering degree is applied once. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open Set Function MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalMeasurePieces
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingBallNative001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41IncomingMeasure
open Geometry.GG41IncomingCollarGlobal Geometry.GG41IncomingPhysicalMeasure
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingMeasure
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

theorem cap_component :
    Measure.map (capPoint x d) (incomingActualPhysicalMeasure x d S hn)=
      (n:ℝ≥0∞)⁻¹ • Measure.map (physicalProjection x d n)
        (Measure.map (capPoint x d) (incomingActualMetricVolume x d S hn)) := by
  have hc := (capPoint_isOpenEmbedding x d).continuous.measurable
  have hp := (physicalProjection_continuous x d n).measurable
  have hb := (incomingNativeBallMap n).continuous.measurable
  change Measure.map (capPoint x d)
    ((n:ℝ≥0∞)⁻¹ • Measure.map (incomingNativeBallMap n)
      (incomingActualMetricVolume x d S hn))=_
  rw [Measure.map_smul _ hc.aemeasurable,Measure.map_map hc hb,
    Measure.map_map hp hc]
  congr 2
  funext a
  exact (physicalProjection_cap x d n a).symm

def tail_component : Measure N :=
  (n:ℝ≥0∞)⁻¹ • Measure.map (physicalProjection x d n)
    (Measure.map (closedTailPoint x d) (closedTailMeasure x d n hn S hS))

theorem whole_eq_cap_add_tail :
    physicalMeasure x d n hn S hS=
      Measure.map (capPoint x d) (incomingActualPhysicalMeasure x d S hn)+
        tail_component x d n hn S hS := by
  unfold physicalMeasure normalizedCoverMeasure nativeMeasure
  rw [Measure.map_add _ _ (physicalProjection_continuous x d n).measurable,smul_add]
  rw [←cap_component x d n hn S]
  rfl

theorem cap_le_whole :
    Measure.map (capPoint x d) (incomingActualPhysicalMeasure x d S hn)≤
      physicalMeasure x d n hn S hS := by
  rw [whole_eq_cap_add_tail x d n hn S hS]
  exact Measure.le_add_right le_rfl

#print axioms cap_component
#print axioms whole_eq_cap_add_tail
#print axioms cap_le_whole
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalMeasurePieces

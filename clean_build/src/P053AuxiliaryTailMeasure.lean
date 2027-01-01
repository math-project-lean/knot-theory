import P053SignedTailMeasure
import P037IncomingSignedMeasure
import P037IncomingShortAtlas
import GG40ActualOutgoingSignedNativeMeasure
import GG40ActualOutgoingSignedSmoothZero
import GG40ActualOutgoingNativeProperHeight

/-! Exact measure of each entire short outward tail, derived from the original
signed-window identity and literal original core-plus-closed-tail measure. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option maxRecDepth 4096
open Set Function Topology MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceOpenCollarGluing SourceCapMetricBoundaryCoverage
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingPhysicalMeasure001
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41IncomingMeasure
open Geometry.GG41OutgoingPhysicalMeasure
open P037IncomingAuxiliary P037IncomingGeometry
open P053.SignedTailMeasure
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

theorem incoming_closedTail_injective : Injective (P037IncomingMeasure.closedTailPoint x d) := by
  intro a b hab
  have h := (tailPoint_isOpenEmbedding x d).injective hab
  exact Prod.ext (congrArg (fun q : ActualIncomingTail x d => q.1) h)
    (Subtype.ext (congrArg (fun q : ActualIncomingTail x d => q.2.val) h))

theorem incoming_short_tail_measure :
    (P037IncomingMeasure.nativeMeasure x d n hn S hS).restrict
      (range (P037IncomingShort.shortTailPoint x d B.gamma B.gamma_lt_width.le)) =
      Measure.map (P037IncomingShort.shortTailPoint x d B.gamma B.gamma_lt_width.le)
        (Measure.comap (real (Ioi (-B.gamma)))
          ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ))) := by
  let r := P037IncomingShort.shortTailPoint x d B.gamma B.gamma_lt_width.le
  have hp : ∀ p : PositiveTail (Y := UnitS3),
      r (positiveTail B.gamma B.gamma_pos p) =
        P037IncomingMeasure.closedTailPoint x d (positiveClosed p) := by intro p; rfl
  have hc : capPoint x d ⁻¹' range (r ∘ positiveTail B.gamma B.gamma_pos) = ∅ := by
    ext a
    constructor
    · rintro ⟨p,hpa⟩
      exact (P037IncomingMeasure.closedTailPoint_not_cap x d (positiveClosed p)
        ⟨a,hpa.symm.trans (hp p)⟩).elim
    · exact False.elim
  exact full_tail_of_signed_window B.gamma B.gamma_pos
    ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ))
    (incomingActualMetricVolume x d S hn) (capPoint x d)
    (P037IncomingMeasure.closedTailPoint x d) r
    (capPoint_isOpenEmbedding x d).continuous.measurable
    (P037IncomingMeasure.closedTailPoint_continuous x d).measurable
    (incoming_closedTail_injective x d)
    (P037IncomingShort.shortTailPoint_isOpenEmbedding x d B.gamma B.gamma_lt_width.le).measurableEmbedding
    hp hc (P037IncomingMeasure.nativeMeasure_signed_product x d n hn S anchor B hS)

open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
local instance : MeasurableSpace (originalFullBoundary x d n) := borel _
local instance : BorelSpace (originalFullBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩

theorem outgoing_signed_window_range :
    actualGG40SignedCorridor x d n hn S anchor B =
      range (actualGG40SignedTailPosting x d n hn S anchor B ∘ windowTail B.gamma) := by
  ext a
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(q.1,⟨q.2.val,hq⟩),rfl⟩
  · rintro ⟨q,rfl⟩
    exact ⟨(q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property.1⟩),
      q.2.property,rfl⟩

include hS in
theorem outgoing_short_tail_measure :
    (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict
      (range (actualGG40SignedTailPosting x d n hn S anchor B)) =
      Measure.map (actualGG40SignedTailPosting x d n hn S anchor B)
        (Measure.comap (real (Ioi (-B.gamma)))
          ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ))) := by
  let r := actualGG40SignedTailPosting x d n hn S anchor B
  let tc := actualOutgoingNativeClosedTailMap x d n hn
  let c := actualOutgoingNativeClosedCoreMap x d n hn
  have hp : ∀ p : PositiveTail (Y := originalFullBoundary x d n),
      r (positiveTail B.gamma B.gamma_pos p) = tc (positiveClosed p) := by intro p; rfl
  have hc : c ⁻¹' range (r ∘ positiveTail B.gamma B.gamma_pos) = ∅ := by
    ext a
    constructor
    · rintro ⟨p,hpa⟩
      have he := congrArg (actualOutgoingNativeEndHeight x d n hn) ((hp p).symm.trans hpa)
      change actualOutgoingNativeEndHeight x d n hn
        (actualOutgoingNativeClosedTailMap x d n hn (positiveClosed p)) =
        actualOutgoingNativeEndHeight x d n hn (actualOutgoingNativeClosedCoreMap x d n hn a) at he
      rw [actualOutgoingNativeEndHeight_on_closedTail,actualOutgoingNativeEndHeight_on_closedCore] at he
      exact (ne_of_gt (show (0 : ℝ) < p.2.val from p.2.property) he).elim
    · exact False.elim
  have hw := actualGG40NativeSeamMeasure_signed_product x d n hn S anchor B hS
  rw [outgoing_signed_window_range] at hw
  exact full_tail_of_signed_window B.gamma B.gamma_pos
    ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)) B.sigma c tc r
    (actualOutgoingNativeClosedCoreMap_isClosedEmbedding x d n hn).isEmbedding.continuous.measurable
    (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isEmbedding.continuous.measurable
    (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).injective
    (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B).measurableEmbedding hp hc hw

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure.incoming_short_tail_measure
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure.outgoing_short_tail_measure

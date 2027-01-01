import OriginalIncomingNormalAxis
import IncomingAxisPunctureDense
import OriginalIncomingFullProjectionOpen
import HistoricalOutgoingWindowPuncture
import OriginalClosedCapPunctureDense
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
theorem originalIncomingLiftOfExactProjection (a:incomingCapBall) (q:incomingComplementOpen)
    (eq:incomingNativeBallMap n a=q.val):
    ∃ r:incomingComplementOpen,r.val=a ∧ actualIncomingNativeCapProjection n r=q := by
  have reg:a∉incomingCapDivisor:=by
    intro ha
    have z:= (incomingNativeCover_axis_iff n a.val).mpr ((originalIncomingBall_axis_iff a).mp ha)
    have hq:incomingNativeBallMap n a∈incomingCapDivisor:=(originalIncomingBall_axis_iff _).mpr z
    exact q.property (eq ▸ hq)
  exact ⟨⟨a,reg⟩,rfl,Subtype.ext eq⟩

theorem originalIncomingWindow_existsRegularSequence (beta gamma:ℝ) (y:incomingCapBall)
    (hy:y∈historicalIncomingParameterWindow x d beta gamma):
    ∃ u:ℕ → incomingComplementOpen,(∀ j,(u j).val∈historicalIncomingParameterWindow x d beta gamma) ∧
      Tendsto (fun j=>(u j).val) atTop (𝓝 y) := by
  let V:=historicalIncomingParameterWindow x d beta gamma
  have cl:y∈closure (V∩(incomingCapDivisorᶜ:Set incomingCapBall)):=by
    apply mem_closure_iff.mpr
    intro U ou uy
    obtain ⟨q,hq,qu,qv⟩:=originalIncoming_regular_dense.exists_mem_open
      (ou.inter (historicalIncomingParameterWindow_open x d beta gamma)) ⟨y,uy,hy⟩
    exact ⟨q,qu,qv,hq⟩
  obtain ⟨z,hz,lim⟩:=mem_closure_iff_seq_limit.mp cl
  exact ⟨fun j=>⟨z j,(hz j).2⟩,fun j=>(hz j).1,lim⟩
#print axioms originalIncomingLiftOfExactProjection
#print axioms originalIncomingWindow_existsRegularSequence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

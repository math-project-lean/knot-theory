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
theorem originalFilledCollar_existsRegularApproximation (beta gamma:ℝ) (y:ClosedBall4)
    (hy:y∈historicalOutgoingClosedWindow x d beta gamma) :
    ∃ u:ℕ → outgoingComplementOpen x d,(∀ j,(u j).val∈historicalOutgoingParameterWindow x d beta gamma) ∧
      Tendsto (fun j=>actualOutgoingClosedBallPoint x d (u j)) atTop (𝓝 y) := by
  let V:=historicalOutgoingClosedWindow x d beta gamma
  let T:Set (outgoingComplementOpen x d):=Subtype.val ⁻¹' historicalOutgoingParameterWindow x d beta gamma
  let incl:=actualOutgoingClosedBallPoint x d
  have cl:y∈closure (incl '' T):=by
    rw [show incl '' T=V∩capPuncturedBallOpen x d from historicalOutgoingClosedWindow_puncture x d beta gamma]
    apply mem_closure_iff.mpr
    intro U ou uy
    obtain ⟨q,hq,qu,qv⟩:=(original_closedCap_puncture_dense x d 1).exists_mem_open
      (ou.inter (historicalOutgoingClosedWindow_open x d beta gamma)) ⟨y,uy,hy⟩
    exact ⟨q,qu,qv,hq⟩
  obtain ⟨q,hq,lim⟩:=mem_closure_iff_seq_limit.mp cl
  choose u hu eq using hq
  refine ⟨u,hu,?_⟩
  have E : (fun j=>actualOutgoingClosedBallPoint x d (u j))=q:=funext eq
  rwa [E]
#print axioms originalFilledCollar_existsRegularApproximation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

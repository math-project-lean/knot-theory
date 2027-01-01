import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
import GG02Exact013OverlapCompetitors
import OriginalR013IncomingRetainedDistance
import Incoming715OriginalEscape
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
open SourceSmoothMetricQuadratic
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

theorem actualAttachedMetric_localCutoff :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
    (Q : Set (ActualTwoCapComplement x d S.completion)) (_oq : IsOpen Q)
    (p : ActualTwoCapComplement x d S.completion) (_hp:p∈Q),
    ∃ L:Set (ActualTwoCapComplement x d S.completion),IsOpen L ∧ p∈L ∧ L⊆Q ∧ ∃ e:ℝ,0<e ∧
      ∀ a∈L,∀ b, let G:=ambientIntrinsic (𝓡 4) gX.tensor univ a b
                  let R:=ambientIntrinsic (𝓡 4) gX.tensor Q a b
                  min G (ENNReal.ofReal e)=min R (ENNReal.ofReal e) ∧ (R < ENNReal.ofReal e → G=R) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro gX Q oq p hp
  let : LocallyCompactSpace (ActualTwoCapComplement x d S.completion) := ChartedSpace.locallyCompactSpace (Model 4) _
  obtain ⟨L,ol,pl,sub,e,ep,h⟩:=locallyCompactManifoldActualEscape (𝓡 4) gX.tensor gX.positive
    (smoothMetricQuadratic_contMDiff gX).continuous p Q oq hp
  refine ⟨L,ol,pl,sub,e,ep,?_⟩
  intro a al b G R
  obtain ⟨cut,eq⟩:=ambientDistanceCutoff (𝓡 4) (h a al b)
  refine ⟨cut,fun hr=>eq ?_⟩
  have mono : G≤R := by
    apply le_iInf
    intro l
    exact iInf_le (fun j:{s:ℝ // ambientPathLength (𝓡 4) gX.tensor univ a b s}=>ENNReal.ofReal j.val)
      ⟨l.val,ambientPathLength_mono (𝓡 4) (subset_univ Q) l.property⟩
  exact mono.trans_lt hr
#print axioms actualAttachedMetric_localCutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

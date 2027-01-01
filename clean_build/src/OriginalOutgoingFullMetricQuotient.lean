import OriginalFiniteQuotientReceiver
import OriginalClosedCapPunctureDense
import OriginalFullCapMetricFinite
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
open SourceCapBranchedTopology
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod SourceCapMetricBoundaryCoverage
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

theorem exact013OutgoingFullMetricQuotient (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
      (A : MetricSpace (CapFilledCarrier x d n)) (M : MetricSpace ClosedBall4),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
      A.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (CapFilledCarrier x d n)) ∧
      M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace ClosedBall4) ∧
      (∀ a b,A.toEMetricSpace.edist a b=ambientIntrinsic (𝓡∂ 4) g univ a b) ∧
      (∀ a b,M.toEMetricSpace.edist (capBranchedProjection x d n a) (capBranchedProjection x d n b)=
        finiteDeckDistance n (capFilledPositiveDeck x d n) A.toEMetricSpace.edist a b) ∧
      (∀ a r,capBranchedProjection x d n '' {b | A.toEMetricSpace.edist a b<r}=
          {y | M.toEMetricSpace.edist (capBranchedProjection x d n a) y<r} ∧
        capBranchedProjection x d n '' {b | A.toEMetricSpace.edist a b≤r}=
          {y | M.toEMetricSpace.edist (capBranchedProjection x d n a) y≤r}) ∧
      @Dense ClosedBall4 M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (SourceActualCapEvenlyCovered.capPuncturedBallOpen x d : Set ClosedBall4) ∧
      @Dense (CapFilledCarrier x d n) A.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (range (capCoverInclusion x d n)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,proj,mass,hout,hin,hret,hC,hR,cutoff,deck,orbit⟩ :=
    exact013ClosedBallFiniteMetric x d n S hS hn k
  obtain ⟨D,pull,balls,prior,topD,small,up,M,hM,topM,bound,paths⟩ := orbit.2.2.2.2
  obtain ⟨finite,A,hA,topA,boundA⟩ := originalFullCap_physicalMetricFinite x d n hn g phys.2.1 phys.2.2.1.continuous
  refine ⟨g,sigma,nu,W,V,A,M,phys,topA,topM,hA,?_,?_,?_,?_⟩
  · intro a b
    rw [hM,pull]
    unfold finiteDeckDistance
    exact iInf_congr (fun j=>(hA a _).symm)
  · intro a r
    have eqA : A.toEMetricSpace.edist=ambientIntrinsic (𝓡∂ 4) g univ := funext fun a=>funext (hA a)
    rw [hM,eqA]
    exact balls a r
  · rw [topM]
    exact original_closedCap_puncture_dense x d n
  · rw [topA]
    exact SourceCapPuncturedDensity.capCoverInclusion_dense x d n
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

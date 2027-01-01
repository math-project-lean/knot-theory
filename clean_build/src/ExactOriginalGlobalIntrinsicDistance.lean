import GlobalDistanceGeometryPass2
import ExactOriginalLocalDistanceAtlas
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
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001

def GlobalIntrinsicCompletionData {X:Type u} (A:EMetricSpace X):Prop:=
  letI:=A
  (∀a b:X,completedIntrinsicExtendedDistance (a:UniformSpace.Completion X) b=A.edist a b) ∧
  Continuous (fun pq:UniformSpace.Completion X×UniformSpace.Completion X=>completedIntrinsicExtendedDistance pq.1 pq.2) ∧
  (∀p q:UniformSpace.Completion X,FullCompletedDistanceReadback A p q (completedIntrinsicExtendedDistance p q) ∧
     originalDistanceGerm A p q=completedIntrinsicExtendedDistance p q ∧ (completedIntrinsicExtendedDistance p q=0 ↔ p=q) ∧
     completedIntrinsicExtendedDistance p q=completedIntrinsicExtendedDistance q p) ∧
  (∀p q r:UniformSpace.Completion X,completedIntrinsicExtendedDistance p r ≤ completedIntrinsicExtendedDistance p q + completedIntrinsicExtendedDistance q r)
theorem genuineGlobalIntrinsicCompletionData {X:Type u} (A:EMetricSpace X):GlobalIntrinsicCompletionData A:=by
  letI:=A
  exact ⟨completedIntrinsicExtendedDistance_coe,completedIntrinsicExtendedDistance_continuous,fun p q=>⟨globalCompletedDistanceReadback A p q,
    originalGermIsActualDistance A p q _ (globalCompletedDistanceReadback A p q),completedIntrinsicExtendedDistance_definite A p q,
    completedIntrinsicExtendedDistance_symm p q⟩,completedIntrinsicExtendedDistance_triangle⟩
theorem exact013GlobalIntrinsicCompletedDistance (hS:S.GeometryConditions) (hn:0<n) (k:Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
      (gamma : ℝ) (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
      0<gamma ∧ gamma<capAttachmentWidth x d ∧ gamma ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
      mu = actualDirectPhysicalMeasure x d S gamma nu (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧ mu (actualTwoCapDivisor x d S.completion)=0 ∧ Measure.IsOpenPosMeasure mu ∧
      ∃ A:EMetricSpace (ActualTwoCapComplement x d S.completion),
        A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (ActualTwoCapComplement x d S.completion)) ∧
        (∀ a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b) ∧
        PhysicalCompletedMeasure A (attachment731RegularMeasure x d n S mu) ∧
        PhysicalMassOnIncomingCharts x d n S A mu ∧
        PhysicalMassOnOutgoingCharts x d n S A mu ∧
        FullTraceAvoidsOutsideIncomingPatch x d n S A ∧
        GlobalIntrinsicCompletionData A ∧
        ∃ (Di:MetricSpace incomingCapBall) (Do:MetricSpace ClosedBall4),
        Di.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace incomingCapBall) ∧
        Do.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace ClosedBall4) ∧
        (∀a b:incomingCapBall,Di.toEMetricSpace.edist (incomingNativeBallMap n a) (incomingNativeBallMap n b)=
          finiteDeckDistance n (incomingMetricDeck n 1) (ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) univ) a b) ∧
        (∀a b:CapFilledCarrier x d n,Do.toEMetricSpace.edist (capBranchedProjection x d n a) (capBranchedProjection x d n b)=
          finiteDeckDistance n (capFilledPositiveDeck x d n) (ambientIntrinsic (𝓡∂ 4) g univ) a b) ∧
        ∀ bi bo:ℝ,ActualGermDistanceAtlas x d n S A mu Di Do
          (historicalIncomingParameterWindow x d bi gamma) (historicalOutgoingParameterWindow x d bo gamma) := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,nul,pos,A,ta,metric,complete,mi,mo,sep,rest⟩:=exact013OriginalCompletedGermMetricAtlas x d n S hS hn k
  exact ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,nul,pos,A,ta,metric,complete,mi,mo,sep,genuineGlobalIntrinsicCompletionData A,rest⟩
#print axioms exact013GlobalIntrinsicCompletedDistance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

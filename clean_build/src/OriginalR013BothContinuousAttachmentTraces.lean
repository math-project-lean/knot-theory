import OriginalR013IncomingFilledSeamDiameter
import OriginalR013ContinuousFilledTrace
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
theorem actualTraceFromNeighborhoodDiameters {X Y R:Type*} [TopologicalSpace Y] [TopologicalSpace R]
    (D:EMetricSpace X) (q:R→Y) (iq:IsEmbedding q) (f:R→X) (O:Set Y)
    (cf:@Continuous R X _ D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace f)
    (reach:∀ y∈O,∃ u:ℕ→R,(∀j,q (u j)∈O) ∧ Tendsto (fun j=>q (u j)) atTop (𝓝 y))
    (sm:∀ y∈O,∀e:ℝ,0<e → ∃ C:Set Y,IsOpen C ∧ y∈C ∧ ∀ a b:R,q a∈C → q b∈C → D.edist (f a) (f b)<ENNReal.ofReal e) :
    ContinuousPhysicalTrace D q f O := by
  apply continuousPhysicalTraceFromPoints D q iq f O cf reach
  intro y hy
  obtain ⟨u,_,lim⟩:=reach y hy
  letI := D
  exact onePointUniformCompletionTrace q f y ⟨u,lim⟩ (sm y hy)

theorem exact013BothCapCollarsUniqueContinuousAttachmentTraces (hS:S.GeometryConditions) (hn:0<n) (k:Circle) :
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
      IsFiniteMeasure mu ∧
      ∃ A:EMetricSpace (ActualTwoCapComplement x d S.completion),
        A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (ActualTwoCapComplement x d S.completion)) ∧
        (∀ a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b) ∧
        ∀ beta:ℝ,
          ContinuousPhysicalTrace A (Subtype.val : incomingComplementOpen→incomingCapBall) (incomingComplementInclusion x d S.completion)
            (historicalIncomingParameterWindow x d beta gamma) ∧
          ContinuousPhysicalTrace A (actualOutgoingClosedBallPoint x d) (outgoingComplementInclusion x d S.completion)
            (historicalOutgoingClosedWindow x d beta gamma) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,ih⟩:=
    exact013IncomingFilledSeamDownstairsDiameter x d n S hS hn k
  obtain ⟨A,ta,metric⟩:=originalAttachmentPhysicalEMetric x d n S gX
  refine ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,A,ta,metric,?_⟩
  intro beta
  have co:@Continuous _ _ _ A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace (outgoingComplementInclusion x d S.completion):=by
    rw [ta];exact (outgoingComplementInclusion_isOpenEmbedding x d S.completion).continuous
  have ci:@Continuous _ _ _ A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace (incomingComplementInclusion x d S.completion):=by
    rw [ta];exact (incomingComplementInclusion_isOpenEmbedding x d S.completion).continuous
  constructor
  · apply actualTraceFromNeighborhoodDiameters A Subtype.val IsEmbedding.subtypeVal _ _ ci
    · exact originalIncomingWindow_existsRegularSequence x d beta gamma
    · intro y hy eps he
      obtain ⟨C,oc,yc,h⟩:=ih beta y hy eps he
      exact ⟨C,oc,yc,fun a b ha hb'=>by rw [metric]; exact h a b ha hb'⟩
  · let q:=actualOutgoingClosedBallPoint x d
    have iq:IsOpenEmbedding q:=(outgoingAttachmentClosedPoint_isOpenEmbedding x d).comp
      (outgoingComplementOpen x d).isOpen.isOpenEmbedding_subtypeVal
    apply actualTraceFromNeighborhoodDiameters A q iq.isEmbedding _ _ co
    · intro y hy
      obtain ⟨u,hu,lim⟩:=originalFilledCollar_existsRegularApproximation x d beta gamma y hy
      exact ⟨u,fun j=>⟨(u j).val,hu j,rfl⟩,lim⟩
    · intro y hy eps he
      obtain ⟨C,oc,yc,h⟩:=suppliedOutgoingSeam_downstairsDiameterAtClosedPoint x d n S hn k g sigma nu W V gamma gX phys res beta y hy eps he
      exact ⟨C,oc,yc,fun a b ha hb'=>by rw [metric]; exact h a b ha hb'⟩
#print axioms exact013BothCapCollarsUniqueContinuousAttachmentTraces
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

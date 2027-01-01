import LocalCanonicalGermMetric
import ExactJoinedFullTwoPointDistances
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

def ActualGermDistanceAtlas (A:EMetricSpace (ActualTwoCapComplement x d S.completion)) (mu:Measure (ActualTwoCapAttachment x d S.completion))
    (Di:MetricSpace incomingCapBall) (Do:MetricSpace ClosedBall4) (I:Set incomingCapBall) (O:Set (capAttachmentBall x d)):Prop:=
  letI:=A
  letI : MeasurableSpace (Completion (ActualTwoCapComplement x d S.completion)):=borel _
  ∃ (Ti:I→Completion (ActualTwoCapComplement x d S.completion)) (To:O→Completion (ActualTwoCapComplement x d S.completion)),
     IsOpenEmbedding (Sum.elim Ti To) ∧
     (∀y:I,Tendsto (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _))
       (comap Subtype.val (𝓝 (originalFilledIncomingAttachmentPoint x d S.completion y.val))) (𝓝 (Ti y))) ∧
     (∀y:O,Tendsto (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _))
       (comap Subtype.val (𝓝 (originalFilledOutgoingAttachmentPoint x d S.completion y.val))) (𝓝 (To y))) ∧
     (∀center:I,∃B:Set I,IsOpen B ∧ center∈B ∧ IsOpen (Ti '' B) ∧ LocalGermMetricLaws A (Ti '' B) ∧ ∀y∈B,∀z∈B,
       originalDistanceGerm A (Ti y) (Ti z)=Di.toEMetricSpace.edist y.val z.val ∧ FullCompletedDistanceReadback A (Ti y) (Ti z) (Di.toEMetricSpace.edist y.val z.val)) ∧
     (∀center:O,∃B:Set O,IsOpen B ∧ center∈B ∧ IsOpen (To '' B) ∧ LocalGermMetricLaws A (To '' B) ∧ ∀y∈B,∀z∈B,
       originalDistanceGerm A (To y) (To z)=Do.toEMetricSpace.edist (outgoingAttachmentClosedPoint x d y.val) (outgoingAttachmentClosedPoint x d z.val) ∧ FullCompletedDistanceReadback A (To y) (To z) (Do.toEMetricSpace.edist (outgoingAttachmentClosedPoint x d y.val) (outgoingAttachmentClosedPoint x d z.val))) ∧
     ∀ B:Set (I ⊕ O),@MeasurableSet (I ⊕ O) (borel _) B →
       (Measure.map (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _)) (attachment731RegularMeasure x d n S mu)) ((Sum.elim Ti To) '' B)=
         mu ((Sum.elim (fun y:I=>originalFilledIncomingAttachmentPoint x d S.completion y.val)
           (fun y:O=>originalFilledOutgoingAttachmentPoint x d S.completion y.val)) '' B)

theorem measuredJoinedGivesActualDistance (A:EMetricSpace (ActualTwoCapComplement x d S.completion)) (mu:Measure (ActualTwoCapAttachment x d S.completion))
    (Di:MetricSpace incomingCapBall) (Do:MetricSpace ClosedBall4) (I:Set incomingCapBall) (O:Set (capAttachmentBall x d))
    (h:MeasuredJoinedChartsWithFullDistances x d n S A mu Di Do I O):ActualGermDistanceAtlas x d n S A mu Di Do I O:=by
  letI:=A
  obtain ⟨Ti,To,emb,api,apo,inc,out,mass⟩:=h
  have ei:IsOpenEmbedding Ti:=emb.comp IsOpenEmbedding.inl
  have eo:IsOpenEmbedding To:=emb.comp IsOpenEmbedding.inr
  refine ⟨Ti,To,emb,api,apo,?_,?_,mass⟩
  · intro p
    obtain ⟨B,ob,pb,dy⟩:=inc p
    obtain ⟨op,laws,eq⟩:=originalNeighborhoodGermMetric A Di (Subtype.val:I→incomingCapBall) Subtype.val_injective Ti ei B ob dy
    exact ⟨B,ob,pb,op,laws,fun y hy z hz=>⟨eq y hy z hz,dy y hy z hz⟩⟩
  · intro p
    obtain ⟨B,ob,pb,dy⟩:=out p
    have ij:Injective (fun z:O=>outgoingAttachmentClosedPoint x d z.val):=(outgoingAttachmentClosedPoint_isOpenEmbedding x d).injective.comp Subtype.val_injective
    obtain ⟨op,laws,eq⟩:=originalNeighborhoodGermMetric A Do (fun z:O=>outgoingAttachmentClosedPoint x d z.val) ij To eo B ob dy
    exact ⟨B,ob,pb,op,laws,fun y hy z hz=>⟨eq y hy z hz,dy y hy z hz⟩⟩
theorem exact013OriginalCompletedGermMetricAtlas (hS:S.GeometryConditions) (hn:0<n) (k:Circle) :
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
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,nul,pos,A,ta,metric,complete,mi,mo,sep,Di,Do,ti,toD,pulli,pullo,tr⟩:=exact013TrueTwoPointCompletionDistancesAndMass x d n S hS hn k
  exact ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,nul,pos,A,ta,metric,complete,mi,mo,sep,Di,Do,ti,toD,pulli,pullo,
      fun bi bo=>measuredJoinedGivesActualDistance x d n S A mu Di Do _ _ (tr bi bo)⟩
#print axioms exact013OriginalCompletedGermMetricAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

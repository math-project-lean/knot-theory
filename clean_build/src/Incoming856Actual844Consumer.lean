import Incoming856CompletedDeck

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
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
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

open SourceActualIncomingGlobalMetric001
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
def Incoming856CompletedAction (hn:0<n)
    (hS:S.GeometryConditions) (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ)
    (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
    (emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)))
    (distances:∀u v:axisBox a δ,
       ambientIntrinsic 𝓘(ℝ,Model 4)
        (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos u) (originalBoxPos v)=
       ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn)
        (range (fun q=>incoming773LiftPoint x d n (L q)))
        (incoming773LiftPoint x d n (L u)) (incoming773LiftPoint x d n (L v)))
    (_deck:Incoming829DeckData x d n hn L) : Prop :=
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    let Gs:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    let f:=originalBoxPos (a:=a) (R:=δ)
    let h:=fun q=>incoming773LiftPoint x d n (L q)
    let hf:= (original786_fullBox_openEmbedding a δ).injective
    let hh:=emb.injective
    let eq:=distances
    let sep : ∀u v:range f,ambientIntrinsic 𝓘(ℝ,Model 4) Gs (range f) u.val v.val=0→u=v :=
      fun u v hz=>Subtype.ext (native828_relative_separates x d n S hS p (range f) u.val v.val hz)
    let DA:=range837SourceEMetric 𝓘(ℝ,Model 4) Gs f sep
    let DB:=range837TargetEMetric 𝓘(ℝ,Model 4) 𝓘(ℝ,E4) Gs (incomingGlobalTensor x d S hn) f h hf hh eq sep
    letI : EMetricSpace (range f):=DA
    letI : EMetricSpace (range h):=DB
    letI : PseudoEMetricSpace (range f):=DA.toPseudoEMetricSpace
    letI : PseudoEMetricSpace (range h):=DB.toPseudoEMetricSpace
    letI : EDist (range f):=DA.toPseudoEMetricSpace.toEDist
    letI : EDist (range h):=DB.toPseudoEMetricSpace.toEDist
    letI : UniformSpace (range f):=DA.toPseudoEMetricSpace.toUniformSpace
    letI : UniformSpace (range h):=DB.toPseudoEMetricSpace.toUniformSpace
    letI:=canonicalCompletedIntrinsicEMetric DA
    letI:=canonicalCompletedIntrinsicEMetric DB
    letI : PseudoEMetricSpace (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace
    letI : PseudoEMetricSpace (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace
    letI : EDist (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace.toEDist
    letI : EDist (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace.toEDist
    let C:=range837CompletionIsometry 𝓘(ℝ,Model 4) 𝓘(ℝ,E4) Gs (incomingGlobalTensor x d S hn) f h hf hh eq sep
    ∃ t:range f ≃ᵢ range f,∃ dd:range h ≃ᵢ range h,
    (∀q:axisBox a δ,t ⟨f q,⟨q,rfl⟩⟩=⟨f (full779_positive n q),⟨full779_positive n q,rfl⟩⟩) ∧
    (∀v:range h,(dd v).val=incomingMetricDeck n 1 v.val) ∧
    (let T:=intrinsic805CompletionEquiv t
     let D:=intrinsic805CompletionEquiv dd
     (∀(j:ℕ)(z:UniformSpace.Completion (range f)),C (T^[j] z)=D^[j] (C z)) ∧
     (∀(j:ℕ)(z:UniformSpace.Completion (range h)),C.symm (D^[j] z)=T^[j] (C.symm z)) ∧
     (∀z:UniformSpace.Completion (range f),T^[n] z=z ∧ T.symm z=T^[n-1] z) ∧
     (∀z:UniformSpace.Completion (range h),D^[n] z=z ∧ D.symm z=D^[n-1] z) ∧
     (∀z:UniformSpace.Completion (range f),C (T.symm z)=D.symm (C z)) ∧
     (∀z:UniformSpace.Completion (range h),C.symm (D.symm z)=T.symm (C.symm z)) ∧
     (∀q:axisBox a δ,∃v:range h,v.val=incomingMetricDeck n (-1) (h q) ∧
       D.symm (⟨h q,⟨q,rfl⟩⟩:range h)=(v:UniformSpace.Completion (range h))) ∧
     (∀q:axisBox a δ,∀j:ℕ,T^[j] (⟨f q,⟨q,rfl⟩⟩:range f)=
       (⟨f ((full779_positive n)^[j] q),⟨(full779_positive n)^[j] q,rfl⟩⟩:range f)) ∧
     (∀q:axisBox a δ,∀j:ℕ,∃v:range h,v.val=(incomingMetricDeck n 1)^[j] (h q) ∧
       D^[j] (⟨h q,⟨q,rfl⟩⟩:range h)=(v:UniformSpace.Completion (range h))))

theorem incoming856_from_844_window (hn:0<n) (hS:S.GeometryConditions)
 (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane)
 (data:Incoming844CompleteWindow x d n S hn β p a) :
 ∃δ:ℝ,0<δ ∧ ∃L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
 ∃emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)),
    ∃distances:∀u v:axisBox a δ,
       ambientIntrinsic 𝓘(ℝ,Model 4)
        (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos u) (originalBoxPos v)=
       ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn)
        (range (fun q=>incoming773LiftPoint x d n (L q)))
        (incoming773LiftPoint x d n (L u)) (incoming773LiftPoint x d n (L v)),
 ∃deck:Incoming829DeckData x d n hn L,
 Incoming856CompletedAction x d n S hn hS p a δ L emb distances deck := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  obtain ⟨r,hr,U,ou,E,H,paths,deck0,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,dist,rep,src,att,comp,uniq⟩:=data
  exact ⟨δ,hd,L,op,dist,dd,incoming856_same_window_completed_deck x d n S hn hS p a δ L op dist dd⟩
#print axioms incoming856_from_844_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

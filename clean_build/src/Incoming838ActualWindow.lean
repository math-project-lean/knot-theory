import Incoming834SameWindowV3
import Outgoing833SamePostedConsequence
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.IncomingNativeFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricRestriction001 SourceActualIncomingNativeCapGauge001
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
open SourceActualIncomingBallNative001
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceOpenCollarGluing SourceActualIncomingAttachment001
def Incoming838OriginalWindow (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop :=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∃r:ℝ,0<r ∧ ∃U:Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
    ∃E:punctBox (a:=a) (R:=r) ≃ₜ U, ∃H:∀ q,(E q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧ originalCollarAmbient x d S.completion false (E q).val.val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q),
      Incoming817SameTruePaths x d n S hn p a β r U E H ∧
      (∀q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧ (E (origPositive n q)).val.val.2=nativeNormalRotation (deckRoot n) (E q).val.val.2) ∧
    ∃δ:ℝ,0<δ ∧ ∃hd:δ≤r,∃W:Set (IncomingNativeFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀q,(F q).val=(E (signed770_shrink hd q)).val) ∧ (∀q,(F q).val.val.1.2.val<β) ∧
    ∃L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
    IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)) ∧
    ∃agree:∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val,
    (∀q,originalCollarAmbient x d S.completion false (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    Original829InverseData hd U W E F L (incoming773LiftPoint x d n) incomingCapDivisor ∧
    Incoming829DeckData x d n hn L ∧
    (∀u v:axisBox a δ,ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
      (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos u) (originalBoxPos v)=
      ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) (range (fun q=>incoming773LiftPoint x d n (L q))) (incoming773LiftPoint x d n (L u)) (incoming773LiftPoint x d n (L v))) ∧
    Incoming834CompletionReadout x d n S hn W F L agree ∧ Native832Readout x d n S p a δ ∧ (∀q,leftInclusion (actualTwoCapOverlap x d S.completion) (.inr (incomingNativeBallMap n (incoming773LiftPoint x d n (L q))))=rightInclusion (actualTwoCapOverlap x d S.completion) (incomingAttachmentOriginalPoint x d S.completion (L q).val.1))
theorem incoming838_actual_window (hS:S.GeometryConditions) (hn:0<n) (D1:GG01Data x d n hn S)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β:ℝ) (D2:GG02Data x d n hn S g β) (p:Completion.Surface d.disk) (a:axisPlane)
    (ha:a.val∈(S.atlas.charts p).chart.chart.source) (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false k0) (inside:k0.2.val<β): Incoming838OriginalWindow x d n S hn β p a:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  obtain ⟨r,hr,U,hU,E,H,_,deck,_⟩:=D1.incoming p a ha ⟨k0,at0.symm⟩
  have posted:=(incoming815_given_original_E_active_posted_window x d n S hn p a ha k0 at0 β inside r hr U hU E (fun q=>(H q).2.2) deck).1
  obtain ⟨δ,hd,le,W,ow,sub,F,ag,act,L,op,agree,post,inv,dd,dist,rep,src⟩:=incoming834_same_815_window x d n S hS hn g β D2 p a r U E posted H deck
  exact ⟨r,hr,U,hU,E,H,D2.signedLengths.1 p a r U E H,deck,δ,hd,le,W,ow,sub,F,ag,act,L,op,agree,post,inv,dd,dist,rep,src,fun q=>incoming829_full_attachment_readback x d n S.completion (L q)⟩
#print axioms incoming838_actual_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

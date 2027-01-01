import Literal844CompletionFieldV2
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
open SourceCapFilledHausdorff SourceCapFilledCompact
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
def Incoming844CompleteWindow (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop :=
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
    Incoming834CompletionReadout x d n S hn W F L agree ∧ Native832Readout x d n S p a δ ∧ (∀q,leftInclusion (actualTwoCapOverlap x d S.completion) (.inr (incomingNativeBallMap n (incoming773LiftPoint x d n (L q))))=rightInclusion (actualTwoCapOverlap x d S.completion) (incomingAttachmentOriginalPoint x d S.completion (L q).val.1)) ∧ Literal844CompletionField 𝓘(ℝ,Model 4) (𝓡 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)) (incomingGlobalTensor x d S hn) (originalBoxPos (a:=a) (R:=δ)) (fun q=>incoming773LiftPoint x d n (L q)) ∧ (∀h:C(axisBox a δ,ActualTwoCapAttachment x d S.completion),
    (∀u,h (incDiskBox u)=originalFilledIncomingAttachmentPoint x d S.completion (incomingNativeBallMap n (incoming773LiftPoint x d n (F u).val))) →
    ∀q,h q=rightInclusion (actualTwoCapOverlap x d S.completion) (incomingAttachmentOriginalPoint x d S.completion (L q).val.1))
theorem incoming844_on_registered_window (hS:S.GeometryConditions) (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane) (data:Incoming838OriginalWindow x d n S hn β p a) : Incoming844CompleteWindow x d n S hn β p a:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  obtain ⟨r,hr,U,ou,E,H,paths,deck,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,dist,rep,src,att⟩:=data
  refine ⟨r,hr,U,ou,E,H,paths,deck,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,dist,rep,src,att,?_,?_⟩
  · apply literal844_completion_field _ _ _ _ _ _ (original786_fullBox_openEmbedding a δ).injective op.injective dist
    intro u v hz
    exact Subtype.ext (native828_relative_separates x d n S hS p _ _ _ hz)
  · exact incoming841_literal_attachment_unique x d n S.completion a δ W F L op agree
#print axioms incoming844_on_registered_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

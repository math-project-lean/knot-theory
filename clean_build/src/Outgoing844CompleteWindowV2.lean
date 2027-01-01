import Literal844CompletionFieldV2
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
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
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceOpenCollarGluing SourceActualIncomingAttachment001
open SourceCapFilledHausdorff SourceCapFilledCompact
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
def Outgoing844CompleteWindow (hn:0<n) (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop :=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  ∃r:ℝ,0<r ∧ ∃U:Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃E:punctBox (a:=a) (R:=r) ≃ₜ U, ∃H:Outgoing794Posting x d n S p a r U E,
      Outgoing794Forward x d n S hn p a r U E H g β ∧ Outgoing794Inverse x d n S hn p a r U E H g β ∧
      (∀q,(E (origPositive n q)).val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn (E q).val.val.2) ∧
    ∃ δ : ℝ,0<δ ∧ ∃ hδ : δ≤r,∃ W : Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃ F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀ q,(F q).val=(E (signed770_shrink hδ q)).val) ∧
    (∀ q,(F q).val.val.1.2.val<β) ∧
    ∃ L : C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    IsOpenEmbedding L ∧ ∃ emb:IsOpenEmbedding (fun q=>(L q).val.2),
    ∃ agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val,
    (∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q:axisBox a δ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
    (∀ q,(L q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0) ∧
    range (fun q=>(F q).val.val.2)=range (fun q=>(L q).val.2) \ range (capBranchInclusion x d n) ∧
    Outgoing822DeckData x d n hn L ∧ Outgoing827WindowReadout x d n hn g W F L agree ∧
    Native832Readout x d n S p a δ ∧ Outgoing833WindowDistances x d n S hn g p a δ W F L emb ∧ Original829InverseData hδ U W E F L (fun z:ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) ∧ (∀q,leftInclusion (actualTwoCapOverlap x d S.completion) (.inl (outgoing829_physical_ordinary_projection x d n (L q)))=rightInclusion (actualTwoCapOverlap x d S.completion) (capAttachmentOriginalPoint x d S.completion (L q).val.1)) ∧ Literal844CompletionField 𝓘(ℝ,Model 4) (𝓡∂ 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)) g (originalBoxPos (a:=a) (R:=δ)) (fun q=>(L q).val.2) ∧ (∀h:C(axisBox a δ,ActualTwoCapAttachment x d S.completion),
    (∀u,h (incDiskBox u)=originalFilledOutgoingAttachmentPoint x d S.completion (outgoing829_physical_ordinary_projection x d n (F u).val)) →
    ∀q,h q=rightInclusion (actualTwoCapOverlap x d S.completion) (capAttachmentOriginalPoint x d S.completion (L q).val.1))
theorem outgoing844_on_registered_window (hS:S.GeometryConditions) (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane) (data:Outgoing838OriginalWindow x d n S hn g β p a) : Outgoing844CompleteWindow x d n S hn g β p a:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨r,hr,U,ou,E,H,paths,ivpaths,deck,δ,hd,le,W,ow,wu,F,ag,act,L,ol,op,agree,post,sc,ax,im,dd,rep,src,dist,inv,att⟩:=data
  refine ⟨r,hr,U,ou,E,H,paths,ivpaths,deck,δ,hd,le,W,ow,wu,F,ag,act,L,ol,op,agree,post,sc,ax,im,dd,rep,src,dist,inv,att,?_,?_⟩
  · apply literal844_completion_field _ _ _ _ _ _ (original786_fullBox_openEmbedding a δ).injective op.injective dist.2
    intro u v hz
    exact Subtype.ext (native828_relative_separates x d n S hS p _ _ _ hz)
  · exact outgoing841_literal_attachment_unique x d n S.completion a δ W F L op agree
#print axioms outgoing844_on_registered_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

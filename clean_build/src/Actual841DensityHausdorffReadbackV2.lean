import Actual829FullAttachmentV2
import Original818LiteralApproach
import OriginalFullAttachmentFibreReadback
import GG03Actual838BothOriginalWindows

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





open SourceActualIncomingBallNative001 SourceOpenCollarGluing SourceActualIncomingAttachment001


local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
theorem original841_attachment_regular_dense_unique (G:Completion.Geometry d.disk) (a:axisPlane) (δ:ℝ)
    (f h : axisBox a δ → ActualTwoCapAttachment x d G) (cf:Continuous f) (ch:Continuous h)
    (agree:∀u:punctBox (a:=a) (R:=δ),f (incDiskBox u)=h (incDiskBox u)) : f=h:=by
  letI:=actualTwoCapAttachment_t2Space x d G
  funext q
  obtain ⟨u,lim⟩:=original818_literal_punctured_approach a δ q
  have l1:Tendsto (fun i=>f (incDiskBox (u i))) atTop (𝓝 (f q)):=cf.continuousAt.tendsto.comp lim
  have l2:Tendsto (fun i=>h (incDiskBox (u i))) atTop (𝓝 (h q)):=ch.continuousAt.tendsto.comp lim
  have same:(fun i=>f (incDiskBox (u i)))=(fun i=>h (incDiskBox (u i))):=funext (fun i=>agree (u i))
  rw [same] at l1
  exact tendsto_nhds_unique l1 l2
theorem incoming841_literal_attachment_unique (G:Completion.Geometry d.disk) (a:axisPlane) (δ:ℝ)
    (W:Set (IncomingNativeFilledSeam x d n)) (F:punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L:C(axisBox a δ,IncomingNativeFilledSeam x d n)) (emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)))
    (agree:∀u:punctBox (a:=a) (R:=δ),L (incDiskBox u)=(F u).val) :
    ∀ h:C(axisBox a δ,ActualTwoCapAttachment x d G),
    (∀u,h (incDiskBox u)=originalFilledIncomingAttachmentPoint x d G (incomingNativeBallMap n (incoming773LiftPoint x d n (F u).val))) →
    ∀q,h q=rightInclusion (actualTwoCapOverlap x d G) (incomingAttachmentOriginalPoint x d G (L q).val.1):=by
  intro h reg
  let b:=fun q=>originalFilledIncomingAttachmentPoint x d G (incomingNativeBallMap n (incoming773LiftPoint x d n (L q)))
  have cb:Continuous b:=(filledIncomingAttachmentPoint_open x d G).continuous.comp ((incomingNativeBallMap n).continuous.comp emb.continuous)
  have eq:=original841_attachment_regular_dense_unique x d G a δ h b h.continuous cb (fun u=>by simpa only [b,agree u] using reg u)
  exact fun q=>(congrFun eq q).trans (incoming829_full_attachment_readback x d n G (L q))
theorem outgoing841_literal_attachment_unique (G:Completion.Geometry d.disk) (a:axisPlane) (δ:ℝ)
    (W:Set (ActualOutgoingFilledSeam x d n)) (F:punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n)) (emb:IsOpenEmbedding (fun q=>(L q).val.2))
    (agree:∀u:punctBox (a:=a) (R:=δ),L (incDiskBox u)=(F u).val) :
    ∀ h:C(axisBox a δ,ActualTwoCapAttachment x d G),
    (∀u,h (incDiskBox u)=originalFilledOutgoingAttachmentPoint x d G (outgoing829_physical_ordinary_projection x d n (F u).val)) →
    ∀q,h q=rightInclusion (actualTwoCapOverlap x d G) (capAttachmentOriginalPoint x d G (L q).val.1):=by
  intro h reg
  let k:=fun q=>outgoing829_physical_ordinary_projection x d n (L q)
  let b:=fun q=>originalFilledOutgoingAttachmentPoint x d G (k q)
  have ck:Continuous k:=by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((capBranchedProjection_continuous x d n).comp emb.continuous)
  have cb:Continuous b:=(filledOutgoingAttachmentPoint_open x d G).continuous.comp ck
  have eq:=original841_attachment_regular_dense_unique x d G a δ h b h.continuous cb (fun u=>by simpa only [b,k,agree u] using reg u)
  exact fun q=>(congrFun eq q).trans (outgoing829_full_attachment_readback x d n G (L q))
#print axioms incoming841_literal_attachment_unique
#print axioms outgoing841_literal_attachment_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

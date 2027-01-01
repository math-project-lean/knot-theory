import OriginalMetricReadbackTools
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

open SourceActualSeifertCap SourceCapPuncturedProjection
theorem originalOutgoingFullTwoPointDistance (hS:S.GeometryConditions) (hn:0<n) (k:Circle) (g:∀ _z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ] ℝ)
    (A:EMetricSpace (ActualTwoCapComplement x d S.completion))
    (ht:A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (ActualTwoCapComplement x d S.completion)))
    (D:MetricSpace ClosedBall4) (tD:D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace ClosedBall4))
    (dR:∀a b:(outgoingComplementOpen x d),D.toEMetricSpace.edist ((actualOutgoingClosedBallPoint x d) a) ((actualOutgoingClosedBallPoint x d) b)=(ambientIntrinsic (𝓡∂ 4) (capDownstairsMetric x d n hn g) (capPuncturedBallOpen x d)) ((actualOutgoingClosedBallPoint x d) a) ((actualOutgoingClosedBallPoint x d) b))
    (O:Set (capAttachmentBall x d)):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∀ gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    (∀a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b) →
    (∀y:O,OutgoingGlobalCapMetricAt x d n S hn g gX y.val) →
    letI:=A
    ∀T:O→Completion (ActualTwoCapComplement x d S.completion),IsOpenEmbedding T →
    (∀y:O,Tendsto (fun a:ActualTwoCapComplement x d S.completion=>(a:Completion _)) (comap Subtype.val (𝓝 (originalFilledOutgoingAttachmentPoint x d S.completion y.val))) (𝓝 (T y))) →
    ∀center:O,∃B:Set O,IsOpen B ∧ center∈B ∧ ∀y∈B,∀z∈B,
      FullCompletedDistanceReadback A (T y) (T z) (D.toEMetricSpace.edist ((outgoingAttachmentClosedPoint x d) y.val) ((outgoingAttachmentClosedPoint x d) z.val)):=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro gX metric localD
  letI:=A
  intro T oT tr center
  obtain ⟨U,oU,uy,eq⟩:=localD center
  let m:O→ClosedBall4:=fun y=>(outgoingAttachmentClosedPoint x d) y.val
  have cm:Continuous m:=((outgoingAttachmentClosedPoint_isOpenEmbedding x d).continuous).comp continuous_subtype_val
  refine ⟨Subtype.val ⁻¹' U,oU.preimage continuous_subtype_val,uy,?_⟩
  intro y yU z zU
  apply localOpenChartTwoPointReadback T oT _ _ (fun p q=>D.toEMetricSpace.edist (m p) (m q))
    ((oldTopology_continuous_edist D tD).comp ((cm.comp continuous_fst).prodMk (cm.comp continuous_snd))) (Subtype.val ⁻¹' U) (oU.preimage continuous_subtype_val) _ y z yU zU
  intro p pu q qu a b ep eQ
  obtain ⟨ua,up,ia⟩:=filledOutgoingCompletion_regularFibre x d S.completion p.val a
    (completedTrace_hasSource x d n S hS hn k A ht _ a _ (tr p) ep)
  obtain ⟨vb,vq,ib⟩:=filledOutgoingCompletion_regularFibre x d S.completion q.val b
    (completedTrace_hasSource x d n S hS hn k A ht _ b _ (tr q) eQ)
  rw [metric,←ia,←ib]
  change _=D.toEMetricSpace.edist ((outgoingAttachmentClosedPoint x d) p.val) ((outgoingAttachmentClosedPoint x d) q.val)
  rw [←up,←vq]
  exact (eq ua vb (up ▸ pu) (vq ▸ qu)).trans (dR ua vb).symm
#print axioms originalOutgoingFullTwoPointDistance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

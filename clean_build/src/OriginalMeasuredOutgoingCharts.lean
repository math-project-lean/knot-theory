import OriginalOutgoingOpenTraceReceiver
import LiteralTraceMassComparison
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

def PhysicalMassOnOutgoingCharts
    (A:EMetricSpace (ActualTwoCapComplement x d S.completion))
    (mu:Measure (ActualTwoCapAttachment x d S.completion)):Prop:=
  letI:=A
  letI : MeasurableSpace (Completion (ActualTwoCapComplement x d S.completion)):=borel _
  ∃ zeta:Measure (Completion (ActualTwoCapComplement x d S.completion)),
    IsFiniteMeasure zeta ∧ Measure.IsOpenPosMeasure zeta ∧
    MeasurePreserving (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _)) (attachment731RegularMeasure x d n S mu) zeta ∧
    ∀ (O:Set (capAttachmentBall x d)),IsOpen O → OutgoingOpenTrace x d n S A O →
    ∃ T:O→Completion (ActualTwoCapComplement x d S.completion),IsOpenEmbedding T ∧
      (∀a:(outgoingComplementOpen x d),∀h:a.val∈O,T ⟨a.val,h⟩=(outgoingComplementInclusion x d S.completion a:Completion _)) ∧
      (∀y:O,Tendsto (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _))
        (comap Subtype.val (𝓝 (originalFilledOutgoingAttachmentPoint x d S.completion y.val))) (𝓝 (T y))) ∧
      ∀ B:Set O,MeasurableSet B→zeta (T '' B)=mu ((fun y:O=>originalFilledOutgoingAttachmentPoint x d S.completion y.val) '' B)

theorem originalPhysicalOutgoingChartMass (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
    (A:EMetricSpace (ActualTwoCapComplement x d S.completion))
    (ht:A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (ActualTwoCapComplement x d S.completion)))
    (mu:Measure (ActualTwoCapAttachment x d S.completion)) (nul:mu (actualTwoCapDivisor x d S.completion)=0)
    (complete:PhysicalCompletedMeasure A (attachment731RegularMeasure x d n S mu)):
    PhysicalMassOnOutgoingCharts x d n S A mu:=by
  letI := actualTwoCapAttachment_t2Space x d S.completion
  let rho:=attachment731RegularMeasure x d n S mu
  have rev:=attachment731_regular_reconstruction x d n S mu nul
  have cv:Continuous (Subtype.val : ActualTwoCapComplement x d S.completion→ActualTwoCapAttachment x d S.completion):=continuous_subtype_val
  have mv:= (actualTwoCapComplementOpen x d S.completion).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  letI:=A
  letI : MeasurableSpace (Completion (ActualTwoCapComplement x d S.completion)):=borel _
  letI : BorelSpace (Completion (ActualTwoCapComplement x d S.completion)):=⟨rfl⟩
  obtain ⟨zeta,finite,pos,_,mp,_,_,mass⟩:=complete
  refine ⟨zeta,finite,pos,mp,?_⟩
  intro O oO ot
  obtain ⟨T,emb,ag,tr⟩:=ot
  refine ⟨T,emb,ag,tr,?_⟩
  intro B borelB
  have eq:=chosenPhysicalTraceFibre A ht (Subtype.val : (outgoingComplementOpen x d)→(capAttachmentBall x d))
    (outgoingComplementInclusion x d S.completion) Subtype.val cv (originalFilledOutgoingAttachmentPoint x d S.completion) O
    (actualFullRegularFilter_neBot x d n S hS hn k) (filledOutgoingCompletion_regularFibre x d S.completion) T ag tr
  rw [mass _ (emb.measurableEmbedding.measurableSet_image.mpr borelB)]
  have pre:=@traceMeasure_preimages (ActualTwoCapComplement x d S.completion) O (ActualTwoCapAttachment x d S.completion) (Completion (ActualTwoCapComplement x d S.completion)) (Subtype.val : ActualTwoCapComplement x d S.completion→ActualTwoCapAttachment x d S.completion)
    (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _)) (fun y:O=>originalFilledOutgoingAttachmentPoint x d S.completion y.val) T eq B
  rw [pre]
  exact (mv.map_apply rho _).symm.trans (congrArg (fun u:Measure (ActualTwoCapAttachment x d S.completion)=>u _) rev)
#print axioms originalPhysicalOutgoingChartMass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

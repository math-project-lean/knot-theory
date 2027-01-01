import ExactOppositeCapSeparation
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

def PhysicalMeasuredJoinedCharts (A:EMetricSpace (ActualTwoCapComplement x d S.completion)) (mu:Measure (ActualTwoCapAttachment x d S.completion))
    (I:Set incomingCapBall) (O:Set (capAttachmentBall x d)):Prop:=
  letI:=A
  letI : MeasurableSpace (Completion (ActualTwoCapComplement x d S.completion)):=borel _
  ∃ (Ti:I→Completion (ActualTwoCapComplement x d S.completion)) (To:O→Completion (ActualTwoCapComplement x d S.completion)),
     IsOpenEmbedding (Sum.elim Ti To) ∧
     (∀y:I,Tendsto (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _))
       (comap Subtype.val (𝓝 (originalFilledIncomingAttachmentPoint x d S.completion y.val))) (𝓝 (Ti y))) ∧
     (∀y:O,Tendsto (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _))
       (comap Subtype.val (𝓝 (originalFilledOutgoingAttachmentPoint x d S.completion y.val))) (𝓝 (To y))) ∧
     ∀ B:Set (I ⊕ O),@MeasurableSet (I ⊕ O) (borel _) B →
       (Measure.map (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _)) (attachment731RegularMeasure x d n S mu)) ((Sum.elim Ti To) '' B)=
         mu ((Sum.elim (fun y:I=>originalFilledIncomingAttachmentPoint x d S.completion y.val)
           (fun y:O=>originalFilledOutgoingAttachmentPoint x d S.completion y.val)) '' B)

theorem originalPhysicalMeasuredJoinedCharts (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
    (A:EMetricSpace (ActualTwoCapComplement x d S.completion))
    (ht:A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (ActualTwoCapComplement x d S.completion)))
    (mu:Measure (ActualTwoCapAttachment x d S.completion)) (nul:mu (actualTwoCapDivisor x d S.completion)=0)
    (complete:PhysicalCompletedMeasure A (attachment731RegularMeasure x d n S mu)) (sep:FullTraceAvoidsOutsideIncomingPatch x d n S A)
    (I:Set incomingCapBall) (O:Set (capAttachmentBall x d)) (inc:IncomingOpenTrace x d n S A I) (out:OutgoingOpenTrace x d n S A O):
    PhysicalMeasuredJoinedCharts x d n S A mu I O:=by
  letI:=actualTwoCapAttachment_t2Space x d S.completion
  let rho:=attachment731RegularMeasure x d n S mu
  have rev:=attachment731_regular_reconstruction x d n S mu nul
  have cv:Continuous (Subtype.val : ActualTwoCapComplement x d S.completion→ActualTwoCapAttachment x d S.completion):=continuous_subtype_val
  have mv:= (actualTwoCapComplementOpen x d S.completion).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  letI:=A
  letI : MeasurableSpace (Completion (ActualTwoCapComplement x d S.completion)):=borel _
  letI : BorelSpace (Completion (ActualTwoCapComplement x d S.completion)):=⟨rfl⟩
  letI : MeasurableSpace (I ⊕ O):=borel _
  letI : BorelSpace (I ⊕ O):=⟨rfl⟩
  obtain ⟨zeta,_,_,_,mp,_,_,mass⟩:=complete
  obtain ⟨Ti,ei,ai,ti⟩:=inc
  obtain ⟨To,eo,ao,trO⟩:=out
  have ne:∀i:I,∀o:O,Ti i≠To o:=by
    intro i o eq
    obtain ⟨V,_,inside,outside⟩:=fullTraceIncomingOutgoingSeparated x d n S A sep i.val
    exact outside o.val (To o) (trO o) (subset_closure (eq ▸ inside (Ti i) (ti i)))
  have ij:Injective (Sum.elim Ti To):=by
    intro p q eq
    cases p with
    | inl i =>
      cases q with
      | inl j => exact congrArg Sum.inl (ei.injective eq)
      | inr o => exact (ne i o eq).elim
    | inr o =>
      cases q with
      | inl i => exact (ne i o eq.symm).elim
      | inr z => exact congrArg Sum.inr (eo.injective eq)
  have e:=ei.sumElim eo ij
  refine ⟨Ti,To,e,ti,trO,?_⟩
  intro B mb
  let P:= Sum.elim (fun y:I=>originalFilledIncomingAttachmentPoint x d S.completion y.val) (fun y:O=>originalFilledOutgoingAttachmentPoint x d S.completion y.val)
  have fi:=chosenPhysicalTraceFibre A ht (Subtype.val : incomingComplementOpen→incomingCapBall)
    (incomingComplementInclusion x d S.completion) Subtype.val cv (originalFilledIncomingAttachmentPoint x d S.completion) I
    (actualFullRegularFilter_neBot x d n S hS hn k) (filledIncomingCompletion_regularFibre x d S.completion) Ti ai ti
  have fo:=chosenPhysicalTraceFibre A ht (Subtype.val : outgoingComplementOpen x d→capAttachmentBall x d)
    (outgoingComplementInclusion x d S.completion) Subtype.val cv (originalFilledOutgoingAttachmentPoint x d S.completion) O
    (actualFullRegularFilter_neBot x d n S hS hn k) (filledOutgoingCompletion_regularFibre x d S.completion) To ao trO
  have fiber:∀ y:I⊕O,∀ r:ActualTwoCapComplement x d S.completion, Sum.elim Ti To y=(r:Completion _) ↔ P y=r.val:=by
    rintro (y|y) r
    · exact fi y r
    · exact fo y r
  rw [mp.map_eq,mass _ (e.measurableEmbedding.measurableSet_image.mpr mb)]
  have pre:=@traceMeasure_preimages (ActualTwoCapComplement x d S.completion) (I⊕O) (ActualTwoCapAttachment x d S.completion) (Completion (ActualTwoCapComplement x d S.completion)) (Subtype.val : ActualTwoCapComplement x d S.completion→ActualTwoCapAttachment x d S.completion)
    (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _)) P (Sum.elim Ti To) fiber B
  rw [pre]
  exact (mv.map_apply rho _).symm.trans (congrArg (fun u:Measure (ActualTwoCapAttachment x d S.completion)=>u _) rev)
#print axioms originalPhysicalMeasuredJoinedCharts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

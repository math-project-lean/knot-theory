import FullScalarShortPathLocalization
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

def FilledLocalPairwiseMetric :
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion) → ActualTwoCapAttachment x d S.completion → Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  fun gX y=>∀ U:Set (ActualTwoCapAttachment x d S.completion),IsOpen U → y∈U →
    ∃ V:Set (ActualTwoCapAttachment x d S.completion),IsOpen V ∧ y∈V ∧ V⊆U ∧ ∀ (a b:ActualTwoCapComplement x d S.completion),
      a.val∈V → b.val∈V → ambientIntrinsic (𝓡 4) gX.tensor univ a b=ambientIntrinsic (𝓡 4) gX.tensor (Subtype.val ⁻¹' U) a b

theorem fullTrace_exactLocalPairwiseMetric (y:ActualTwoCapAttachment x d S.completion)
    (nonbot:(comap (Subtype.val : ActualTwoCapComplement x d S.completion→ActualTwoCapAttachment x d S.completion) (𝓝 y)).NeBot):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∀ (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion)) (A:EMetricSpace (ActualTwoCapComplement x d S.completion)),
    (∀a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b) → FilledPointShortPathLocalization x d n S gX y →
    (letI:=A;∃p:Completion (ActualTwoCapComplement x d S.completion),Tendsto (fun a:ActualTwoCapComplement x d S.completion=>(a:Completion _)) (comap Subtype.val (𝓝 y)) (𝓝 p)) →
    FilledLocalPairwiseMetric x d n S gX y:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro gX A hm loc tr
  letI:=A
  obtain ⟨p,tp⟩:=tr
  intro U ou yu
  obtain ⟨V,ov,yv,vu,e,ep,short⟩:=loc U ou yu
  obtain ⟨B,ob,yb,close⟩:=@fullTrace_pairwiseSmall (ActualTwoCapComplement x d S.completion) (ActualTwoCapAttachment x d S.completion) A _ Subtype.val y p tp nonbot e ep
  refine ⟨V ∩ B,ov.inter ob,⟨yv,yb⟩,inter_subset_left.trans vu,?_⟩
  intro a b ha hb
  apply (ambientDistanceCutoff (𝓡 4) (fun l path sl=>short a b l ha.1 path sl)).2
  rw [←hm]
  exact close a b ha.2 hb.2
#print axioms fullTrace_exactLocalPairwiseMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

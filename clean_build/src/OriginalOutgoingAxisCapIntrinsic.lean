import ExactPatchIntrinsicTransport
import ExactSingularCenteredMetricLocality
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

def OutgoingFilledPairwiseCapMetric (hn:0<n) (g:∀ _z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ] ℝ):
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion) → (capAttachmentBall x d) → Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  fun gX y=>∀ U:Set (capAttachmentBall x d),IsOpen U → y∈U →
    ∃ V:Set (capAttachmentBall x d),IsOpen V ∧ y∈V ∧ V⊆U ∧ ∀ a b:(outgoingComplementOpen x d),a.val∈V → b.val∈V →
      ambientIntrinsic (𝓡 4) gX.tensor univ (outgoingComplementInclusion x d S.completion a) (outgoingComplementInclusion x d S.completion b)=
      ambientIntrinsic (𝓡 4) (actualOutgoingMetricTensor x d n hn g) (Subtype.val ⁻¹' U) a b

theorem originalOutgoingCapPairwiseMetric (hn:0<n) (y:(capAttachmentBall x d)):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∀ (g:∀ _z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ] ℝ) (gamma:ℝ) (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion)),
    ActualSameCapMetricRestrictions x d n S hn g gamma gX →
    FilledLocalPairwiseMetric x d n S gX (originalFilledOutgoingAttachmentPoint x d S.completion y) →
    OutgoingFilledPairwiseCapMetric x d n S hn g gX y:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro g gamma gX res loc U ou yu
  let p:=originalFilledOutgoingAttachmentPoint x d S.completion
  let i: (outgoingComplementOpen x d) → ActualTwoCapComplement x d S.completion := outgoingComplementInclusion x d S.completion
  let Q:Set (ActualTwoCapComplement x d S.completion):=Subtype.val ⁻¹' (p '' U)
  have op:=filledOutgoingAttachmentPoint_open x d S.completion
  obtain ⟨B,ob,yB,bu,eq⟩:=loc (p '' U) (op.isOpenMap _ ou) ⟨y,yu,rfl⟩
  have pre:p ⁻¹' B ⊆ U := fun _ hh=>by
    obtain ⟨w,hw,ee⟩:=bu hh
    exact op.injective ee ▸ hw
  refine ⟨p ⁻¹' B,ob.preimage op.continuous,yB,pre,?_⟩
  intro a b ha hb
  have localized:=eq (i a) (i b) ha hb
  let e:=outgoingPieceDiffeomorph x d S.completion a
  have ef:(e:(outgoingComplementOpen x d)→ActualTwoCapComplement x d S.completion)=i:=funext (outgoingPieceDiffeomorph_apply x d S.completion a)
  have sub:Q⊆e.target:=by
    rw [show e.target=range i from outgoingPieceDiffeomorph_target x d S.completion a]
    rintro q ⟨w,_,e0⟩
    obtain ⟨c,_,cw⟩:=filledOutgoingCompletion_regularFibre x d S.completion w q e0
    exact ⟨c,cw⟩
  have hpre:(i ⁻¹' Q)=(Subtype.val ⁻¹' U : Set (outgoingComplementOpen x d)):=by
    ext c
    change p c.val∈p '' U ↔ c.val∈U
    exact op.injective.mem_set_image
  have hc:=originalPatchIntrinsic_eq e (outgoingPieceDiffeomorph_mem_source x d S.completion a) (actualOutgoingMetricTensor x d n hn g)
    (fun q=>gX.tensor q) (by rw [ef];exact res.1) Q sub a b
  rw [ef,hpre] at hc
  exact localized.trans hc
#print axioms originalOutgoingCapPairwiseMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

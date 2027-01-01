import OriginalMeasuredOutgoingCharts
import ExactMeasuredIncomingOpenChart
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

theorem actualTwoCap_filledSides_ne (y:incomingCapBall) (z:capAttachmentBall x d):
    originalFilledIncomingAttachmentPoint x d S.completion y ≠ originalFilledOutgoingAttachmentPoint x d S.completion z := by
  intro e
  have clash: (Sum.inr y : (capAttachmentBall x d) ⊕ incomingCapBall)=Sum.inl z:=
    (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective e
  cases clash

def FullTraceAvoidsOutsideIncomingPatch (A:EMetricSpace (ActualTwoCapComplement x d S.completion)):Prop:=
  letI:=A
  ∀ y:incomingCapBall,∀ U:Set incomingCapBall,IsOpen U → y∈U →
    ∃ V:Set (Completion (ActualTwoCapComplement x d S.completion)), IsOpen V ∧
      (∀ p:Completion (ActualTwoCapComplement x d S.completion),Tendsto (fun a:ActualTwoCapComplement x d S.completion=>(a:Completion _))
        (comap Subtype.val (𝓝 (originalFilledIncomingAttachmentPoint x d S.completion y))) (𝓝 p) → p∈V) ∧
      ∀ (w:ActualTwoCapAttachment x d S.completion), w∉originalFilledIncomingAttachmentPoint x d S.completion '' U →
      ∀ p:Completion (ActualTwoCapComplement x d S.completion),Tendsto (fun a:ActualTwoCapComplement x d S.completion=>(a:Completion _))
        (comap Subtype.val (𝓝 w)) (𝓝 p) → p∉closure V

theorem originalFullTraceAvoidsOutsideIncomingPatch (hS:S.GeometryConditions) (hn:0<n) (k:Circle):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∀ (g:∀ _z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ] ℝ) (gamma:ℝ)
    (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion)), ActualSameCapMetricRestrictions x d n S hn g gamma gX →
  ∀ (A:EMetricSpace (ActualTwoCapComplement x d S.completion)),
    (∀a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b) → FullTraceAvoidsOutsideIncomingPatch x d n S A :=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro g gamma gX res A hm
  letI:=A
  intro y U oU yu
  obtain ⟨F,K,_,cf,hK,_,_,zero,_,out,sm,bd⟩:=incoming747_actual_global_neighborhood_sensor x d n S hS hn y U oU yu g gamma gX res
  obtain ⟨φ,cφ,_,read⟩:=originalPhysicalScalarReadsFullTrace x d n S hS hn k gX F cf (sm.of_le (by simp)) K hK bd A hm
  refine ⟨φ ⁻¹' Iio (1/2:ℝ),isOpen_Iio.preimage cφ,?_,?_⟩
  · intro p tr
    change φ p < 1/2
    rw [read _ _ tr,zero]
    norm_num
  · intro w nw p tr inside
    have sub:closure (φ ⁻¹' Iio (1/2:ℝ)) ⊆ φ ⁻¹' Iic (1/2:ℝ):=
      closure_minimal (by intro z hz; change φ z ≤ 1/2; exact le_of_lt (show φ z < 1/2 from hz)) (isClosed_Iic.preimage cφ)
    have z:φ p ≤ 1/2:=sub inside
    rw [read _ _ tr,out w nw] at z
    norm_num at z

theorem fullTraceIncomingOutgoingSeparated (A:EMetricSpace (ActualTwoCapComplement x d S.completion))
    (s:FullTraceAvoidsOutsideIncomingPatch x d n S A):
    letI:=A
    ∀ y:incomingCapBall, ∃ V:Set (Completion (ActualTwoCapComplement x d S.completion)), IsOpen V ∧
      (∀ p:Completion (ActualTwoCapComplement x d S.completion),Tendsto (fun a:ActualTwoCapComplement x d S.completion=>(a:Completion _))
        (comap Subtype.val (𝓝 (originalFilledIncomingAttachmentPoint x d S.completion y))) (𝓝 p) → p∈V) ∧
      ∀ (z:capAttachmentBall x d) (p:Completion (ActualTwoCapComplement x d S.completion)),
        Tendsto (fun a:ActualTwoCapComplement x d S.completion=>(a:Completion _))
          (comap Subtype.val (𝓝 (originalFilledOutgoingAttachmentPoint x d S.completion z))) (𝓝 p) → p∉closure V:=by
  letI:=A
  intro y
  obtain ⟨V,oV,inside,out⟩:=s y univ isOpen_univ (mem_univ y)
  refine ⟨V,oV,inside,?_⟩
  intro z p tr
  apply out _ _ p tr
  rintro ⟨i,_,eq⟩
  exact actualTwoCap_filledSides_ne x d n S i z eq
#print axioms originalFullTraceAvoidsOutsideIncomingPatch
#print axioms fullTraceIncomingOutgoingSeparated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

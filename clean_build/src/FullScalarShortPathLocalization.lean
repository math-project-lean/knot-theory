import ExactR013TwoMeasuredCollars
import FullTracePairwiseSmall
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

def FilledPointShortPathLocalization :
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion) → ActualTwoCapAttachment x d S.completion → Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  fun gX y=> ∀ U:Set (ActualTwoCapAttachment x d S.completion),IsOpen U → y∈U →
    ∃ V:Set (ActualTwoCapAttachment x d S.completion), IsOpen V ∧ y∈V ∧ V⊆U ∧ ∃ eps:ℝ,0<eps ∧
    ∀ (a b:ActualTwoCapComplement x d S.completion) (L:ℝ),a.val∈V →
      ambientPathLength (𝓡 4) gX.tensor univ a b L → L<eps →
      ambientPathLength (𝓡 4) gX.tensor (Subtype.val ⁻¹' U) a b L

theorem fullScalar_shortPathLocalization {Y:Type*} [TopologicalSpace Y] (p:Y→ActualTwoCapAttachment x d S.completion) (cp:Continuous p):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∀ (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion)),
    (∀ y:Y,∀U:Set Y,IsOpen U → y∈U →
      ∃ (H:ActualTwoCapAttachment x d S.completion→ℝ) (K:ℝ),Continuous H ∧ 0<K ∧ H (p y)=0 ∧ (∀z∉p '' U,H z=1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) 1 (fun a:ActualTwoCapComplement x d S.completion=>H a.val) ∧
        ∀ a v,abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (fun z:ActualTwoCapComplement x d S.completion=>H z.val) a v) ≤ K * Real.sqrt (gX.tensor a v v)) →
    ∀ y:Y,FilledPointShortPathLocalization x d n S gX (p y):=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro gX sens y U oU yu
  obtain ⟨H,K,ch,hk,zero,out,sm,bd⟩:=sens y (p ⁻¹' U) (oU.preimage cp) yu
  let V:=H ⁻¹' Iio (1/2:ℝ)
  have ey: p y∈V:=by change H (p y)<1/2; rw [zero];norm_num
  have outside:∀ z∉U,H z=1:=by
    intro z nz
    apply out
    rintro ⟨a,ha,rfl⟩
    exact nz ha
  have sub:V ⊆ U:=by
    intro z hz
    by_contra bad
    change H z<1/2 at hz
    rw [outside z bad] at hz
    norm_num at hz
  refine ⟨V,isOpen_Iio.preimage ch,ey,sub,1/(2*K),by positivity,?_⟩
  intro a b l ha path short
  have q: l*(2*K)<1:=(lt_div_iff₀ (by positivity)).mp short
  apply (ambientPath_scalar_budget (𝓡 4) (SourceSmoothMetricQuadratic.smoothMetricQuadratic_contMDiff gX).continuous
    (fun a:ActualTwoCapComplement x d S.completion=>H a.val) sm K hk.le bd (Subtype.val ⁻¹' U) (fun z hz=>outside z.val hz) path).2
  change H a.val<1/2 at ha
  nlinarith only [q,ha]
#print axioms fullScalar_shortPathLocalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

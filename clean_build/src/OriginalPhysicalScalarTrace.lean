import OriginalFullRegularFilter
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
theorem originalPhysicalScalarReadsFullTrace (hS:S.GeometryConditions) (hn:0<n) (k:Circle) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
    (F:ActualTwoCapAttachment x d S.completion→ℝ) (_cf:Continuous F)
    (_sF:ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) 1 (F ∘ (Subtype.val : ActualTwoCapComplement x d S.completion→_)))
    (K:ℝ) (_hk:0<K)
    (_bd:∀q v,(abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (F ∘ (Subtype.val : ActualTwoCapComplement x d S.completion→_)) q v))
      ≤K*Real.sqrt (gX.tensor q v v))
    (A:EMetricSpace (ActualTwoCapComplement x d S.completion))
    (_phys:∀a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b),
    letI:=A
    ∃ phi:Completion (ActualTwoCapComplement x d S.completion)→ℝ,Continuous phi ∧
      (∀ a:ActualTwoCapComplement x d S.completion,phi (a:Completion _)=F a.val) ∧
      ∀ (w:ActualTwoCapAttachment x d S.completion) (p:Completion (ActualTwoCapComplement x d S.completion)),
        Tendsto (fun a:ActualTwoCapComplement x d S.completion=>(a:Completion _))
          (comap Subtype.val (𝓝 w)) (𝓝 p) → phi p=F w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro gX F cf sF K hk bd A hm
  have lo := actualPhysicalScalarLipschitz (𝓡 4) gX.tensor
    (SourceSmoothMetricQuadratic.smoothMetricQuadratic_contMDiff gX).continuous
    (F ∘ (Subtype.val : ActualTwoCapComplement x d S.completion→_)) sF K hk bd A hm
  letI:=A
  let fr : ActualTwoCapComplement x d S.completion→ℝ:=F ∘ (Subtype.val : ActualTwoCapComplement x d S.completion→_)
  have uf:@UniformContinuous (ActualTwoCapComplement x d S.completion) ℝ A.toPseudoEMetricSpace.toUniformSpace _ fr:=lo.uniformContinuous
  refine ⟨Completion.extension fr,Completion.continuous_extension,Completion.extension_coe uf,?_⟩
  intro w p trace
  exact @completionScalar_readback (ActualTwoCapComplement x d S.completion) A fr uf _ (actualFullRegularFilter_neBot x d n S hS hn k w) p trace (F w) (cf.continuousAt.tendsto.comp tendsto_comap)
#print axioms originalPhysicalScalarReadsFullTrace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

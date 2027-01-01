import Outgoing762GlobalRegularSensor
import Outgoing762PatchNeighborhoodSensor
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
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
universe u
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) : MeasurableSpace (CapFilledCarrier x d n) := borel _

theorem outgoing762_actual_global_neighborhood_sensor (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
    (hn : 0<n) (k : Circle) (y : (capAttachmentBall x d))
    (U : Set (capAttachmentBall x d)) (hU : IsOpen U) (hy : y∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma : ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
      (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V →
      ActualSameCapMetricRestrictions x d n S hn g gamma gX →
      ∃ (H : ActualTwoCapAttachment x d S.completion → ℝ) (K : ℝ) (C : Set (capAttachmentBall x d)),
        Continuous H ∧ 0<K ∧ IsCompact C ∧ C⊆U ∧
        H (originalFilledOutgoingAttachmentPoint x d S.completion y)=0 ∧
        (∀ z∉originalFilledOutgoingAttachmentPoint x d S.completion '' C,H z=1) ∧
        (∀ z∉originalFilledOutgoingAttachmentPoint x d S.completion '' U,H z=1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun z : ActualTwoCapComplement x d S.completion => H z.val) ∧
        ∀ z v,abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ)
          (fun z : ActualTwoCapComplement x d S.completion => H z.val) z v) ≤ K*Real.sqrt (gX.tensor z v v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro g gamma sigma nu W V gX tuple res
  obtain ⟨f,C,K,cf,zero,hC,cU,out,hK,sm,down⟩ :=
    outgoing762_patch_neighborhood_sensor x d n S hn k y U hU hy g sigma nu W V tuple
  have global := outgoing762_global_regular_sensor x d S hn g f C hC out sm K hK down gX res.1
  refine ⟨outgoing762FilledScalar x d S.completion f,K,C,
    outgoing762FilledScalar_continuous x d S.completion f cf C hC out,hK,hC,cU,?_,
    outgoing762FilledScalar_outside x d S.completion f C out,?_,global⟩
  · rw [outgoing762FilledScalar_readback,zero]
  · intro z hz
    exact outgoing762FilledScalar_outside x d S.completion f C out z
      (fun hc => hz ((Set.image_mono cU) hc))
#print axioms outgoing762_actual_global_neighborhood_sensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

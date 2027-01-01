import Incoming742GlobalRegularSensor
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

theorem incoming742_actual_global_separator (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
    (hS : S.GeometryConditions) (hn : 0<n) (y0 y1 : incomingCapBall) (different : y0≠y1) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma : ℝ)
      (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion)),
      ActualSameCapMetricRestrictions x d n S hn g gamma gX →
      ∃ (H : ActualTwoCapAttachment x d S.completion → ℝ) (K : ℝ) (C : Set incomingCapBall),
        Continuous H ∧ 0<K ∧ IsCompact C ∧
        (∀ z∉originalFilledIncomingAttachmentPoint x d S.completion '' C,H z=1) ∧
        H (originalFilledIncomingAttachmentPoint x d S.completion y0)=0 ∧
        H (originalFilledIncomingAttachmentPoint x d S.completion y1)=1 ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun z : ActualTwoCapComplement x d S.completion => H z.val) ∧
        ∀ z v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ)
          (fun z : ActualTwoCapComplement x d S.completion => H z.val) z v) ≤
            K*Real.sqrt (gX.tensor z v v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro g gamma gX res
  obtain ⟨a,ha⟩ := incomingNativeBallMap_surjective n hn y0
  obtain ⟨b,hb⟩ := incomingNativeBallMap_surjective n hn y1
  have diff : incomingNativeBallMap n a≠incomingNativeBallMap n b := by rwa [ha,hb]
  obtain ⟨_,_,f,C,K,_,_,_,cf,_,_,fa,fb,hC,out,hK,_,_,_,sm,down⟩ :=
    incoming738_actual_separator_complete x d S hS hn a b diff
  have global := incoming742_global_regular_sensor x d S hn f C hC out sm K hK down gX res.2.1
  refine ⟨incoming742FilledScalar x d S.completion f,K,C,
    incoming742FilledScalar_continuous x d S.completion f cf C hC out,hK,hC,
    incoming742FilledScalar_outside x d S.completion f C out,?_,?_,global⟩
  · rw [incoming742FilledScalar_readback,←ha,fa]
  · rw [incoming742FilledScalar_readback,←hb,fb]
#print axioms incoming742_actual_global_separator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

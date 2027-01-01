import Outgoing762FilledExtension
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

theorem outgoing762FilledScalar_continuous (f : (capAttachmentBall x d) → ℝ) (cf : Continuous f)
    (C : Set (capAttachmentBall x d)) (hC : IsCompact C) (out : ∀ q∉C,f q=1) :
    Continuous (outgoing762FilledScalar x d G f) := by
  letI := actualTwoCapAttachment_t2Space x d G
  have oi := filledOutgoingAttachmentPoint_open x d G
  have closed : IsClosed (originalFilledOutgoingAttachmentPoint x d G '' C) := (hC.image oi.continuous).isClosed
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z ∈ range (originalFilledOutgoingAttachmentPoint x d G)
  · obtain ⟨q,rfl⟩ := h
    apply oi.continuousAt_iff.mp
    have eq : outgoing762FilledScalar x d G f ∘ originalFilledOutgoingAttachmentPoint x d G=f :=
      funext (outgoing762FilledScalar_readback x d G f)
    rw [eq]
    exact cf.continuousAt
  · have hz : z ∉ originalFilledOutgoingAttachmentPoint x d G '' C := fun hz=> h (image_subset_range _ _ hz)
    have eqc : outgoing762FilledScalar x d G f =ᶠ[𝓝 z] (fun _=>1) := by
      filter_upwards [closed.isOpen_compl.mem_nhds hz] with q hq
      exact outgoing762FilledScalar_outside x d G f C out q hq
    exact continuousAt_const.congr_of_eventuallyEq eqc

#print axioms outgoing762FilledScalar_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

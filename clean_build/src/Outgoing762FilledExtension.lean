import OriginalFullAttachmentFibreReadback
import Outgoing760SameR013OrdinarySensor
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

def outgoing762FilledScalar (f : (capAttachmentBall x d) → ℝ) : ActualTwoCapAttachment x d G → ℝ := by
  classical
  exact fun z => if h : z ∈ range (originalFilledOutgoingAttachmentPoint x d G)
    then f (Classical.choose h) else 1

theorem outgoing762FilledScalar_readback (f : (capAttachmentBall x d) → ℝ) (q : (capAttachmentBall x d)) :
    outgoing762FilledScalar x d G f (originalFilledOutgoingAttachmentPoint x d G q)=f q := by
  classical
  unfold outgoing762FilledScalar
  rw [dite_eq_left (mem_range_self q)]
  exact congrArg f ((filledOutgoingAttachmentPoint_open x d G).injective (Classical.choose_spec (mem_range_self q)))

theorem outgoing762FilledScalar_outside (f : (capAttachmentBall x d) → ℝ) (C : Set (capAttachmentBall x d))
    (out : ∀ q∉C,f q=1) (z : ActualTwoCapAttachment x d G)
    (hz : z ∉ originalFilledOutgoingAttachmentPoint x d G '' C) :
    outgoing762FilledScalar x d G f z=1 := by
  classical
  unfold outgoing762FilledScalar
  split_ifs with h
  · apply out
    intro hc
    exact hz ⟨Classical.choose h,hc,Classical.choose_spec h⟩
  · rfl
#print axioms outgoing762FilledScalar_readback
#print axioms outgoing762FilledScalar_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

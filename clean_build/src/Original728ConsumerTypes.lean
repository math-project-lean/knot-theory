import ExactR013OutgoingGlobalLengthConvergence
import Incoming727ActualLengthSequence
import OriginalOutgoing728AtomicPosting
import OriginalIncoming728AtomicPosting
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

def Original728ApproximationBundle (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀ (U : TopologicalSpace.Opens (CapFilledCarrier x d n)) (a b : CapFilledCarrier x d n),
      a∉range (capBranchInclusion x d n) → b∉range (capBranchInclusion x d n) →
      ∀ l,ambientPathLength (𝓡∂ 4) g U a b l → ∃ L : ℕ → ℝ,
        (∀ j,ambientPathLength (𝓡∂ 4) g ((U : Set _)∩(range (capBranchInclusion x d n))ᶜ) a b (L j)) ∧
        (∀ j,|L j-l|<1/((j:ℝ)+1)) ∧ Tendsto L atTop (𝓝 l)) ∧
    (∀ (U : Set incomingCapBall),IsOpen U →
      ∀ a b,a∉incomingCapDivisor → b∉incomingCapDivisor →
      ∀ l,ambientPathLength (𝓡 4) (SourceActualIncomingGlobalMetric001.incomingGlobalTensor x d S hn) U a b l →
      ∃ L : ℕ → ℝ,
        (∀ j,ambientPathLength (𝓡 4) (SourceActualIncomingGlobalMetric001.incomingGlobalTensor x d S hn)
          (U \ incomingCapDivisor) a b (L j)) ∧
        (∀ j,|L j-l|<1/((j:ℝ)+1)) ∧ Tendsto L atTop (𝓝 l))

def Original728SeamConsumers (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma : ℝ)
    (PO QO PI QI : Type*) [TopologicalSpace PO] [TopologicalSpace QO] [TopologicalSpace PI] [TopologicalSpace QI] : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀ (c0 : outgoingComplementOpen x d) (r0 : retainedOriginalComplementOpen x d S.completion gamma)
      (E : PO ≃ₜ QO) (cap : PO → outgoingComplementOpen x d) (ret : QO → retainedOriginalComplementOpen x d S.completion gamma),
      (∀ p,outgoingComplementInclusion x d S.completion (cap p)=retainedOriginalComplementInclusion x d S.completion gamma (ret (E p))) →
      BothPostedCurveCosts (actualOutgoingMetricTensor x d n hn g) (actualRetainedMetricTensor x d n S gamma) E cap ret ∧
      let D := range (outgoingComplementInclusion x d S.completion ∘ cap)
      D⊆range (outgoingComplementInclusion x d S.completion) ∩ range (retainedOriginalComplementInclusion x d S.completion gamma) ∧
      overlapPieceCosts (outgoingComplementInclusion x d S.completion) (actualOutgoingMetricTensor x d n hn g) D =
        overlapPieceCosts (retainedOriginalComplementInclusion x d S.completion gamma) (actualRetainedMetricTensor x d n S gamma) D) ∧
    (∀ (c0 : incomingComplementOpen) (r0 : retainedOriginalComplementOpen x d S.completion gamma)
      (E : PI ≃ₜ QI) (cap : PI → incomingComplementOpen) (ret : QI → retainedOriginalComplementOpen x d S.completion gamma),
      (∀ p,incomingComplementInclusion x d S.completion (cap p)=retainedOriginalComplementInclusion x d S.completion gamma (ret (E p))) →
      BothPostedCurveCosts (incomingDownstairsTensor x d S hn) (actualRetainedMetricTensor x d n S gamma) E cap ret ∧
      let D := range (incomingComplementInclusion x d S.completion ∘ cap)
      D⊆range (incomingComplementInclusion x d S.completion) ∩ range (retainedOriginalComplementInclusion x d S.completion gamma) ∧
      overlapPieceCosts (incomingComplementInclusion x d S.completion) (incomingDownstairsTensor x d S hn) D =
        overlapPieceCosts (retainedOriginalComplementInclusion x d S.completion gamma) (actualRetainedMetricTensor x d n S gamma) D)

#print axioms Original728ApproximationBundle
#print axioms Original728SeamConsumers
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
import KnotHolonomy.ContractRevision20261109.SourceCollarHodgeTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
set_option linter.style.haveILetI false
set_option maxHeartbeats 1800000
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261111.SourceActualCapSelectedOverlapHodge001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint FloerObjects
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open SourceMetricHodgeNaturality SourceCollarHodgeTransport
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open SourceActualTwoCapMetricPieces001 SourceActualTwoCapPieceDiffeomorph001
open SourceActualCapOrdinaryMetric001
open SourceActualIncomingMetricDescent001 SourceActualTwoCapMetricMeasure013
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (gamma : ℝ)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
variable (hn : 0 < n) (k : Circle)
    (g : ∀ z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : MeasureTheory.Measure (CapFilledCarrier x d n))
    (nuOut : MeasureTheory.Measure KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (V : TopologicalSpace.Opens KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4)
    (hphys : ActualOutgoingPhysicalTuple x d n S hn k g sigma nuOut W V)

/-- Exactly the exposed native g's already proved ordinary metric. -/
def sameWitnessOutgoingMetric :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    SmoothMetric (n := 4) (outgoingComplementOpen x d) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact
  actualOutgoingSmoothMetric x d n hn g hphys.2.2.2.1 hphys.2.2.1 hphys.1 hphys.2.1

end KnotHolonomy.ContractRevision20261111.SourceActualCapSelectedOverlapHodge001

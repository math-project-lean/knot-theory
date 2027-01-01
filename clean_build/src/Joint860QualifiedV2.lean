import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG03
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06ActualDistanceHessian
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04 GC05
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
theorem joint860_source_tensor_in_GC03_coordinates (hS : S.GeometryConditions)
    (e : Coord 4 ≃L[ℝ] Model 4) :
    ContDiff ℝ ∞ (fun z : Coord 4 =>
      actualCoverMetricTensor n (S.metricData.surfaceMetrics p)
        (S.metricData.normalConnections p) (e z)) :=
  (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).comp e.contDiff
#check GC06.actual_anchor_hessian
#check GG03Data.ofPhysical
#print axioms joint860_source_tensor_in_GC03_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306

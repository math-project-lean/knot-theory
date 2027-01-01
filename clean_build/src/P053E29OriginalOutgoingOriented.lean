import P037OrientedGeometry
import P037OutgoingGlobalCalibration
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOriented
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original GG40OutgoingAuxiliary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]

/-- Actual full outgoing atlas, refined by the prescribed negative physical
cap calibration and its single reflected signed-time collar calibration. -/
def nativeAtlas : NativeAtlasData (ActualOutgoingAuxiliaryNativeCap x d n hn) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P037OrientedGeometry.atlas (𝓡 4)
    (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
    (P037OutgoingCalibration.calibration x d n hn S anchor B hS)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)

theorem nativeAtlas_dimension : (nativeAtlas x d n hn S anchor B hS).dimension=4 := rfl

def laws : NativeAtlasLaws (nativeAtlas x d n hn S anchor B hS) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P037OrientedGeometry.laws (𝓡 4)
    (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
    (P037OutgoingCalibration.calibration x d n hn S anchor B hS)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)

/-- Original B.g and its own boundary-product tensor on the actual positive
charts. Both tangent slots and the base coordinate retain the exact map. -/
def nativeMetric : NativeMetricData (nativeAtlas x d n hn S anchor B hS) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P037OrientedGeometry.metric (𝓡 4)
    (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
    (P037OutgoingCalibration.calibration x d n hn S anchor B hS)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS)

theorem nativeMetric_all_slots (i) (z v w : NativeE 4) :
    (nativeMetric x d n hn S anchor B hS).tensor i z v w =
      (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor i.1
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm z)
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm v)
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm w) := rfl

#print axioms laws
#print axioms nativeMetric
#print axioms nativeMetric_all_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOriented

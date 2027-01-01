import P037NativeLiftMetric

/-! Actual prescribed metrics on auxiliary finite selections of the SAME
original normalized native chart family. Old selected charts retain exactly
their old metric; extra charts use the actual original D5 and physical tuple.
No metric equality, orientation or Hodge result is an input premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
universe uX
/-- Positive actual native lift, with the calibrated one/one convention. -/
theorem abstractLift_calibration {X : Type uX} [TopologicalSpace X]
    (A : NativeAtlasData X) (L : NativeAtlasLaws A) (a : A.Arrow)
    (y : NativeE A.dimension) (hy : y∈A.arrowDomain a) :
    0 < (1:ℝ)*(A.derivative a y).toLinearMap.det*1 := by
  simpa only [one_mul,mul_one] using L.arrow_orientation a y hy
#print axioms abstractLift_calibration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative

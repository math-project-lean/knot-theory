import P037PairedNativeAtlas
import P037OriginalNativeHodgeFrame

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
/-- This elementary rewrite is proved for an abstract native atlas, so no
large same-witness geometric construction is unfolded during rewriting. -/
theorem abstractLift_metric {X : Type uX} [TopologicalSpace X] (A : NativeAtlasData X)
    (M : NativeMetricData A) (i j : A.Chart) (a : A.Arrow)
    (y z : NativeE A.dimension) (hy : y∈A.arrowDomain a)
    (hs : A.sourceChart a=i) (ht : A.targetChart a=j) (hp : A.arrow a y=z)
    (v t : NativeE A.dimension) :
    M.tensor j z (A.derivative a y v) (A.derivative a y t)=M.tensor i y v t := by
  have H:=M.arrow_covariant a y hy v t
  simpa only [hs,ht,hp] using H
#print axioms abstractLift_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative

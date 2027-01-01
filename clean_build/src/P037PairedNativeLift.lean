import P037NativeLiftMetric
import P037PairedNativeMetricView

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
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapMetricPieces001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open P037BandFields P037Hodge P037Matching
variable (j : Normalized809Index x d n S) (i : w.Q.D7.native.Chart)
  (y z : E4)
  (hy : y ∈ (atlas x d n S hn anchor w j).native.domain (0 : Fin (w.Q.D7.charts.finite.size+1)))
  (hz : z ∈ w.Q.D7.native.domain i)
  (hp : (atlas x d n S hn anchor w j).native.projection (0 : Fin (w.Q.D7.charts.finite.size+1)) y =
    w.Q.D7.native.projection i z)

def actualPointLift :=
  ((atlas x d n S hn anchor w j).laws.lift_complete (0 : Fin (w.Q.D7.charts.finite.size+1)) i.succ y z hy hz hp).choose

theorem actualPointLift_spec :
    (atlas x d n S hn anchor w j).native.sourceChart
      (actualPointLift x d n S hn anchor w j i y z hy hz hp) =
        (0 : Fin (w.Q.D7.charts.finite.size+1)) ∧
    (atlas x d n S hn anchor w j).native.targetChart
      (actualPointLift x d n S hn anchor w j i y z hy hz hp) = i.succ ∧
    y ∈ (atlas x d n S hn anchor w j).native.arrowDomain
      (actualPointLift x d n S hn anchor w j i y z hy hz hp) ∧
    (atlas x d n S hn anchor w j).native.arrow
      (actualPointLift x d n S hn anchor w j i y z hy hz hp) y = z :=
  ((atlas x d n S hn anchor w j).laws.lift_complete
    (0 : Fin (w.Q.D7.charts.finite.size+1)) i.succ y z hy hz hp).choose_spec

#print axioms actualPointLift
#print axioms actualPointLift_spec

/-- Actual old selected tensor and actual added-cap tensor compare in both
slots of the genuine native lift, at axis points as well as regular points. -/
def actualPointLift_metric (v t : E4) :=
  (originalTensorView_read x d n S hn anchor w hS j i z
    ((atlas x d n S hn anchor w j).native.derivative
      (actualPointLift x d n S hn anchor w j i y z hy hz hp) y v)
    ((atlas x d n S hn anchor w j).native.derivative
      (actualPointLift x d n S hn anchor w j i y z hy hz hp) y t)).symm.trans
    (abstractLift_metric (atlas x d n S hn anchor w j).native
      (nativeMetricView x d n S hn anchor w hS j)
      (0 : Fin (w.Q.D7.charts.finite.size+1)) i.succ
      (actualPointLift x d n S hn anchor w j i y z hy hz hp) y z
      (actualPointLift_spec x d n S hn anchor w j i y z hy hz hp).2.2.1
      (actualPointLift_spec x d n S hn anchor w j i y z hy hz hp).1
      (actualPointLift_spec x d n S hn anchor w j i y z hy hz hp).2.1
      (actualPointLift_spec x d n S hn anchor w j i y z hy hz hp).2.2.2 v t)

#print axioms actualPointLift_metric

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative

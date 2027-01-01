import MP05982CurrentCoreReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceCapAngularNormalBox SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapRadialFilledExtension
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (L : C(Circle,CapInteriorCore x d)) (n : ℕ) (hn : 0<n)
def radialAxisLoop : C(Circle,CapFilledCarrier x d n) :=
  (DG08.forgetActualInterior x d n hn).comp
    (DG08.currentInteriorEquator x d n hn (currentCoreLoop x d L))

def currentFullRadialPath (e : CapSlitCoverFiber x d n) :
    Path (ContinuousMap.const Circle (capCoverInclusion x d n e.val)) (radialAxisLoop x d L n hn) where
  toFun := (DG08.currentRadialCircleMap x d n hn e (currentCoreLoop x d L)).curry
  continuous_toFun := (DG08.currentRadialCircleMap x d n hn e (currentCoreLoop x d L)).curry.continuous
  source' := by
    apply ContinuousMap.ext
    intro z
    exact DG08.currentRadialFilled_zero x d n e (L z).val
  target' := by
    apply ContinuousMap.ext
    intro z
    exact DG08.currentRadialFilled_axis x d n e (L z).val
variable (e f : CapSlitCoverFiber x d n)
def pausedRadialPath :=
  (currentFullRadialPath x d L n hn e).trans
    ((Path.refl (radialAxisLoop x d L n hn)).trans (currentFullRadialPath x d L n hn f).symm)
def directRadialPath :=
  (currentFullRadialPath x d L n hn e).trans (currentFullRadialPath x d L n hn f).symm
def removeActualPause :
    (pausedRadialPath x d L n hn e f).Homotopy (directRadialPath x d L n hn e f) :=
  (Path.Homotopy.refl (currentFullRadialPath x d L n hn e)).hcomp
    (Path.Homotopy.reflTrans (currentFullRadialPath x d L n hn f).symm)
#print axioms removeActualPause
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982

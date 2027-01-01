import KnotHolonomy.ContractRevision20261109.SourceCapTubeProjectionOrientation
import KnotHolonomy.ContractRevision20261109.SourceCapAngularBodyShrink
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceActualCurtainRibbonInjectivity SourceCapAngularMembrane SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapCyclicCover
open SourceCapAngularBodyShrink SourceCapRadialFilledExtension SourceCapTubeProjectionOrientation
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d) (hb0 : b≠0)
variable (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
def actualAngularBodySheet : C(CapSurface x × unitInterval,CapFilledCarrier x d n) :=
  (⟨capCoverInclusion x d n,capCoverInclusion_continuous x d n⟩ :
    C(CapCyclicComplementCover x d n,CapFilledCarrier x d n)).comp
    ((capSlitSheet x d n e).comp (angularBody x d b hb hb0))
def actualBodyHomotopy : (capRadialFilledMap x d n hn e).Homotopy
    (actualAngularBodySheet x d b hb hb0 n e) where
  toFun := capAngularBodyShrink x d b hb n e
  continuous_toFun := capAngularBodyShrink_continuous x d b hb n e hn
  map_zero_left := fun q => capAngularBodyShrink_original x d b hb n e q.1 q.2
  map_one_left := fun q => capAngularBodyShrink_full x d b hb n e hb0 q.1 q.2

theorem actualBodyHomotopy_fixed_origin (s : unitInterval) (p : CapSurface x) :
    actualBodyHomotopy x d b hb hb0 n hn e (s,(p,0)) = capCoverInclusion x d n e.val :=
  capAngularBodyShrink_origin x d b hb n e s p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970

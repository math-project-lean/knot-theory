import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22Data
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LoopPhase
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Compatibility
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG16 Geometry.GG17 Geometry.GG22 Geometry.GG21LocalRootMonodromy
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d.disk)
  (z : Model 4) (hz : z∈actualStrictTail S p) (haxis : normalProjection z=0)

theorem actualCoverLoopRootPhase_one (D22 : GG22Data x d)
    (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    actualCoverLoopRootPhase x d S hS hAb p z hz haxis a gamma=1 :=
  actualCoverLoopRootPhase_one_fromLoops x d S hS hAb p z hz haxis D22.loops a gamma

theorem actualCoverLoopRootPhase_ofOriginal
    (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    actualCoverLoopRootPhase x d S hS hAb p z hz haxis a gamma=1 :=
  actualCoverLoopRootPhase_one x d S hS hAb p z hz haxis (GG22Data.ofOriginal x d) a gamma

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Compatibility
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Compatibility.actualCoverLoopRootPhase_one
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Compatibility.actualCoverLoopRootPhase_ofOriginal

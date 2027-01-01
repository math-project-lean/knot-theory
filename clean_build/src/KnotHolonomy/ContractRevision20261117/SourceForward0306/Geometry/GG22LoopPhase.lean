import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LoopData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConsumerGG21Order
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

/-- The scalar compatibility term for later global holonomy descent.
This uses the actual physical positive return, not an assumed flat-frame
holonomy. Identifying arbitrary loop transport with this term is GG21. -/
def actualCoverLoopRootPhase (a : ActualBoundaryCover x d n) (gamma : Path a a) : ℂ :=
  (actualLocalRootMonodromy S hS hAb p z hz haxis 1)^
    (projectedBoundaryLinking x d n a gamma)

theorem actualCoverLoopRootPhase_one_fromLoops (D22 : GG22LoopData x d)
    (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    actualCoverLoopRootPhase x d S hS hAb p z hz haxis a gamma=1 := by
  obtain ⟨k,hk⟩ := D22.verified_projectedBoundaryLinking_multiple n a gamma
  unfold actualCoverLoopRootPhase
  rw [hk,zpow_mul,zpow_natCast,
    actualPositiveMeridianMonodromy_full_cover_order S hS hAb p z hz haxis,one_zpow]

theorem actualCoverLoopRootPhase_originalLoops
    (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    actualCoverLoopRootPhase x d S hS hAb p z hz haxis a gamma=1 :=
  actualCoverLoopRootPhase_one_fromLoops x d S hS hAb p z hz haxis (GG22LoopData.ofOriginal x d) a gamma

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Compatibility
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Compatibility.actualCoverLoopRootPhase_one_fromLoops
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Compatibility.actualCoverLoopRootPhase_originalLoops

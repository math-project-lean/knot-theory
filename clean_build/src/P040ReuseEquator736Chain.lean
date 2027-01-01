import P040ReuseEquator736Actual
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Equator736
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ContractRevision20261109
open SourceSphereMembraneCycle001 SourceFreeLoopMembrane SourceFreeLoopMembraneMap
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open Rotation734
/-- The pushforward of the literal historical rational 2-cycle is the actual
north-minus-south rotated membrane with ORIGINAL manuscript poles. -/
theorem rotated_historical_chain :
    sphereMembraneCycle ≫ (chainComplexQ TauCeti.Sphere2).iCycles 2 ≫
      (chainMap cyclicSphere).f 2 =
    freeLoopMembrane (cyclicSphere.comp sphereNorthSquare) standardNorthPoleZ -
      freeLoopMembrane (cyclicSphere.comp sphereSouthSquare) (-standardNorthPoleZ) := by
  rw [←Category.assoc,sphereMembraneCycle_iCycles,Preadditive.sub_comp,
    freeLoopMembrane_map,freeLoopMembrane_map,cyclicSphere_north,cyclicSphere_south]

/-- In particular this concrete rotated difference is an actual singular cycle,
not merely a formal proposed relative fundamental class. -/
theorem rotated_historical_chain_boundary :
    (freeLoopMembrane (cyclicSphere.comp sphereNorthSquare) standardNorthPoleZ -
      freeLoopMembrane (cyclicSphere.comp sphereSouthSquare) (-standardNorthPoleZ)) ≫
        (chainComplexQ TauCeti.Sphere2).d 2 1 = 0 := by
  rw [←rotated_historical_chain]
  rw [Category.assoc,Category.assoc,(chainMap cyclicSphere).comm 2 1,
    ←Category.assoc ((chainComplexQ TauCeti.Sphere2).iCycles 2),
    HomologicalComplex.iCycles_d,Limits.zero_comp,Limits.comp_zero]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Equator736

import P040ReuseEquator736Chain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Equator736
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ContractRevision20261109
open SourceSphereMembraneCycle001 SourceFreeLoopMembrane
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open Rotation734
/-- Actual rational boundary of the rotated north membrane is the positively
parametrized original equator loop (coordinate equality is rotated_membrane_equator). -/
theorem rotated_north_chain_boundary :
    freeLoopMembrane (cyclicSphere.comp sphereNorthSquare) standardNorthPoleZ ≫
      (chainComplexQ TauCeti.Sphere2).d 2 1 =
      pathChain (sphereEquatorLoop.map cyclicSphere.continuous) := by
  apply freeLoopMembrane_boundary
  · intro t
    change cyclicSphere (sphereNorthSquare (0,t)) = _
    rw [sphereNorthSquare_zero,cyclicSphere_north]
  · intro t
    exact congrArg cyclicSphere (sphereNorthSquare_one t)
  · intro t
    exact congrArg cyclicSphere (sphereNorthSquare_side t)

theorem rotated_south_chain_boundary :
    freeLoopMembrane (cyclicSphere.comp sphereSouthSquare) (-standardNorthPoleZ) ≫
      (chainComplexQ TauCeti.Sphere2).d 2 1 =
      pathChain (sphereEquatorLoop.map cyclicSphere.continuous) := by
  apply freeLoopMembrane_boundary
  · intro t
    change cyclicSphere (sphereSouthSquare (0,t)) = _
    rw [sphereSouthSquare_zero,cyclicSphere_south]
  · intro t
    exact congrArg cyclicSphere (sphereSouthSquare_one t)
  · intro t
    exact congrArg cyclicSphere (sphereSouthSquare_side t)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Equator736

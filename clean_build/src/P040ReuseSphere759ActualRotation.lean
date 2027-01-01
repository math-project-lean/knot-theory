import P040ReuseSphere759CubicScalar
import P040ReuseRotation734Homology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open Rotation734

theorem actualRotation_cube :
    (TopCat.ofHom cyclicSphere ≫ TopCat.ofHom cyclicSphere) ≫ TopCat.ofHom cyclicSphere =
      𝟙 (TopCat.of TauCeti.Sphere2) := by
  ext x i
  exact congrArg (fun y : E => y i) (cyclicLinear_three x.val)

def rotationQ : (chainComplexQ TauCeti.Sphere2).homology 2 →ₗ[ℚ]
    (chainComplexQ TauCeti.Sphere2).homology 2 :=
  (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom cyclicSphere)) rationalCoefficient 2).hom

theorem rotationQ_cube (x : (chainComplexQ TauCeti.Sphere2).homology 2) :
    rotationQ (rotationQ (rotationQ x)) = x := by
  have h := congrArg (fun f => SSet.homologyMap (TopCat.toSSet.map f) rationalCoefficient 2) actualRotation_cube
  simp only [Functor.map_comp,SSet.homologyMap_comp] at h
  have hi := congrArg (fun f => SSet.homologyMap f rationalCoefficient 2)
    (TopCat.toSSet.map_id (TopCat.of TauCeti.Sphere2))
  have hh := h.trans (hi.trans (SSet.homologyMap_id _ rationalCoefficient 2))
  exact congrArg (fun f => f x) hh

/-- The actual cyclic sphere rotation acts trivially on ALL original rational
H2, using the genuine original rational sphere generator isomorphism and the
actual order-three map, not a silently assumed rational orientation theorem. -/
theorem rotationQ_identity (x : (chainComplexQ TauCeti.Sphere2).homology 2) : rotationQ x = x :=
  rational_rank_one_cube_identity DG08.currentSpherePositiveRationalIso.toLinearEquiv rotationQ rotationQ_cube x

theorem historical_unit_rotation_fixed :
    rotationQ (KnotHolonomy.ContractRevision20261109.SourceSphereMembraneCycle001.sphereMembraneClass
      (ULift.up (1:ℚ))) =
    KnotHolonomy.ContractRevision20261109.SourceSphereMembraneCycle001.sphereMembraneClass (ULift.up (1:ℚ)) :=
  rotationQ_identity _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759

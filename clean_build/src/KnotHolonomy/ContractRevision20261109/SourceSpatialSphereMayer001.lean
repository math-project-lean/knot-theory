import KnotHolonomy.ContractRevision20261109.SourceOriginalSpatialSphereChains001
import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRayEvaluation001

/-! The second actual Mayer boundary of the same original cube is its
literal last square on the ORIGINAL sphere equator. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceSpatialSphereMayer001
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceIntegralChainQInterface001 SourceOriginalSpatialSphereChains001
open SourceOriginalCubeRayChains001 SourceOriginalCubeRayEvaluation001 SourceAmbientFourCover001
open SourceSphereHemisphereCover001 SourceSphereMembraneCycle001 SourceSphereMembraneBoundary001
open SourceSphereEquatorGeometry001 SourceSphereMembraneGenerator001
open SourceRationalMayerVietoris SourceRationalMayerVietorisCycle
open SourceRationalMayerVietorisSplit SourceRationalMayerVietorisAmbient

def sphereCubeNorthChainQ : rationalCoefficient ⟶ (chainComplexQ sphereNorthOpen).X 2 :=
  integralElementQ 2 sphereCubeNorthChainI
def sphereCubeSouthChainQ : rationalCoefficient ⟶ (chainComplexQ sphereSouthOpen).X 2 :=
  integralElementQ 2 sphereCubeSouthChainI
def sphereCubeEquatorChainQ : rationalCoefficient ⟶ (chainComplexQ sphereEquatorOpen).X 1 :=
  integralElementQ 1 sphereCubeEquatorChainI

theorem sphereCubeEquatorChainQ_closed :
    sphereCubeEquatorChainQ ≫ (chainComplexQ sphereEquatorOpen).d 1 0=0 := by
  rw [sphereCubeEquatorChainQ,integralElementQ_boundary,sphereCubeEquatorChainI_cycle,
    integralElementQ_zero]

def sphereCubeEquatorCycleQ : rationalCoefficient ⟶ (chainComplexQ sphereEquatorOpen).cycles 1 :=
  (chainComplexQ sphereEquatorOpen).liftCycles sphereCubeEquatorChainQ 0 (by simp)
    sphereCubeEquatorChainQ_closed
theorem sphereCubeEquatorCycleQ_i :
    sphereCubeEquatorCycleQ ≫ (chainComplexQ sphereEquatorOpen).iCycles 1=sphereCubeEquatorChainQ :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

theorem sphereCubeNorthChainQ_boundary :
    sphereCubeNorthChainQ ≫ (chainComplexQ sphereNorthOpen).d 2 1=
      sphereCubeEquatorCycleQ ≫ (chainComplexQ sphereEquatorOpen).iCycles 1 ≫
        (intersectionLeft (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen).f 1 := by
  rw [sphereCubeNorthChainQ,integralElementQ_boundary,sphereCubeNorthChainI_boundary,
    ←Category.assoc,sphereCubeEquatorCycleQ_i]
  exact (integralElementQ_naturality sphereEquatorNorthInclusion 1 sphereCubeEquatorChainI).symm

theorem sphereCubeSouthChainQ_boundary :
    sphereCubeSouthChainQ ≫ (chainComplexQ sphereSouthOpen).d 2 1=
      -(sphereCubeEquatorCycleQ ≫ (chainComplexQ sphereEquatorOpen).iCycles 1 ≫
        (intersectionRight (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen).f 1) := by
  rw [sphereCubeSouthChainQ,integralElementQ_boundary,sphereCubeSouthChainI_boundary,
    ←Category.assoc,sphereCubeEquatorCycleQ_i,integralElementQ_neg,
    ←integralElementQ_naturality]
  rfl

def sphereCubeSmallCycleQ : rationalCoefficient ⟶
    (actualSmallComplex (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen).cycles 2 :=
  actualMVSmallCycle (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen
    sphereCubeNorthChainQ sphereCubeSouthChainQ sphereCubeEquatorCycleQ
      sphereCubeNorthChainQ_boundary sphereCubeSouthChainQ_boundary

def sphereCubeRadialCycleQ : rationalCoefficient ⟶ (chainComplexQ TauCeti.Sphere2).cycles 2 :=
  originalRaySpatialCycleQ ≫ HomologicalComplex.cyclesMap (chainMap ambientEquatorProjection) 2

theorem sphereCubeRadialCycleQ_i :
    sphereCubeRadialCycleQ ≫ (chainComplexQ TauCeti.Sphere2).iCycles 2=
      integralElementQ 2 ((integralSingularChainMap ambientEquatorProjection).f 2 originalRayUVChain) := by
  rw [sphereCubeRadialCycleQ,Category.assoc,HomologicalComplex.cyclesMap_i,
    ←Category.assoc,originalRaySpatialCycleQ_i,originalRayUVChainQ,integralElementQ_naturality]

theorem sphereCubeSmallCycleQ_actual :
    sphereCubeSmallCycleQ ≫ HomologicalComplex.cyclesMap
      (actualSmallInclusionChain (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen) 2=
        sphereCubeRadialCycleQ := by
  apply (cancel_mono ((chainComplexQ TauCeti.Sphere2).iCycles 2)).1
  rw [Category.assoc,sphereCubeSmallCycleQ,actualMVSmallCycle_ambient,sphereCubeRadialCycleQ_i]
  change integralElementQ 2 sphereCubeNorthChainI ≫
      (chainMap (singularSubspaceInclusion sphereNorthOpen)).f 2+
    integralElementQ 2 sphereCubeSouthChainI ≫
      (chainMap (singularSubspaceInclusion sphereSouthOpen)).f 2=_
  rw [integralElementQ_naturality,integralElementQ_naturality,←integralElementQ_add,
    sphereCube_actual_chain]

theorem sphereCubeRadialCycleQ_Mayer :
    sphereCubeRadialCycleQ ≫ (chainComplexQ TauCeti.Sphere2).homologyπ 2 ≫ sphereMVBoundary=
      sphereCubeEquatorCycleQ ≫ (chainComplexQ sphereEquatorOpen).homologyπ 1 := by
  rw [←sphereCubeSmallCycleQ_actual,Category.assoc,←HomologicalComplex.homologyπ_naturality_assoc]
  change sphereCubeSmallCycleQ ≫ _ ≫
    SSet.homologyMap (actualSmallSet (X:=TopCat.of TauCeti.Sphere2)
      sphereNorthOpen sphereSouthOpen).ι rationalCoefficient 2 ≫
    rationalBoundary (X:=TopCat.of TauCeti.Sphere2)
      sphereNorthOpen_isOpen sphereSouthOpen_isOpen sphereHemisphere_cover=_
  exact actualMVSmallCycle_boundary (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen
    sphereNorthOpen_isOpen sphereSouthOpen_isOpen sphereHemisphere_cover
    sphereCubeNorthChainQ sphereCubeSouthChainQ sphereCubeEquatorCycleQ
      sphereCubeNorthChainQ_boundary sphereCubeSouthChainQ_boundary

#print axioms sphereCubeRadialCycleQ_Mayer
end KnotHolonomy.ContractRevision20261109.SourceSpatialSphereMayer001

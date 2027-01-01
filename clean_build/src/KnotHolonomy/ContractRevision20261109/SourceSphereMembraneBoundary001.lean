import KnotHolonomy.ContractRevision20261109.SourceSphereHemisphereCover001
import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisAmbient

/-! The actual connecting morphism of the actual two-puncture sphere
cover takes the EXISTING north-minus-south class to its literal positive
equatorial loop. The equality is computed from the actual small singular
cycle and the (+i_N,-i_S) short-complex convention. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits AlgebraicTopology Topology
namespace KnotHolonomy.ContractRevision20261109.SourceSphereMembraneBoundary001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceFreeLoopMembrane SourceFreeLoopMembraneMap SourceSphereMembraneCycle001
open SourceSphereHemisphereCover001 SourceRationalMayerVietoris SourceRationalMayerVietorisCycle
open SourceRationalMayerVietorisSplit SourceRationalMayerVietorisAmbient

def northOpenMembrane : rationalCoefficient ⟶ (chainComplexQ sphereNorthOpen).X 2 :=
  freeLoopMembrane sphereNorthOpenSquare sphereNorthOpenPole
def negativeSouthOpenMembrane : rationalCoefficient ⟶ (chainComplexQ sphereSouthOpen).X 2 :=
  -freeLoopMembrane sphereSouthOpenSquare sphereSouthOpenPole

theorem northOpenMembrane_boundary :
    northOpenMembrane ≫ (chainComplexQ sphereNorthOpen).d 2 1=
      loopCycle sphereEquatorOpenLoop ≫ (chainComplexQ sphereEquatorOpen).iCycles 1 ≫
        (intersectionLeft (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen).f 1 := by
  rw [northOpenMembrane,freeLoopMembrane_boundary sphereNorthOpenSquare sphereNorthOpenPole
    (sphereEquatorOpenLoop.map sphereEquatorNorthInclusion.continuous)
    sphereNorthOpenSquare_zero sphereNorthOpenSquare_one sphereNorthOpenSquare_side,
    ←pathChain_map,←Category.assoc,loopCycle_iCycles]
  rfl

theorem negativeSouthOpenMembrane_boundary :
    negativeSouthOpenMembrane ≫ (chainComplexQ sphereSouthOpen).d 2 1=
      -(loopCycle sphereEquatorOpenLoop ≫ (chainComplexQ sphereEquatorOpen).iCycles 1 ≫
        (intersectionRight (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen).f 1) := by
  rw [negativeSouthOpenMembrane,Preadditive.neg_comp,
    freeLoopMembrane_boundary sphereSouthOpenSquare sphereSouthOpenPole
      (sphereEquatorOpenLoop.map sphereEquatorSouthInclusion.continuous)
      sphereSouthOpenSquare_zero sphereSouthOpenSquare_one sphereSouthOpenSquare_side,
    ←pathChain_map,←Category.assoc,loopCycle_iCycles]
  rfl

def sphereSmallMembraneCycle : rationalCoefficient ⟶
    (actualSmallComplex (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen).cycles 2 :=
  actualMVSmallCycle (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen northOpenMembrane
    negativeSouthOpenMembrane (loopCycle sphereEquatorOpenLoop)
    northOpenMembrane_boundary negativeSouthOpenMembrane_boundary

theorem northOpenMembrane_to_ambient :
    northOpenMembrane ≫ (chainMap (ContinuousMap.subtypeVal sphereNorthOpen)).f 2=
      freeLoopMembrane sphereNorthSquare TauCeti.Sphere2.north := by
  rw [northOpenMembrane,freeLoopMembrane_map]
  rfl
theorem negativeSouthOpenMembrane_to_ambient :
    negativeSouthOpenMembrane ≫ (chainMap (ContinuousMap.subtypeVal sphereSouthOpen)).f 2=
      -freeLoopMembrane sphereSouthSquare TauCeti.Sphere2.south := by
  rw [negativeSouthOpenMembrane,Preadditive.neg_comp,freeLoopMembrane_map]
  rfl

theorem sphereSmallMembraneCycle_actual_cycle :
    sphereSmallMembraneCycle ≫ HomologicalComplex.cyclesMap
      (actualSmallInclusionChain (X:=TopCat.of TauCeti.Sphere2)
        sphereNorthOpen sphereSouthOpen) 2=sphereMembraneCycle := by
  apply (cancel_mono ((chainComplexQ TauCeti.Sphere2).iCycles 2)).mp
  rw [Category.assoc,sphereSmallMembraneCycle,actualMVSmallCycle_ambient,
    northOpenMembrane_to_ambient,negativeSouthOpenMembrane_to_ambient,
    sphereMembraneCycle_iCycles]
  exact (sub_eq_add_neg _ _).symm

theorem sphereSmallMembraneCycle_actual_class :
    sphereSmallMembraneCycle ≫
      (actualSmallComplex (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen).homologyπ 2 ≫
      SSet.homologyMap (actualSmallSet (X:=TopCat.of TauCeti.Sphere2)
        sphereNorthOpen sphereSouthOpen).ι rationalCoefficient 2=sphereMembraneClass := by
  change sphereSmallMembraneCycle ≫ _ ≫ HomologicalComplex.homologyMap
    (actualSmallInclusionChain (X:=TopCat.of TauCeti.Sphere2)
      sphereNorthOpen sphereSouthOpen) 2=_
  rw [HomologicalComplex.homologyπ_naturality,←Category.assoc,
    sphereSmallMembraneCycle_actual_cycle]
  rfl

theorem sphereMembraneClass_actual_MV_boundary :
    sphereMembraneClass ≫ sphereMVBoundary=loopClassMap sphereEquatorOpenLoop := by
  rw [←sphereSmallMembraneCycle_actual_class]
  change (sphereSmallMembraneCycle ≫ _ ≫ _ ) ≫
    rationalBoundary (X:=TopCat.of TauCeti.Sphere2)
      sphereNorthOpen_isOpen sphereSouthOpen_isOpen sphereHemisphere_cover=_
  rw [Category.assoc,Category.assoc]
  exact actualMVSmallCycle_boundary (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen
    sphereNorthOpen_isOpen sphereSouthOpen_isOpen sphereHemisphere_cover
    northOpenMembrane negativeSouthOpenMembrane (loopCycle sphereEquatorOpenLoop)
    northOpenMembrane_boundary negativeSouthOpenMembrane_boundary

theorem sphereMembraneClass_from_actual_equator :
    sphereMembraneClass=loopClassMap sphereEquatorOpenLoop ≫ sphereMVBoundaryIso.inv := by
  calc
    _ = sphereMembraneClass ≫ sphereMVBoundaryIso.hom ≫ sphereMVBoundaryIso.inv := by simp
    _ = _ := by rw [←Category.assoc];congr 1;exact sphereMembraneClass_actual_MV_boundary

#print axioms sphereMembraneClass_actual_MV_boundary
#print axioms sphereMembraneClass_from_actual_equator
end KnotHolonomy.ContractRevision20261109.SourceSphereMembraneBoundary001

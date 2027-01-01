import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereCoverChains
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereSmallCycle
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open CurrentSphereGeometry CurrentSphereCoverChains CurrentSphereCycle

abbrev currentSphereSmallSet := (TopCat.of Sphere2).smallSingularSubcomplex ![sphereNorthOpen,sphereSouthOpen]
abbrev currentSphereSmallComplex := SSet.chainComplex currentSphereSmallSet rationalCoefficient
abbrev currentSphereSmallInclusion := SSet.chainComplexMap currentSphereSmallSet.ι rationalCoefficient

private abbrev northSmallSSet : TopCat.toSSet.obj (TopCat.of sphereNorthOpen) ⟶ currentSphereSmallSet.toSSet :=
  TopCat.toSmallSingularSubcomplex (X:=TopCat.of Sphere2) ![sphereNorthOpen,sphereSouthOpen]
    (Matrix.cons_val_zero sphereNorthOpen ![sphereSouthOpen]).superset
private abbrev southSmallSSet : TopCat.toSSet.obj (TopCat.of sphereSouthOpen) ⟶ currentSphereSmallSet.toSSet :=
  TopCat.toSmallSingularSubcomplex (X:=TopCat.of Sphere2) ![sphereNorthOpen,sphereSouthOpen]
    ((Matrix.cons_val_one sphereNorthOpen ![sphereSouthOpen]).trans
      (Matrix.cons_val_zero sphereSouthOpen ![])).superset

abbrev northSmallChain := SSet.chainComplexMap northSmallSSet rationalCoefficient
abbrev southSmallChain := SSet.chainComplexMap southSmallSSet rationalCoefficient

theorem currentEquator_into_small :
    chainMap sphereEquatorNorthInclusion ≫ northSmallChain =
      chainMap sphereEquatorSouthInclusion ≫ southSmallChain := by
  let Q := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient
  change Q.map (TopCat.toSSet.map (TopCat.ofHom sphereEquatorNorthInclusion)) ≫ Q.map northSmallSSet =
    Q.map (TopCat.toSSet.map (TopCat.ofHom sphereEquatorSouthInclusion)) ≫ Q.map southSmallSSet
  rw [←Functor.map_comp,←Functor.map_comp]
  congr 1

def sphereSmallSignedChain : rationalCoefficient ⟶ currentSphereSmallComplex.X 2 :=
  northOpenMembrane ≫ northSmallChain.f 2 +
    negativeSouthOpenMembrane ≫ southSmallChain.f 2

theorem sphereSmallSignedChain_closed :
    sphereSmallSignedChain ≫ currentSphereSmallComplex.d 2 1 = 0 := by
  unfold sphereSmallSignedChain
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,
    northSmallChain.comm 2 1,southSmallChain.comm 2 1,←Category.assoc,←Category.assoc,
    northOpenMembrane_boundary,negativeSouthOpenMembrane_boundary,Preadditive.neg_comp,
    Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    ←HomologicalComplex.comp_f,←HomologicalComplex.comp_f,currentEquator_into_small]
  exact add_neg_cancel _

def currentSmallSphereCycle : rationalCoefficient ⟶ currentSphereSmallComplex.cycles 2 :=
  currentSphereSmallComplex.liftCycles sphereSmallSignedChain 1 (by simp) sphereSmallSignedChain_closed

theorem currentSmallSphereCycle_i :
    currentSmallSphereCycle ≫ currentSphereSmallComplex.iCycles 2 = sphereSmallSignedChain := by
  simp [currentSmallSphereCycle]

theorem northSmallChain_ambient :
    northSmallChain ≫ currentSphereSmallInclusion = chainMap (ContinuousMap.subtypeVal sphereNorthOpen) := by
  change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient).map _ = _
  rw [←Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]
  rfl

theorem southSmallChain_ambient :
    southSmallChain ≫ currentSphereSmallInclusion = chainMap (ContinuousMap.subtypeVal sphereSouthOpen) := by
  change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient).map _ = _
  rw [←Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]
  rfl

theorem currentSmallSphereCycle_ambient :
    currentSmallSphereCycle ≫ HomologicalComplex.cyclesMap currentSphereSmallInclusion 2 =
      sphereMembraneCycle := by
  apply (cancel_mono ((chainComplexQ Sphere2).iCycles 2)).mp
  rw [Category.assoc,HomologicalComplex.cyclesMap_i,←Category.assoc,currentSmallSphereCycle_i,
    sphereMembraneCycle_iCycles]
  unfold sphereSmallSignedChain
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,←HomologicalComplex.comp_f,
    ←HomologicalComplex.comp_f,northSmallChain_ambient,southSmallChain_ambient,
    northOpenMembrane_to_ambient,negativeSouthOpenMembrane_to_ambient,sub_eq_add_neg]

theorem currentSmallSphereClass_ambient :
    currentSmallSphereCycle ≫ currentSphereSmallComplex.homologyπ 2 ≫
      HomologicalComplex.homologyMap currentSphereSmallInclusion 2 = sphereMembraneClass := by
  rw [HomologicalComplex.homologyπ_naturality,←Category.assoc,currentSmallSphereCycle_ambient]
  rfl

#print axioms currentEquator_into_small
#print axioms currentSmallSphereClass_ambient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereSmallCycle

import KnotHolonomy.ContractRevision20261109.SourceOriginalSphereCoefficient001

/-! The ORIGINAL integer Gauss coordinate is the scalar of the actual
rational pushforward of the SAME original ordered B-minus-A torus class.
This is generic in the actual continuous map, and adopts no mirrored
target map, no numerical value, and no additional geometric premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalGaussCoefficient001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap (Torus Sphere2)
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open SourceIntegerRationalHomology001 SourceSphereMembraneCycle001
open SourceOriginalSphereCoefficient001

theorem originalSphereClass_coefficient (h : HnZ 2 Sphere2) :
    integerRationalHomologyMap (singularSet Sphere2) 2 h=
      (sphere2EquatorCoordinatesZ h:ℚ) • sphereMembraneClass (ULift.up (1:ℚ)) := by
  calc
    _=integerRationalHomologyMap (singularSet Sphere2) 2
        (sphere2EquatorCoordinatesZ h • sphere2EquatorGeneratorZ):=
      congrArg (integerRationalHomologyMap (singularSet Sphere2) 2)
        (sphere2EquatorGeneratorZ_spans h).symm
    _=sphere2EquatorCoordinatesZ h •
        integerRationalHomologyMap (singularSet Sphere2) 2 sphere2EquatorGeneratorZ:=by
      exact map_zsmul _ _ _
    _=_:=by
      rw [originalGenerator_coefficient_sphereMembrane]
      exact (Int.cast_smul_eq_zsmul ℚ (sphere2EquatorCoordinatesZ h) _).symm

theorem originalGauss_coefficient_pushforward (G : C(Torus,Sphere2)) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom G)) rationalCoefficient 2
      (integerRationalHomologyMap (singularSet Torus) 2 torus2ClassZ)=
      (gaussCoordinate G:ℚ) • sphereMembraneClass (ULift.up (1:ℚ)) := by
  have h:=congrArg (fun f:HnObjectZ 2 Torus ⟶
      SourceIntegerRationalChain001.rationalRestriction.obj ((chainComplexQ Sphere2).homology 2)=>
        f torus2ClassZ)
    (integerRationalHomologyMap_naturality (TopCat.toSSet.map (TopCat.ofHom G)) 2)
  calc
    _=integerRationalHomologyMap (singularSet Sphere2) 2
        (((HnFunctorZ 2).map (TopCat.ofHom G)).hom torus2ClassZ):=h.symm
    _=_:=originalSphereClass_coefficient _

#print axioms originalGauss_coefficient_pushforward
end KnotHolonomy.ContractRevision20261109.SourceOriginalGaussCoefficient001

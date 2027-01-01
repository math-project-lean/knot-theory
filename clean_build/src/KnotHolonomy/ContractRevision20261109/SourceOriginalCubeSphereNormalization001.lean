import KnotHolonomy.ContractRevision20261109.SourceOriginalSphereClockBoundary001

/-! Normalization on the SAME original signed four-cube and SAME
original integral sphere generator after the actual coefficient map.
Both connecting maps, every carrier, and the reflected clock boundary
have been computed on literal chains. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubeSphereNormalization001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open SourceOriginalCubeFourClass001 SourceOriginalCubeRayEvaluation001 SourceOriginalSphereClockBoundary001
open SourceAmbientFourCover001 SourcePinchedMayerNaturality001 SourceSpatialSphereMayer001
open SourceSphereHemisphereCover001 SourceSphereMembraneCycle001 SourceSphereMembraneBoundary001
open SourceSphereEquatorGeometry001 SourceSphereMembraneGenerator001 SourceOriginalSphereCoefficient001
open SourceIntegerRationalHomology001
open SourceRationalMayerVietoris

def actualSphereCircleQIso : H2Object TauCeti.Sphere2 ≅ H1Object Circle :=
  sphereMVBoundaryIso ≪≫ homotopyEquivH1Iso actualEquatorCircleHomotopyEquiv

theorem actualSphereCircleQIso_hom :
    actualSphereCircleQIso.hom=sphereMVBoundary ≫ H1Functor.map (TopCat.ofHom equatorCircleRetraction) := rfl

theorem sphereMembraneClass_positive_clock :
    sphereMembraneClass ≫ actualSphereCircleQIso.hom=loopClassMap positiveLoop := by
  rw [actualSphereCircleQIso_hom,←Category.assoc,sphereMembraneClass_actual_MV_boundary,
    ←positiveCircle_equator_class,Category.assoc,←Functor.map_comp]
  have he:equatorCircleRetraction.comp equatorCircleInclusion=ContinuousMap.id Circle :=
    ContinuousMap.ext equatorCircleRetraction_inclusion
  have he':TopCat.ofHom equatorCircleInclusion ≫ TopCat.ofHom equatorCircleRetraction=
      𝟙 (TopCat.of Circle) := congrArg TopCat.ofHom he
  rw [he',CategoryTheory.Functor.map_id,Category.comp_id]

theorem sphereCubeRadialClass_negative_clock :
    sphereCubeRadialCycleQ ≫ (chainComplexQ TauCeti.Sphere2).homologyπ 2 ≫ actualSphereCircleQIso.hom=
      -loopClassMap positiveLoop := by
  calc
    _ = (sphereCubeRadialCycleQ ≫ (chainComplexQ TauCeti.Sphere2).homologyπ 2 ≫ sphereMVBoundary) ≫
        H1Functor.map (TopCat.ofHom equatorCircleRetraction) := by
      simp only [actualSphereCircleQIso_hom,Category.assoc]
    _ = _ := by
      rw [sphereCubeRadialCycleQ_Mayer]
      exact sphereCubeEquator_class_negative_clock

theorem sphereCubeRadialClass_negative_original_membrane :
    sphereCubeRadialCycleQ ≫ (chainComplexQ TauCeti.Sphere2).homologyπ 2= -sphereMembraneClass := by
  apply (cancel_mono actualSphereCircleQIso.hom).1
  rw [Category.assoc,sphereCubeRadialClass_negative_clock,Preadditive.neg_comp,
    sphereMembraneClass_positive_clock]

theorem originalAmbientCubeFourClassQ_original_sphere :
    ambientRelativeToSphere rationalCoefficient originalAmbientCubeFourClassQ=
      -(sphereMembraneClass (ULift.up (1:ℚ))) := by
  rw [originalAmbientCubeFourClassQ_ray_value]
  change (originalRaySpatialCycleQ ≫ (chainComplexQ ambientEquatorOpen).homologyπ 2 ≫
    HomologicalComplex.homologyMap (chainMap ambientEquatorProjection) 2) (ULift.up (1:ℚ))=_
  rw [HomologicalComplex.homologyπ_naturality,←Category.assoc]
  exact congrArg (fun f:rationalCoefficient ⟶ H2Object TauCeti.Sphere2=>f (ULift.up (1:ℚ)))
    sphereCubeRadialClass_negative_original_membrane

theorem originalAmbientCubeFourClassQ_original_integral_sphere :
    ambientRelativeToSphere rationalCoefficient originalAmbientCubeFourClassQ=
      -(integerRationalHomologyMap (singularSet TauCeti.Sphere2) 2
        sphere2EquatorGeneratorZ) := by
  rw [originalGenerator_coefficient_sphereMembrane]
  exact originalAmbientCubeFourClassQ_original_sphere

#print axioms originalAmbientCubeFourClassQ_original_sphere
#print axioms originalAmbientCubeFourClassQ_original_integral_sphere
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubeSphereNormalization001

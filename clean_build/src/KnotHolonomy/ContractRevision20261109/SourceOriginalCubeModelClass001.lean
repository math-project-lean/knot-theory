import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeSphereNormalization001
import KnotHolonomy.ContractRevision20261109.SourceAmbientLocalToSphereIso001
import KnotHolonomy.ContractRevision20261109.SourceRationalRelativeKronecker

/-! The actual rational model cohomology class is supplied and uniquely
normalized by evaluation 1 on the SAME ORIGINAL signed cube. The cube
was defined independently of all connecting maps; its explicit value
under their actual isomorphism has already been proved on literal chains. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubeModelClass001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open SourceCapSmallConePair SourceOriginalCubeFourClass001 SourceOriginalCubeSphereNormalization001
open SourcePinchedMayerNaturality001 SourceAmbientLocalToSphereIso001
open SourceSphereMembraneCycle001 SourceSphereMembraneGenerator001 SourceRationalMayerVietoris
open SourceRationalRelativeKronecker SourceRationalChainElement001 SourceOriginalClockProduct001

def originalCubeFourClassMapQ : rationalCoefficient ⟶
    ambientFourPuncturedPair.singularHomology rationalCoefficient 4 :=
  rationalElement originalAmbientCubeFourClassQ

theorem originalCubeFourClassMapQ_sphere :
    originalCubeFourClassMapQ ≫ ambientRelativeToSphere rationalCoefficient= -sphereMembraneClass := by
  rw [originalCubeFourClassMapQ,rationalElement_comp,originalAmbientCubeFourClassQ_original_sphere,
    rationalElement_neg,rationalElement_map_one]

def originalCubeCoordinateQ : ambientFourPuncturedPair.singularHomology rationalCoefficient 4 ⟶
    rationalCoefficient :=
  -(ambientRelativeToSphere rationalCoefficient ≫ literalSphereMembraneIso.inv)

theorem originalCube_class_coordinate_id :
    originalCubeFourClassMapQ ≫ originalCubeCoordinateQ=𝟙 rationalCoefficient := by
  rw [originalCubeCoordinateQ,Preadditive.comp_neg,←Category.assoc,
    originalCubeFourClassMapQ_sphere,Preadditive.neg_comp,neg_neg]
  exact literalSphereMembraneIso.hom_inv_id

theorem originalCube_coordinate_class_id :
    originalCubeCoordinateQ ≫ originalCubeFourClassMapQ=
      𝟙 (ambientFourPuncturedPair.singularHomology rationalCoefficient 4) := by
  apply (cancel_mono (ambientRelativeToSphereIso rationalCoefficient).hom).1
  change (originalCubeCoordinateQ ≫ originalCubeFourClassMapQ) ≫
    ambientRelativeToSphere rationalCoefficient=
    𝟙 (ambientFourPuncturedPair.singularHomology rationalCoefficient 4) ≫
      ambientRelativeToSphere rationalCoefficient
  rw [Category.assoc,originalCubeFourClassMapQ_sphere,originalCubeCoordinateQ,
    Preadditive.neg_comp,Preadditive.comp_neg,neg_neg,Category.id_comp,Category.assoc]
  change ambientRelativeToSphere rationalCoefficient ≫
    (literalSphereMembraneIso.inv ≫ literalSphereMembraneIso.hom)=_
  rw [Iso.inv_hom_id,Category.comp_id]

def originalCubeFourClassQIso : rationalCoefficient ≅
    ambientFourPuncturedPair.singularHomology rationalCoefficient 4 where
  hom:=originalCubeFourClassMapQ
  inv:=originalCubeCoordinateQ
  hom_inv_id:=originalCube_class_coordinate_id
  inv_hom_id:=originalCube_coordinate_class_id

theorem originalCubeCoordinateQ_cube : originalCubeCoordinateQ originalAmbientCubeFourClassQ=
    ULift.up (1:ℚ) := by
  have h:=congrArg (fun f:rationalCoefficient⟶rationalCoefficient=>f (ULift.up (1:ℚ)))
    originalCube_class_coordinate_id
  change originalCubeCoordinateQ (rationalElement originalAmbientCubeFourClassQ (ULift.up (1:ℚ)))=_ at h
  rwa [rationalElement_one] at h

theorem originalCubeFourClassQ_spans
    (a:ambientFourPuncturedPair.singularHomology (C:=ModuleCat ℚ) rationalCoefficient 4) :
    a=(originalCubeCoordinateQ a).down • originalAmbientCubeFourClassQ := by
  have h:=congrArg
    (fun f:ambientFourPuncturedPair.singularHomology rationalCoefficient 4 ⟶
      ambientFourPuncturedPair.singularHomology rationalCoefficient 4=>f a)
    originalCube_coordinate_class_id
  exact h.symm

def originalCubeModelClass :
    ambientFourPuncturedPair.singularCohomology rationalCoefficient ℚ rationalCoefficient 4 :=
  rationalRelativeClass ambientFourPuncturedPair rationalCoefficient rationalCoefficient 4
    originalCubeCoordinateQ

theorem originalCubeModelClass_evaluation :
    ambientFourPuncturedPair.singularKronecker (R:=rationalCoefficient)
      (M:=rationalCoefficient) ℚ 4 originalCubeModelClass=originalCubeCoordinateQ :=
  rationalRelativeClass_evaluation _ _ _ _ _

theorem originalCubeModelClass_normalized :
    (ambientFourPuncturedPair.singularKronecker (R:=rationalCoefficient)
      (M:=rationalCoefficient) ℚ 4 originalCubeModelClass) originalAmbientCubeFourClassQ=
        ULift.up (1:ℚ) := by
  rw [originalCubeModelClass_evaluation,originalCubeCoordinateQ_cube]

theorem originalCube_functional_ext
    (l₁ l₂:ambientFourPuncturedPair.singularHomology rationalCoefficient 4 ⟶ rationalCoefficient)
    (h:l₁ originalAmbientCubeFourClassQ=l₂ originalAmbientCubeFourClassQ) : l₁=l₂ := by
  apply (cancel_epi originalCubeFourClassQIso.hom).1
  change rationalElement originalAmbientCubeFourClassQ ≫ l₁=
    rationalElement originalAmbientCubeFourClassQ ≫ l₂
  rw [rationalElement_comp,rationalElement_comp,h]

theorem originalCubeModelClass_unique
    (g:ambientFourPuncturedPair.singularCohomology rationalCoefficient ℚ rationalCoefficient 4)
    (hg:(ambientFourPuncturedPair.singularKronecker (R:=rationalCoefficient)
      (M:=rationalCoefficient) ℚ 4 g) originalAmbientCubeFourClassQ=ULift.up (1:ℚ)) :
    g=originalCubeModelClass := by
  apply rationalRelativeClass_unique
  apply originalCube_functional_ext
  rw [hg,originalCubeCoordinateQ_cube]

#print axioms originalCubeFourClassQIso
#print axioms originalCubeModelClass_normalized
#print axioms originalCubeModelClass_unique
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubeModelClass001

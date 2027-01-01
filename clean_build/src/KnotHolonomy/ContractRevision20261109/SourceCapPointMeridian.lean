import KnotHolonomy.ContractRevision20261109.SourceCapHomologyRetraction

/-! Actual positive normal meridians at EVERY point of the same cap, at
the already supplied common positive radius. The same bounded filling
and same H1 retraction work without choosing any path in the cap. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapPointMeridian
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapUniformInjectivity SourceActualCapOpenNormalTube
open SourceActualCapNormalTubePair SourceActualCapPositiveMeridian
open SourceActualCapBoundedNormalFilling SourceActualCapExcision
open SourceContractiblePairBoundary SourceRelativeBoundaryNaturality SourcePuncturedComplexRadial
open SourceCapLinkingPairMaps SourceCapHomologyRetraction

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capPointFillingParameter (p : CapSurface x) : C(ℂ, capPositiveOpenNormalDomain x d) where
  toFun z := ⟨(p, capBoundedNormalCoordinates x d z),
    capPositiveTubeRadius_mem x d p _ (capBoundedNormalCoordinates_norm_lt x d z).le⟩
  continuous_toFun :=
    (continuous_const.prodMk (capBoundedNormalCoordinates_continuous x d)).subtype_mk _

def capPointFillingParameterPair (p : CapSurface x) :
    complexPuncturedPair ⟶ capPositiveTubePuncturedPair x d :=
  TopPair.ofSubsetMap (TopCat.ofHom (capPointFillingParameter x d p)) (by
    intro z hz
    change z ≠ 0 at hz
    change capBoundedNormalCoordinates x d z ≠ 0
    exact fun h => hz ((capBoundedNormalCoordinates_eq_zero_iff x d z).mp h))

def capPointFillingPair (p : CapSurface x) : complexPuncturedPair ⟶ capBallPuncturedPair x d :=
  capPointFillingParameterPair x d p ≫ (capPositiveTubePairIso x d).hom ≫ capBallExcisionPair x d

def capPointMeridian (p : CapSurface x) : C(Circle, SourceCapComplement x d) :=
  (TopPair.Hom.snd (capPointFillingPair x d p)).hom.comp unitCircleInclusion

theorem capPointMeridian_actual (p : CapSurface x) (c : Circle) :
    (capPointMeridian x d p c).val =
      capPositiveOpenNormalTube x d ⟨(p, capMeridianCoordinates x d c),
        capPositiveTubeRadius_mem x d p _
          ((capMeridianCoordinates_norm_le x d c).trans (capMeridianRadius_le x d))⟩ := by
  change capPositiveOpenNormalTube x d (capPointFillingParameter x d p (c : ℂ)) = _
  congr 1
  apply Subtype.ext
  exact Prod.ext rfl (capBoundedNormalCoordinates_unit x d c)

theorem capPoint_normal_projection (p : CapSurface x) :
    capPointFillingParameterPair x d p ≫ capProductExcisionPair x d ≫ capNormalProjectionPair x =
      capBoundedScalingPair x d 1 := by
  apply TopPair.hom_ext_of_fst
  apply ConcreteCategory.hom_ext
  intro z
  rfl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem capPointFillingPair_transfer (p : CapSurface x) :
    TopPair.singularHomologyMap (capPointFillingPair x d p) R 2 ≫
      capNormalRelativeTransfer x d R =
        TopPair.singularHomologyMap (capBoundedScalingPair x d 1) R 2 := by
  rw [← capPoint_normal_projection x d p]
  let eb := @asIso C _ _ _
    (TopPair.singularHomologyMap (capBallExcisionPair x d) R 2) (capBallExcision_isIso x d R 2)
  let en := @asIso C _ _ _
    (TopPair.singularHomologyMap (capProductExcisionPair x d) R 2) (capProductExcision_isIso x d R 2)
  let et := capPositiveTubeHomologyIso x d R 2
  simp only [capPointFillingPair, TopPair.singularHomologyMap_comp]
  change (TopPair.singularHomologyMap (capPointFillingParameterPair x d p) R 2 ≫
    et.hom ≫ eb.hom) ≫ ((eb.inv ≫ et.inv ≫ en.hom) ≫
      TopPair.singularHomologyMap (capNormalProjectionPair x) R 2) =
    TopPair.singularHomologyMap (capPointFillingParameterPair x d p) R 2 ≫
      en.hom ≫ TopPair.singularHomologyMap (capNormalProjectionPair x) R 2
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

local instance : ContractibleSpace (capBallPuncturedPair x d).fst := originalClosedBall4_contractible
local instance : ContractibleSpace complexPuncturedPair.fst := show ContractibleSpace ℂ from inferInstance

theorem capPointMeridianHomology_left_inverse (p : CapSurface x) :
    (homologyOneFunctor R).map (TopCat.ofHom (capPointMeridian x d p)) ≫
      capMeridianHomologyRetraction x d R = 𝟙 _ := by
  let H := homologyOneFunctor R
  let f := capPointFillingPair x d p
  let b := capBoundedScalingPair x d 1
  let j := TopCat.ofHom unitCircleInclusion
  let r := TopCat.ofHom puncturedRadial
  let bc := boundaryTwoIso complexPuncturedPair R
  let bb := boundaryTwoIso (capBallPuncturedPair x d) R
  have hμ : TopCat.ofHom (capPointMeridian x d p) = j ≫ TopPair.Hom.snd f := rfl
  have hf : bc.inv ≫ TopPair.singularHomologyMap f R 2 ≫ bb.hom =
      H.map (TopPair.Hom.snd f) := boundaryTwoIso_naturality f R
  have hb : bc.inv ≫ TopPair.singularHomologyMap b R 2 ≫ bc.hom =
      H.map (TopPair.Hom.snd b) := boundaryTwoIso_naturality b R
  have hcircle : (j ≫ TopPair.Hom.snd b) ≫ r = 𝟙 (TopCat.of Circle) :=
    congrArg TopCat.ofHom (capBoundedScalingPair_radial_boundary x d 1)
  change H.map (TopCat.ofHom (capPointMeridian x d p)) ≫
    (bb.inv ≫ capNormalRelativeTransfer x d R ≫ bc.hom ≫ H.map r) = 𝟙 _
  rw [hμ, Functor.map_comp, ← hf]
  calc
    _ = H.map j ≫ (bc.inv ≫
        (TopPair.singularHomologyMap f R 2 ≫ capNormalRelativeTransfer x d R) ≫ bc.hom) ≫ H.map r := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = H.map j ≫ (bc.inv ≫ TopPair.singularHomologyMap b R 2 ≫ bc.hom) ≫ H.map r := by
      rw [capPointFillingPair_transfer]
    _ = H.map j ≫ H.map (TopPair.Hom.snd b) ≫ H.map r := by rw [hb]
    _ = H.map ((j ≫ TopPair.Hom.snd b) ≫ r) := by simp only [Functor.map_comp, Category.assoc]
    _ = 𝟙 _ := by rw [hcircle]; exact H.map_id _

#print axioms capPointMeridian_actual
#print axioms capPointMeridianHomology_left_inverse
end KnotHolonomy.ContractRevision20261109.SourceCapPointMeridian

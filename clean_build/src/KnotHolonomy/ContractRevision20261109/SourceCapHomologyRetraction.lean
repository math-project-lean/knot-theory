import KnotHolonomy.ContractRevision20261109.SourceCapLinkingPairMaps
import KnotHolonomy.ContractRevision20261109.SourceRelativeBoundaryNaturality

/-! The actual positive normal-meridian map has a left inverse on singular
H1, for every abelian coefficient object. Two actual excisions and the
bounded normal filling supply the whole diagram; no cap H0/Thom theorem or
global character is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapHomologyRetraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapExcision SourceContractiblePairBoundary
open SourceRelativeBoundaryNaturality SourcePuncturedComplexRadial
open SourceActualCapPositiveMeridian SourceCapLinkingPairMaps

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

abbrev homologyOneFunctor : TopCat.{0} ⥤ C := (singularHomologyFunctor C 1).obj R

def capNormalRelativeTransfer :
    (capBallPuncturedPair x d).singularHomology R 2 ⟶ complexPuncturedPair.singularHomology R 2 :=
  (capBallProductRelativeHomologyIso x d R 2).hom ≫
    TopPair.singularHomologyMap (capNormalProjectionPair x) R 2

theorem capBoundedFillingPair_transfer (k : Circle) :
    TopPair.singularHomologyMap (capBoundedFillingPair x d k) R 2 ≫
      capNormalRelativeTransfer x d R =
        TopPair.singularHomologyMap (capBoundedScalingPair x d k) R 2 := by
  let eb := @asIso C _ _ _
    (TopPair.singularHomologyMap (capBallExcisionPair x d) R 2)
    (capBallExcision_isIso x d R 2)
  let en := @asIso C _ _ _
    (TopPair.singularHomologyMap (capProductExcisionPair x d) R 2)
    (capProductExcision_isIso x d R 2)
  let et := capPositiveTubeHomologyIso x d R 2
  simp only [capBoundedFillingPair, capBoundedScalingPair, TopPair.singularHomologyMap_comp]
  change (TopPair.singularHomologyMap (capBoundedFillingParameterPair x d k) R 2 ≫
    et.hom ≫ eb.hom) ≫ ((eb.inv ≫ et.inv ≫ en.hom) ≫
      TopPair.singularHomologyMap (capNormalProjectionPair x) R 2) =
    TopPair.singularHomologyMap (capBoundedFillingParameterPair x d k) R 2 ≫
      en.hom ≫ TopPair.singularHomologyMap (capNormalProjectionPair x) R 2
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

local instance : ContractibleSpace (capBallPuncturedPair x d).fst := originalClosedBall4_contractible
local instance : ContractibleSpace complexPuncturedPair.fst :=
  show ContractibleSpace ℂ from inferInstance

def capMeridianHomologyRetraction :
    (homologyOneFunctor R).obj (capBallPuncturedPair x d).snd ⟶
      (homologyOneFunctor R).obj (TopCat.of Circle) :=
  (boundaryTwoIso (capBallPuncturedPair x d) R).inv ≫ capNormalRelativeTransfer x d R ≫
    (boundaryTwoIso complexPuncturedPair R).hom ≫
      (homologyOneFunctor R).map (TopCat.ofHom puncturedRadial)

theorem capMeridianHomologyRetraction_left_inverse (k : Circle) :
    (homologyOneFunctor R).map (TopCat.ofHom (capPositiveMeridian x d k)) ≫
      capMeridianHomologyRetraction x d R = 𝟙 _ := by
  let H := homologyOneFunctor R
  let f := capBoundedFillingPair x d k
  let b := capBoundedScalingPair x d k
  let j := TopCat.ofHom unitCircleInclusion
  let r := TopCat.ofHom puncturedRadial
  let bc := boundaryTwoIso complexPuncturedPair R
  let bb := boundaryTwoIso (capBallPuncturedPair x d) R
  have hμ : TopCat.ofHom (capPositiveMeridian x d k) = j ≫ TopPair.Hom.snd f :=
    congrArg TopCat.ofHom (capBoundedFillingPair_boundary x d k).symm
  have hf : bc.inv ≫ TopPair.singularHomologyMap f R 2 ≫ bb.hom =
      H.map (TopPair.Hom.snd f) := boundaryTwoIso_naturality f R
  have hb : bc.inv ≫ TopPair.singularHomologyMap b R 2 ≫ bc.hom =
      H.map (TopPair.Hom.snd b) := boundaryTwoIso_naturality b R
  have hcircle : (j ≫ TopPair.Hom.snd b) ≫ r = 𝟙 (TopCat.of Circle) :=
    congrArg TopCat.ofHom (capBoundedScalingPair_radial_boundary x d k)
  change H.map (TopCat.ofHom (capPositiveMeridian x d k)) ≫
    (bb.inv ≫ capNormalRelativeTransfer x d R ≫ bc.hom ≫ H.map r) = 𝟙 _
  rw [hμ, Functor.map_comp, ← hf]
  calc
    _ = H.map j ≫ (bc.inv ≫
        (TopPair.singularHomologyMap f R 2 ≫ capNormalRelativeTransfer x d R) ≫ bc.hom) ≫
          H.map r := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = H.map j ≫ (bc.inv ≫ TopPair.singularHomologyMap b R 2 ≫ bc.hom) ≫ H.map r := by
      rw [capBoundedFillingPair_transfer]
    _ = H.map j ≫ H.map (TopPair.Hom.snd b) ≫ H.map r := by rw [hb]
    _ = H.map ((j ≫ TopPair.Hom.snd b) ≫ r) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = 𝟙 _ := by
      rw [hcircle]
      exact H.map_id _

#print axioms capBoundedFillingPair_transfer
#print axioms capMeridianHomologyRetraction_left_inverse
end KnotHolonomy.ContractRevision20261109.SourceCapHomologyRetraction

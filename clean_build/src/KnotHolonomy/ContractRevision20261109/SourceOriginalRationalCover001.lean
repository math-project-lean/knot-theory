import KnotHolonomy.ContractRevision20261109.SourceOriginalRelativeRational001

/-! The original actual excision inverse and contractible-cover boundary
commute with the literal coefficient map. This supplies the precise
cover map used in the original sphere normalization, including its sign. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalRationalCover001
open DifferentialGeometry.Topology
open SourceIntegerRationalChain001 SourceIntegerRationalHomology001
open SourceOriginalRelativeRational001 SourceContractiblePairBoundary
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

variable {X : Type} [TopologicalSpace X] (A B : Set X)
variable (hA : IsOpen A) (hB : IsOpen B) (hc : A ∪ B=univ)

abbrev originalCoverIntersectionPair : TopPair :=
  originalSubsetPair (subspaceIntersection A B)

def rationalCoverExcisionMap : originalCoverIntersectionPair A B ⟶ originalSubsetPair A :=
  TopPair.ofSubsetMap (TopCat.ofHom (singularSubspaceInclusion B)) (subspaceIntersection_mapsTo A B)

theorem rationalCoverExcisionMap_eq : rationalCoverExcisionMap A B=
    TopPair.excisionMap (X:=TopCat.of X) B A := rfl

def rationalCoverExcisionIso (n : ℕ) :
    (originalCoverIntersectionPair A B).singularHomology rationalCoefficient n ≅
      (originalSubsetPair A).singularHomology rationalCoefficient n := by
  have hi : IsIso (TopPair.singularHomologyMap (rationalCoverExcisionMap A B) rationalCoefficient n) := by
    rw [rationalCoverExcisionMap_eq]
    apply TopPair.isIso_singularHomologyMap_excisionMap
    rw [hB.interior_eq,hA.interior_eq,union_comm,hc]
  exact @asIso _ _ _ _ (TopPair.singularHomologyMap
    (rationalCoverExcisionMap A B) rationalCoefficient n) hi

@[reassoc] theorem originalRationalExcision_hom (n : ℕ) :
    (integralRelativeOpenExcisionIso n A B hA hB hc).hom ≫ originalRelativeRationalHomologyMap A n=
      originalRelativeRationalHomologyMap (subspaceIntersection A B) n ≫
        rationalRestriction.map (rationalCoverExcisionIso A B hA hB hc n).hom :=
  originalRelativeRationalHomologyMap_naturality
    (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B) n

@[reassoc] theorem originalRationalExcision_inv (n : ℕ) :
    (integralRelativeOpenExcisionIso n A B hA hB hc).inv ≫
        originalRelativeRationalHomologyMap (subspaceIntersection A B) n=
      originalRelativeRationalHomologyMap A n ≫
        rationalRestriction.map (rationalCoverExcisionIso A B hA hB hc n).inv := by
  apply (cancel_mono (rationalRestriction.map (rationalCoverExcisionIso A B hA hB hc n).hom)).1
  simp only [Category.assoc]
  rw [←originalRationalExcision_hom]
  simp only [←Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rw [Category.assoc,←Functor.map_comp,Iso.inv_hom_id,
    CategoryTheory.Functor.map_id,Category.comp_id]

variable [ContractibleSpace A] [ContractibleSpace B]

def originalCoverBoundaryZ : integralSingularHomology 2 X ⟶
    integralSingularHomology 1 (subspaceIntersection A B) :=
  (integralAbsoluteToRelativeIsoOfContractible 0 A).hom ≫
    (integralRelativeOpenExcisionIso 2 A B hA hB hc).inv ≫
      (integralRelativeChainSequence_shortExact (subspaceIntersection A B)).δ 2 1 rfl

theorem originalCoverBoundaryZ_apply (z : integralSingularHomology 2 X) :
    (originalCoverBoundaryZ A B hA hB hc).hom z=
      integralHomologyContractibleCoverEquiv 0 A B hA hB hc z := rfl

def rationalCoverBoundaryIso : (chainComplexQ X).homology 2 ≅
    (chainComplexQ (subspaceIntersection A B)).homology 1 := by
  let P:=originalSubsetPair A
  letI : ContractibleSpace P.snd := show ContractibleSpace A from inferInstance
  letI : ContractibleSpace (originalCoverIntersectionPair A B).fst :=
    show ContractibleSpace B from inferInstance
  letI : IsIso (P.singularHomologyπ rationalCoefficient 2) :=
    TopPair.isIso_singularHomologyπ_of_contractibleSpace P rationalCoefficient 1
  exact asIso (P.singularHomologyπ rationalCoefficient 2) ≪≫
    (rationalCoverExcisionIso A B hA hB hc 2).symm ≪≫
      boundaryTwoIso (originalCoverIntersectionPair A B) rationalCoefficient

@[reassoc] theorem originalRationalCoverBoundary :
    originalCoverBoundaryZ A B hA hB hc ≫
        integerRationalHomologyMap (TopCat.toSSet.obj (TopCat.of (subspaceIntersection A B))) 1=
      integerRationalHomologyMap (TopCat.toSSet.obj (TopCat.of X)) 2 ≫
        rationalRestriction.map (rationalCoverBoundaryIso A B hA hB hc).hom := by
  let pZ : integralSingularHomology 2 X ⟶ integralRelativeHomology 2 A :=
    (integralAbsoluteToRelativeIsoOfContractible 0 A).hom
  let eZ : integralRelativeHomology 2 A ⟶ integralRelativeHomology 2 (subspaceIntersection A B) :=
    (integralRelativeOpenExcisionIso 2 A B hA hB hc).inv
  let dZ : integralRelativeHomology 2 (subspaceIntersection A B) ⟶
      integralSingularHomology 1 (subspaceIntersection A B) :=
    (integralRelativeChainSequence_shortExact (subspaceIntersection A B)).δ 2 1 rfl
  let pQ := (originalSubsetPair A).singularHomologyπ rationalCoefficient 2
  let eQ := (rationalCoverExcisionIso A B hA hB hc 2).inv
  let dQ := (originalCoverIntersectionPair A B).singularHomologyδ rationalCoefficient 2 1 rfl
  have hδ : dZ ≫ integerRationalHomologyMap
      (TopCat.toSSet.obj (TopCat.of (subspaceIntersection A B))) 1=
      originalRelativeRationalHomologyMap (subspaceIntersection A B) 2 ≫ rationalRestriction.map dQ :=
    originalRelativeRationalHomologyMap_δ (subspaceIntersection A B) 1
  have hE : eZ ≫ originalRelativeRationalHomologyMap (subspaceIntersection A B) 2=
      originalRelativeRationalHomologyMap A 2 ≫ rationalRestriction.map eQ :=
    originalRationalExcision_inv A B hA hB hc 2
  have hπ : pZ ≫ originalRelativeRationalHomologyMap A 2=
      integerRationalHomologyMap (TopCat.toSSet.obj (TopCat.of X)) 2 ≫ rationalRestriction.map pQ :=
    originalRelativeRationalHomologyMap_π A 2
  change pZ ≫ eZ ≫ dZ ≫ integerRationalHomologyMap _ 1=
    integerRationalHomologyMap _ 2 ≫ rationalRestriction.map (pQ ≫ eQ ≫ dQ)
  rw [hδ,←Category.assoc eZ,hE]
  simp only [Category.assoc]
  rw [←Category.assoc pZ,hπ]
  simp only [Functor.map_comp,Category.assoc]
  rfl

#print axioms originalRationalExcision_inv
#print axioms originalRationalCoverBoundary
end KnotHolonomy.ContractRevision20261109.SourceOriginalRationalCover001

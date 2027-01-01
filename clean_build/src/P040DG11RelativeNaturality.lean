import P040DG11RelativeRepresentatives

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW

 theorem relative_push_projection {X Y : TopCat.{0}} (A : Set X) (B : Set Y)
    (f : X ⟶ Y) (hf : MapsTo f A B) (k : ℕ) (c : (awQChains X).X k) :
    ((qSubsetπ B).f k).hom (((originalChainPush f).f k).hom c) =
      ((pairChainMap (TopPair.ofSubsetMap f hf)).f k).hom (((qSubsetπ A).f k).hom c) :=
  ConcreteCategory.congr_hom (pairπ_natural_f (TopPair.ofSubsetMap f hf) k) c

theorem relative_push_closed {X Y : TopCat.{0}} (A : Set X) (B : Set Y)
    (f : X ⟶ Y) (hf : MapsTo f A B) (n : ℕ)
    (c : (awQChains X).X (n+1))
    (hc : (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ A).f (n+1)).hom c) = 0) :
    (((qSubsetPair B).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ B).f (n+1)).hom (((originalChainPush f).f (n+1)).hom c)) = 0 := by
  rw [relative_push_projection A B f hf (n+1) c]
  have h := ConcreteCategory.congr_hom ((pairChainMap (TopPair.ofSubsetMap f hf)).comm (n+1) n)
    (((qSubsetπ A).f (n+1)).hom c)
  change (((qSubsetPair B).chainComplex coeff).d (n+1) n).hom
    (((pairChainMap (TopPair.ofSubsetMap f hf)).f (n+1)).hom _) =
    ((pairChainMap (TopPair.ofSubsetMap f hf)).f n).hom
      ((((qSubsetPair A).chainComplex coeff).d (n+1) n).hom _) at h
  rw [h,hc,map_zero]

theorem quotientCycleClass_push {X Y : TopCat.{0}} (A : Set X) (B : Set Y)
    (f : X ⟶ Y) (hf : MapsTo f A B) (n : ℕ)
    (c : (awQChains X).X (n+1))
    (hc : (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ A).f (n+1)).hom c) = 0) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) coeff (n+1)).hom
      (quotientCycleClass X A n c hc) =
      quotientCycleClass Y B n (((originalChainPush f).f (n+1)).hom c)
        (relative_push_closed A B f hf n c hc) := by
  unfold quotientCycleClass
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  apply congrArg (((qSubsetPair B).chainComplex coeff).homologyπ (n+1)).hom
  apply ((qSubsetPair B).chainComplex coeff).moduleCat_iCycles_injective (n+1)
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (relative_push_projection A B f hf (n+1) c).symm

#print axioms quotientCycleClass_push
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

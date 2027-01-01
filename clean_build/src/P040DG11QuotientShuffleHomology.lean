import P040DG11SmallFullProjection

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW PD03Reentry1024

/-- The full-support shuffle class depends only on the two original
relative homology classes, via the actual small/full support map. -/
theorem quotientShuffle_same22 (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V D : Set Z) (incl : U ∪ V ⊆ D) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c c' : (awQChains X).X 2) (d d' : (awQChains Y).X 2)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom (((qSubsetπ A).f 2).hom c) = 0)
    (hc' : (((qSubsetPair A).chainComplex coeff).d 2 1).hom (((qSubsetπ A).f 2).hom c') = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom (((qSubsetπ B).f 2).hom d) = 0)
    (hd' : (((qSubsetPair B).chainComplex coeff).d 2 1).hom (((qSubsetπ B).f 2).hom d') = 0)
    (sameL : quotientCycleClass X A 1 c hc = quotientCycleClass X A 1 c' hc')
    (sameR : quotientCycleClass Y B 1 d hd = quotientCycleClass Y B 1 d' hd')
    (hout : (((qSubsetPair D).chainComplex coeff).d 4 3).hom
      (((qSubsetπ D).f 4).hom (((originalChainPush F).f 4).hom
        (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)))) = 0)
    (hout' : (((qSubsetPair D).chainComplex coeff).d 4 3).hom
      (((qSubsetπ D).f 4).hom (((originalChainPush F).f 4).hom
        (actualShuffleBidegree X Y 2 2 (c' ⊗ₜ[ℚ] d')))) = 0) :
    quotientCycleClass Z D 3 (((originalChainPush F).f 4).hom
      (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d))) hout =
    quotientCycleClass Z D 3 (((originalChainPush F).f 4).hom
      (actualShuffleBidegree X Y 2 2 (c' ⊗ₜ[ℚ] d'))) hout' := by
  have h := (smallShuffleClass22_left X Y Z A B U V F insideL insideR c c' d hc hc' hd sameL).trans
    (smallShuffleClass22_right X Y Z A B U V F insideL insideR c' d d' hc' hd hd' sameR)
  have hh := congrArg (HomologicalComplex.homologyMap (smallToSubsetChain Z U V D incl) 4).hom h
  unfold smallShuffleClass22 at hh
  rw [smallToSubsetChain_class Z U V D incl 3 _ _ hout,
      smallToSubsetChain_class Z U V D incl 3 _ _ hout'] at hh
  exact hh

/-- The full-support shuffle class depends only on the two original
relative homology classes, via the actual small/full support map. -/
theorem quotientShuffle_same44 (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V D : Set Z) (incl : U ∪ V ⊆ D) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c c' : (awQChains X).X 4) (d d' : (awQChains Y).X 4)
    (hc : (((qSubsetPair A).chainComplex coeff).d 4 3).hom (((qSubsetπ A).f 4).hom c) = 0)
    (hc' : (((qSubsetPair A).chainComplex coeff).d 4 3).hom (((qSubsetπ A).f 4).hom c') = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 4 3).hom (((qSubsetπ B).f 4).hom d) = 0)
    (hd' : (((qSubsetPair B).chainComplex coeff).d 4 3).hom (((qSubsetπ B).f 4).hom d') = 0)
    (sameL : quotientCycleClass X A 3 c hc = quotientCycleClass X A 3 c' hc')
    (sameR : quotientCycleClass Y B 3 d hd = quotientCycleClass Y B 3 d' hd')
    (hout : (((qSubsetPair D).chainComplex coeff).d 8 7).hom
      (((qSubsetπ D).f 8).hom (((originalChainPush F).f 8).hom
        (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d)))) = 0)
    (hout' : (((qSubsetPair D).chainComplex coeff).d 8 7).hom
      (((qSubsetπ D).f 8).hom (((originalChainPush F).f 8).hom
        (actualShuffleBidegree X Y 4 4 (c' ⊗ₜ[ℚ] d')))) = 0) :
    quotientCycleClass Z D 7 (((originalChainPush F).f 8).hom
      (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d))) hout =
    quotientCycleClass Z D 7 (((originalChainPush F).f 8).hom
      (actualShuffleBidegree X Y 4 4 (c' ⊗ₜ[ℚ] d'))) hout' := by
  have h := (smallShuffleClass44_left X Y Z A B U V F insideL insideR c c' d hc hc' hd sameL).trans
    (smallShuffleClass44_right X Y Z A B U V F insideL insideR c' d d' hc' hd hd' sameR)
  have hh := congrArg (HomologicalComplex.homologyMap (smallToSubsetChain Z U V D incl) 8).hom h
  unfold smallShuffleClass44 at hh
  rw [smallToSubsetChain_class Z U V D incl 7 _ _ hout,
      smallToSubsetChain_class Z U V D incl 7 _ _ hout'] at hh
  exact hh

#print axioms quotientShuffle_same44
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

import P040DG11SmallProductHomology
import P040DG11AbsoluteRestriction

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW PD03Reentry1024

def unionToSubsetPair (Z : TopCat.{0}) (U V D : Set Z) (h : U ∪ V ⊆ D) :
    TopPair.ofSubset (X:=Z) (U ∪ V) ⟶ TopPair.ofSubset (X:=Z) D :=
  TopPair.ofSubsetMap (𝟙 Z) h

def smallToSubsetChain (Z : TopCat.{0}) (U V D : Set Z) (h : U ∪ V ⊆ D) :
    (unionSmallPair Z U V).chainComplex coeff ⟶ (qSubsetPair D).chainComplex coeff :=
  SSetPair.chainComplexMap (publicUnionComparison Z U V) coeff ≫
    pairChainMap (unionToSubsetPair Z U V D h)

theorem smallToSubsetChain_π (Z : TopCat.{0}) (U V D : Set Z) (h : U ∪ V ⊆ D) :
    (unionSmallPair Z U V).chainComplexπ coeff ≫ smallToSubsetChain Z U V D h = qSubsetπ D := by
  unfold smallToSubsetChain
  rw [←Category.assoc,publicUnionComparison_π]
  ext i v
  have hπ := pairπ_natural_f (unionToSubsetPair Z U V D h) i
  change (qPush (𝟙 Z)).f i ≫ (qSubsetπ D).f i =
    ((fullUnionPair Z U V).chainComplexπ coeff).f i ≫
      (pairChainMap (unionToSubsetPair Z U V D h)).f i at hπ
  have hm : ((fullUnionPair Z U V).chainComplexπ coeff).f i ≫
      (pairChainMap (unionToSubsetPair Z U V D h)).f i = (qSubsetπ D).f i := by
    simpa [qPush] using hπ.symm
  exact ConcreteCategory.congr_hom hm v

/-- The original small/full map retains the actual quotient representative. -/
theorem smallToSubsetChain_class (Z : TopCat.{0}) (U V D : Set Z) (h : U ∪ V ⊆ D)
    (n : ℕ) (c : (awQChains Z).X (n+1))
    (hsmall : (((unionSmallPair Z U V).chainComplex coeff).d (n+1) n).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f (n+1)).hom c) = 0)
    (hfull : (((qSubsetPair D).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ D).f (n+1)).hom c) = 0) :
    (HomologicalComplex.homologyMap (smallToSubsetChain Z U V D h) (n+1)).hom
      ((((unionSmallPair Z U V).chainComplex coeff).homologyπ (n+1)).hom
        (((unionSmallPair Z U V).chainComplex coeff).moduleCatCyclesMk
          ((((unionSmallPair Z U V).chainComplexπ coeff).f (n+1)).hom c) n (by simp) hsmall)) =
      quotientCycleClass Z D n c hfull := by
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  unfold quotientCycleClass
  apply congrArg (((qSubsetPair D).chainComplex coeff).homologyπ (n+1)).hom
  apply ((qSubsetPair D).chainComplex coeff).moduleCat_iCycles_injective (n+1)
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.f (n+1)) (smallToSubsetChain_π Z U V D h)) c

#print axioms smallToSubsetChain_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

import SC24ActualProductPrism

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open Universal SC20Actual

def chainGenerator (S : SSet.{0}) (k : ℕ) (s : S _⦋k⦌) : (S.chainComplex rationalCoeff).X k :=
  (S.ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ))

def coefficientTo (V : ModuleCat.{0} ℚ) (v : V) : rationalCoeff ⟶ V :=
  ModuleCat.ofHom
    { toFun := fun q => q.down • v
      map_add' := by intro a b; exact add_smul a.down b.down v
      map_smul' := by intro a b; exact mul_smul a b.down v }

def operatorOfValues (S : SSet.{0}) (k : ℕ) (V : ModuleCat.{0} ℚ)
    (f : S _⦋k⦌ → V) : (S.chainComplex rationalCoeff).X k ⟶ V :=
  Sigma.desc (fun s => coefficientTo V (f s))

theorem operatorOfValues_generator (S : SSet.{0}) (k : ℕ) (V : ModuleCat.{0} ℚ)
    (f : S _⦋k⦌ → V) (s : S _⦋k⦌) :
    (operatorOfValues S k V f).hom (chainGenerator S k s) = f s := by
  change (S.ιChainComplex s ≫ operatorOfValues S k V f).hom (ULift.up (1 : ℚ)) = _
  simp only [operatorOfValues,SSet.ιChainComplex,Sigma.ι_desc]
  exact one_smul ℚ (f s)

theorem chain_hom_ext_generator (S : SSet.{0}) (k : ℕ) (V : ModuleCat.{0} ℚ)
    (A B : (S.chainComplex rationalCoeff).X k ⟶ V)
    (h : ∀ s, A.hom (chainGenerator S k s) = B.hom (chainGenerator S k s)) : A = B := by
  apply S.chainComplex_hom_ext
  intro s
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  have hr : r = r.down • (ULift.up (1 : ℚ) : rationalCoeff) := by ext; simp
  rw [hr,map_smul,map_smul]
  exact congrArg (fun z => r.down • z) (h s)

theorem chainGenerator_boundary (S : SSet.{0}) (k : ℕ) (s : S _⦋k+1⦌) :
    ((S.chainComplex rationalCoeff).d (k+1) k).hom (chainGenerator S (k+1) s) =
      ∑ i : Fin (k+2), (-1 : ℤ)^i.val • chainGenerator S k (S.map (SimplexCategory.δ i).op s) := by
  have h := ConcreteCategory.congr_hom
    (SSet.ιChainComplex_d (R := rationalCoeff) (X := S) (x := s)) (ULift.up (1 : ℚ))
  simp only [ModuleCat.hom_sum,LinearMap.sum_apply] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rfl

def prismOperator (S : SSet.{0}) (k : ℕ) :
    (S.chainComplex rationalCoeff).X k ⟶ ((productSSet S).chainComplex rationalCoeff).X (k+1) :=
  operatorOfValues S k _ (fun s => realizedChain S k (k+1) s (prism k))

def diagonalOperator (S : SSet.{0}) (k : ℕ) :
    (S.chainComplex rationalCoeff).X k ⟶ ((productSSet S).chainComplex rationalCoeff).X k :=
  operatorOfValues S k _ (fun s => realizedChain S k k s (diagonal k))

def shuffleOperator (S : SSet.{0}) (k : ℕ) :
    (S.chainComplex rationalCoeff).X k ⟶ ((productSSet S).chainComplex rationalCoeff).X k :=
  operatorOfValues S k _ (fun s => realizedChain S k k s (alexanderWhitneyDiagonal k))

theorem prismOperator_boundary4 (S : SSet.{0}) :
    prismOperator S 4 ≫ ((productSSet S).chainComplex rationalCoeff).d 5 4 =
      diagonalOperator S 4 - shuffleOperator S 4 -
        (S.chainComplex rationalCoeff).d 4 3 ≫ prismOperator S 3 := by
  apply chain_hom_ext_generator S 4
  intro s
  change (((productSSet S).chainComplex rationalCoeff).d 5 4).hom
      ((prismOperator S 4).hom (chainGenerator S 4 s)) =
    (diagonalOperator S 4).hom (chainGenerator S 4 s) -
    (shuffleOperator S 4).hom (chainGenerator S 4 s) -
    (prismOperator S 3).hom (((S.chainComplex rationalCoeff).d 4 3).hom (chainGenerator S 4 s))
  simp only [prismOperator,diagonalOperator,shuffleOperator,operatorOfValues_generator,
    chainGenerator_boundary,map_sum,map_zsmul]
  exact actual_product_prism_boundary S s

theorem prismOperator_on_cycle4 (S : SSet.{0}) (z : (S.chainComplex rationalCoeff).X 4)
    (hz : ((S.chainComplex rationalCoeff).d 4 3).hom z = 0) :
    (diagonalOperator S 4).hom z - (shuffleOperator S 4).hom z =
      (((productSSet S).chainComplex rationalCoeff).d 5 4).hom ((prismOperator S 4).hom z) := by
  have h := ConcreteCategory.congr_hom (prismOperator_boundary4 S) z
  change _ = _ - _ - (prismOperator S 3).hom (((S.chainComplex rationalCoeff).d 4 3).hom z) at h
  rw [hz,map_zero,sub_zero] at h
  exact h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24

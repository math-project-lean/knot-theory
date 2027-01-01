import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalRelativeChain
import PD031024SumQuotient
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)

def leftDenominator : (qSubsetPair A).left ⟶ (unionSmallDenominator Y A B).toSSet :=
  toSmallSingularSubcomplex (X:=Y) ![A,B] (Matrix.cons_val_zero A ![B]).superset

def rightDenominator : (qSubsetPair B).left ⟶ (unionSmallDenominator Y A B).toSSet :=
  toSmallSingularSubcomplex (X:=Y) ![A,B]
    ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset

theorem leftDenominator_factor (k : ℕ) :
    (SSet.chainComplexMap (leftDenominator Y A B) coeff).f k ≫
      (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f k =
        (qPush (subsetPair Y A).hom).f k := by
  have h : leftDenominator Y A B ≫ (unionSmallDenominator Y A B).ι = (qSubsetPair A).hom :=
    toSmallSingularSubcomplex_ι (X:=Y) _ _
  have hh := congrArg (fun f => (SSet.chainComplexMap f coeff).f k) h
  change (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map (_ ≫ _)).f k = _ at hh
  rw [Functor.map_comp,HomologicalComplex.comp_f] at hh
  exact hh

theorem rightDenominator_factor (k : ℕ) :
    (SSet.chainComplexMap (rightDenominator Y A B) coeff).f k ≫
      (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f k =
        (qPush (subsetPair Y B).hom).f k := by
  have h : rightDenominator Y A B ≫ (unionSmallDenominator Y A B).ι = (qSubsetPair B).hom :=
    toSmallSingularSubcomplex_ι (X:=Y) _ _
  have hh := congrArg (fun f => (SSet.chainComplexMap f coeff).f k) h
  change (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map (_ ≫ _)).f k = _ at hh
  rw [Functor.map_comp,HomologicalComplex.comp_f] at hh
  exact hh

theorem denominator_kills_of_two (k : ℕ) (T : ModuleCat.{0} ℚ)
    (L : (awQChains Y).X k ⟶ T)
    (hA : (qPush (subsetPair Y A).hom).f k ≫ L = 0)
    (hB : (qPush (subsetPair Y B).hom).f k ≫ L = 0) :
    (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f k ≫ L = 0 := by
  apply (unionSmallDenominator Y A B).toSSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc,SSet.ι_chainComplexMap_f,comp_zero]
  change (toSSet.obj Y).ιChainComplex (R:=coeff) s.val ≫ L = 0
  obtain ⟨i,hi⟩ := (mem_smallSingularSubcomplex_iff Y _ s.val).mp s.property
  fin_cases i
  · obtain ⟨t,ht⟩ := (mem_range_toSSet_subtypeVal_iff (X:=Y) A (Opposite.op ⦋k⦌) s.val).mpr hi
    rw [← ht,← SSet.ι_chainComplexMap_f,Category.assoc]
    change _ ≫ (qPush (subsetPair Y A).hom).f k ≫ L = 0
    rw [hA,comp_zero]
  · obtain ⟨t,ht⟩ := (mem_range_toSSet_subtypeVal_iff (X:=Y) B (Opposite.op ⦋k⦌) s.val).mpr hi
    rw [← ht,← SSet.ι_chainComplexMap_f,Category.assoc]
    change _ ≫ (qPush (subsetPair Y B).hom).f k ≫ L = 0
    rw [hB,comp_zero]

/-- The actual ambient small-denominator image is literally C(A)+C(B). -/
theorem denominator_range_eq_sum (k : ℕ) :
    LinearMap.range ((SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f k).hom =
      sumSubspace Y A B k := by
  apply le_antisymm
  · let Q := sumSubspace Y A B k
    let q : (awQChains Y).X k ⟶ ModuleCat.of ℚ (((awQChains Y).X k) ⧸ Q) := ModuleCat.ofHom Q.mkQ
    have ha : (qPush (subsetPair Y A).hom).f k ≫ q = 0 := by
      ext x
      change _ ∈ LinearMap.ker Q.mkQ
      rw [Submodule.ker_mkQ]
      have incl : LinearMap.range ((qPush (subsetPair Y A).hom).f k).hom ≤ Q := le_sup_left
      exact incl ⟨x,rfl⟩
    have hb : (qPush (subsetPair Y B).hom).f k ≫ q = 0 := by
      ext x
      change _ ∈ LinearMap.ker Q.mkQ
      rw [Submodule.ker_mkQ]
      have incl : LinearMap.range ((qPush (subsetPair Y B).hom).f k).hom ≤ Q := le_sup_right
      exact incl ⟨x,rfl⟩
    have h := denominator_kills_of_two Y A B k _ q ha hb
    rintro x ⟨c,rfl⟩
    have hh : _ ∈ LinearMap.ker Q.mkQ := ConcreteCategory.congr_hom h c
    rw [Submodule.ker_mkQ] at hh
    exact hh
  · apply sup_le
    · rintro x ⟨c,rfl⟩
      refine ⟨((SSet.chainComplexMap (leftDenominator Y A B) coeff).f k).hom c, ?_⟩
      exact ConcreteCategory.congr_hom (leftDenominator_factor Y A B k) c
    · rintro x ⟨c,rfl⟩
      refine ⟨((SSet.chainComplexMap (rightDenominator Y A B) coeff).f k).hom c, ?_⟩
      exact ConcreteCategory.congr_hom (rightDenominator_factor Y A B k) c
#print axioms denominator_range_eq_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

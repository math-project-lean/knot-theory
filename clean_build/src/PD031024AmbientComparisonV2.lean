import PD031024UnionComparisonV2
import PD031024UnionCapV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)

theorem internalDenominator_range :
    SSet.Subcomplex.range (internalUnionPair Y A B).hom = unionSmallDenominator Y A B := by
  ext n σ
  change (∃ s : (internalDenominator Y A B).obj n,
    (toSSet.map (ofHom (ContinuousMap.subtypeVal (A ∪ B)))).app n s.val = σ) ↔
    σ ∈ (unionSmallDenominator Y A B).obj n
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨i,hi⟩ := (mem_smallSingularSubcomplex_iff (unionSpace Y A B) _ s.val).mp s.property
    apply (mem_smallSingularSubcomplex_iff Y _ _).mpr
    refine ⟨i,?_⟩
    intro u hu
    obtain ⟨t,rfl⟩ := hu
    fin_cases i
    · exact hi (mem_range_self t)
    · exact hi (mem_range_self t)
  · intro hs
    obtain ⟨i,hi⟩ := (mem_smallSingularSubcomplex_iff Y _ σ).mp hs
    have hfull : range ⇑(Y.toSSetObjEquiv n σ) ⊆ A ∪ B := by
      intro u hu
      fin_cases i
      · exact Or.inl (hi hu)
      · exact Or.inr (hi hu)
    have hm := (mem_range_toSSet_subtypeVal_iff (X:=Y) (A ∪ B) n σ).mpr hfull
    obtain ⟨s,hs⟩ := hm
    refine ⟨⟨s,?_⟩,hs⟩
    apply (mem_smallSingularSubcomplex_iff (unionSpace Y A B) _ s).mpr
    refine ⟨i,?_⟩
    intro u hu
    obtain ⟨t,rfl⟩ := hu
    have e : (Y.toSSetObjEquiv n σ) t = (((unionSpace Y A B).toSSetObjEquiv n s) t).val := by
      rw [← hs]
      rfl
    have h := hi (mem_range_self t)
    rw [e] at h
    fin_cases i
    · exact h
    · exact h

private theorem ambientDenominatorIso_exists :
    ∃ e : (internalUnionPair Y A B).left ≅ (unionSmallDenominator Y A B).toSSet,
      e.hom ≫ (unionSmallDenominator Y A B).ι = (internalUnionPair Y A B).hom := by
  rw [← internalDenominator_range Y A B]
  exact ⟨asIso (SSet.Subcomplex.toRange (internalUnionPair Y A B).hom),
    SSet.Subcomplex.toRange_ι (internalUnionPair Y A B).hom⟩

def ambientDenominatorIso : (internalUnionPair Y A B).left ≅ (unionSmallDenominator Y A B).toSSet :=
  (ambientDenominatorIso_exists Y A B).choose

theorem ambientDenominatorIso_ι :
    (ambientDenominatorIso Y A B).hom ≫ (unionSmallDenominator Y A B).ι =
      (internalUnionPair Y A B).hom := (ambientDenominatorIso_exists Y A B).choose_spec

def ambientPairIso : internalUnionPair Y A B ≅ unionSmallPair Y A B where
  hom := SSetPair.homMk (ambientDenominatorIso Y A B).hom (𝟙 _) (by
    exact (ambientDenominatorIso_ι Y A B).trans
      (Category.comp_id (internalUnionPair Y A B).hom).symm)
  inv := SSetPair.homMk (ambientDenominatorIso Y A B).inv (𝟙 _) (by
    let e := ambientDenominatorIso Y A B
    have h := ambientDenominatorIso_ι Y A B
    change e.inv ≫ (internalUnionPair Y A B).hom = (unionSmallDenominator Y A B).ι ≫ 𝟙 _
    calc
      _ = e.inv ≫ e.hom ≫ (unionSmallDenominator Y A B).ι := congrArg (fun m => e.inv ≫ m) h.symm
      _ = (unionSmallDenominator Y A B).ι := Iso.inv_hom_id_assoc e _
      _ = _ := (Category.comp_id _).symm)
  hom_inv_id := by ext <;> simp [SSetPair.homMk]
  inv_hom_id := by ext <;> simp [SSetPair.homMk]

def publicUnionHomologyIso (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    ((unionSmallPair Y A B).chainComplex coeff).homology n ≅
      ((fullUnionPair Y A B).chainComplex coeff).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).mapIso
      (ambientPairIso Y A B)).symm ≪≫ internalUnionHomologyIso Y A B hA hB n
#print axioms internalDenominator_range
#print axioms publicUnionHomologyIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

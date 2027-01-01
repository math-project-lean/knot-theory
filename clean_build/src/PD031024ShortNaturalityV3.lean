import PD031024MiddleHomotopyV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
variable {C C' D D' : ChainComplex (ModuleCat.{0} ℚ) ℕ}
variable (f : C ⟶ C') (g : D ⟶ D')
variable (i j k l m n : ℕ)
variable (hi : (ComplexShape.down ℕ).prev j=i) (hk : (ComplexShape.down ℕ).next j=k)
variable (hl : (ComplexShape.down ℕ).prev m=l) (hn : (ComplexShape.down ℕ).next m=n)

theorem shortHomology_natural (a : C.sc' i j k ⟶ D.sc' l m n)
    (b : C'.sc' i j k ⟶ D'.sc' l m n)
    (h : f.f j ≫ b.τ₂ = a.τ₂ ≫ g.f m) :
    HomologicalComplex.homologyMap f j ≫
      (C'.homologyIsoSc' i j k hi hk).hom ≫ ShortComplex.homologyMap b ≫ (D'.homologyIsoSc' l m n hl hn).inv =
    (C.homologyIsoSc' i j k hi hk).hom ≫ ShortComplex.homologyMap a ≫
      (D.homologyIsoSc' l m n hl hn).inv ≫ HomologicalComplex.homologyMap g m := by
  let fs := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) i j k).map f
  let gs := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) l m n).map g
  have hs : ShortComplex.homologyMap fs ≫ ShortComplex.homologyMap b =
      ShortComplex.homologyMap a ≫ ShortComplex.homologyMap gs := by
    rw [← ShortComplex.homologyMap_comp,← ShortComplex.homologyMap_comp]
    apply homologyMap_eq_of_middle _ _ 0 0
    let am : C.X j ⟶ D.X m := a.τ₂
    let bm : C'.X j ⟶ D'.X m := b.τ₂
    change f.f j ≫ bm = C.d j k ≫ (0 : C.X k ⟶ D'.X m) + (0 : C.X j ⟶ D'.X l) ≫ D'.d l m + am ≫ g.f m
    simpa only [comp_zero,zero_comp,zero_add] using h
  have hg : ShortComplex.homologyMap gs ≫ (D'.homologyIsoSc' l m n hl hn).inv =
      (D.homologyIsoSc' l m n hl hn).inv ≫ HomologicalComplex.homologyMap g m := by
    apply (cancel_mono (D'.homologyIsoSc' l m n hl hn).hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom]
    simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
    rfl
  rw [HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom_assoc]
  change (C.homologyIsoSc' i j k hi hk).hom ≫ ShortComplex.homologyMap fs ≫
      ShortComplex.homologyMap b ≫ (D'.homologyIsoSc' l m n hl hn).inv = _
  rw [← Category.assoc (ShortComplex.homologyMap fs),hs,Category.assoc,hg]
#print axioms shortHomology_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

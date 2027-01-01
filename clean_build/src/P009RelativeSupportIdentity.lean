import P009RelativeNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059

variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y) (B : Set Y)

theorem supportIntersection_eq {n : ℕ} (l : actualOrderedLabels (ι:=ι) n) :
    actualIntersectionSpecies (supported K B) U l =
      supported (actualIntersectionSpecies K U l) B := by
  ext q s
  constructor
  · rintro ⟨⟨⟨hk,hB⟩,hu⟩,hl⟩
    exact ⟨⟨⟨hk,hu⟩,hl⟩,hB⟩
  · rintro ⟨⟨⟨hk,hu⟩,hl⟩,hB⟩
    exact ⟨⟨⟨hk,hB⟩,hu⟩,hl⟩

def oldSupportToSpeciesRow (n q : ℕ) :
    actualOrderedSupportRow K U B n q ⟶ actualOrderedRow (supported K B) U n q :=
  Sigma.desc (fun l =>
    (SSet.chainComplexMap (SSet.Subcomplex.eqToIso (supportIntersection_eq K U B l)).inv rationalCoeff).f q ≫
      Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n =>
        (chains (actualIntersectionSpecies (supported K B) U e)).X q) l)

def speciesToOldSupportRow (n q : ℕ) :
    actualOrderedRow (supported K B) U n q ⟶ actualOrderedSupportRow K U B n q :=
  Sigma.desc (fun l =>
    (SSet.chainComplexMap (SSet.Subcomplex.eqToIso (supportIntersection_eq K U B l)).hom rationalCoeff).f q ≫
      Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n =>
        (chains (supported (actualIntersectionSpecies K U e) B)).X q) l)

theorem oldSupportToSpeciesRow_forget (n q : ℕ) :
    oldSupportToSpeciesRow K U B n q ≫ rowInclusion U (show supported K B ≤ K from inf_le_left) n q =
      actualOrderedSupportForget K U B n q := by
  apply Sigma.hom_ext
  intro l
  apply (supported (actualIntersectionSpecies K U l) B).toSSet.chainComplex_hom_ext
  intro s
  simp only [oldSupportToSpeciesRow, rowInclusion, actualOrderedSupportForget,
    ← Category.assoc, Sigma.ι_comp_desc]
  simp only [Category.assoc, Sigma.ι_comp_desc]
  simp only [← Category.assoc, SSet.ι_chainComplexMap_f]
  rfl

theorem speciesToOldSupportRow_forget (n q : ℕ) :
    speciesToOldSupportRow K U B n q ≫ actualOrderedSupportForget K U B n q =
      rowInclusion U (show supported K B ≤ K from inf_le_left) n q := by
  apply Sigma.hom_ext
  intro l
  apply (actualIntersectionSpecies (supported K B) U l).toSSet.chainComplex_hom_ext
  intro s
  simp only [speciesToOldSupportRow, rowInclusion, actualOrderedSupportForget,
    ← Category.assoc, Sigma.ι_comp_desc]
  simp only [Category.assoc, Sigma.ι_comp_desc]
  simp only [← Category.assoc, SSet.ι_chainComplexMap_f]
  rfl

theorem original_row_support_image (n q : ℕ) :
    (rowInclusion U (show supported K B ≤ K from inf_le_left) n q).hom.range =
      (actualOrderedSupportForget K U B n q).hom.range := by
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    refine ⟨(speciesToOldSupportRow K U B n q).hom c,?_⟩
    exact ConcreteCategory.congr_hom (speciesToOldSupportRow_forget K U B n q) c
  · rintro _ ⟨c,rfl⟩
    refine ⟨(oldSupportToSpeciesRow K U B n q).hom c,?_⟩
    exact ConcreteCategory.congr_hom (oldSupportToSpeciesRow_forget K U B n q) c

def oldSupportToSpeciesTotal (N : ℕ) : actualTotalSupport K U B N →ₗ[ℚ] actualTotal (supported K B) U N :=
  LinearMap.pi (fun a => (oldSupportToSpeciesRow K U B (a.val.1+1) a.val.2).hom.comp (LinearMap.proj a))

def speciesToOldSupportTotal (N : ℕ) : actualTotal (supported K B) U N →ₗ[ℚ] actualTotalSupport K U B N :=
  LinearMap.pi (fun a => (speciesToOldSupportRow K U B (a.val.1+1) a.val.2).hom.comp (LinearMap.proj a))

theorem oldSupportToSpeciesTotal_forget (N : ℕ) (c : actualTotalSupport K U B N) :
    totalInclusionLinear U (show supported K B ≤ K from inf_le_left) N (oldSupportToSpeciesTotal K U B N c) =
      actualTotalSupportForget K U B N c := by
  funext a
  exact ConcreteCategory.congr_hom (oldSupportToSpeciesRow_forget K U B (a.val.1+1) a.val.2) (c a)

theorem speciesToOldSupportTotal_forget (N : ℕ) (c : actualTotal (supported K B) U N) :
    actualTotalSupportForget K U B N (speciesToOldSupportTotal K U B N c) =
      totalInclusionLinear U (show supported K B ≤ K from inf_le_left) N c := by
  funext a
  exact ConcreteCategory.congr_hom (speciesToOldSupportRow_forget K U B (a.val.1+1) a.val.2) (c a)

theorem original_total_support_image (N : ℕ) :
    (totalInclusionLinear U (show supported K B ≤ K from inf_le_left) N).range =
      (actualTotalSupportForget K U B N).range := by
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    exact ⟨speciesToOldSupportTotal K U B N c, speciesToOldSupportTotal_forget K U B N c⟩
  · rintro _ ⟨c,rfl⟩
    exact ⟨oldSupportToSpeciesTotal K U B N c, oldSupportToSpeciesTotal_forget K U B N c⟩

#print axioms original_row_support_image
#print axioms original_total_support_image

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative

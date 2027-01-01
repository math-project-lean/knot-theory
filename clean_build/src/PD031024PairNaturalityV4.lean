import PD031024PublicReadbackV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable {Y Z : TopCat.{0}} {A B : Set Y} {A' B' : Set Z}
variable (f : Y ⟶ Z) (hA : MapsTo f A A') (hB : MapsTo f B B')

def unionSmallMap : unionSmallPair Y A B ⟶ unionSmallPair Z A' B' :=
  SSetPair.homMk (smallSingularSubcomplexMap ![A,B] ![A',B'] f id (by
    intro i; fin_cases i
    · exact hA
    · exact hB)) (toSSet.map f) (smallSingularSubcomplexMap_ι _ _ _ _ _)

def unionFullMap : fullUnionPair Y A B ⟶ fullUnionPair Z A' B' :=
  TopPair.toSSetPair.map (TopPair.ofSubsetMap f (by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hA hx)
    · exact Or.inr (hB hx)))

theorem union_comparison_natural :
    unionSmallMap f hA hB ≫ publicUnionComparison Z A' B' =
      publicUnionComparison Y A B ≫ unionFullMap f hA hB := by
  have hr : (unionSmallMap f hA hB ≫ publicUnionComparison Z A' B').right =
      (publicUnionComparison Y A B ≫ unionFullMap f hA hB).right := by
    change toSSet.map f ≫ (publicUnionComparison Z A' B').right =
      (publicUnionComparison Y A B).right ≫ toSSet.map f
    rw [publicUnionComparison_right,publicUnionComparison_right]
    change toSSet.map f ≫ 𝟙 (toSSet.obj Z) = 𝟙 (toSSet.obj Y) ≫ toSSet.map f
    simp only [Category.id_comp,Category.comp_id]
  have hl : (unionSmallMap f hA hB ≫ publicUnionComparison Z A' B').left =
      (publicUnionComparison Y A B ≫ unionFullMap f hA hB).left := by
    apply (cancel_mono (fullUnionPair Z A' B').hom).mp
    have h1 := (unionSmallMap f hA hB ≫ publicUnionComparison Z A' B').w
    have h2 := (publicUnionComparison Y A B ≫ unionFullMap f hA hB).w
    change (unionSmallMap f hA hB ≫ publicUnionComparison Z A' B').left ≫ (fullUnionPair Z A' B').hom =
      (unionSmallPair Y A B).hom ≫ (unionSmallMap f hA hB ≫ publicUnionComparison Z A' B').right at h1
    change (publicUnionComparison Y A B ≫ unionFullMap f hA hB).left ≫ (fullUnionPair Z A' B').hom =
      (unionSmallPair Y A B).hom ≫ (publicUnionComparison Y A B ≫ unionFullMap f hA hB).right at h2
    exact h1.trans ((congrArg (fun t => (unionSmallPair Y A B).hom ≫ t) hr).trans h2.symm)
  ext n x <;> first
    | exact ConcreteCategory.congr_hom (NatTrans.congr_app hl n) x
    | exact ConcreteCategory.congr_hom (NatTrans.congr_app hr n) x

/-- Public inverse naturality follows from the actual pair square, not a chosen chain inverse. -/
theorem public_inverse_natural (oA : IsOpen A) (oB : IsOpen B)
    (oA' : IsOpen A') (oB' : IsOpen B') (k : ℕ) :
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (unionFullMap f hA hB) coeff) k ≫
      (publicUnionHomologyIso Z A' B' oA' oB' k).inv =
    (publicUnionHomologyIso Y A B oA oB k).inv ≫
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap (unionSmallMap f hA hB) coeff) k := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) k
  have h := congrArg F.map (union_comparison_natural f hA hB)
  rw [Functor.map_comp,Functor.map_comp] at h
  change HomologicalComplex.homologyMap (SSetPair.chainComplexMap (unionSmallMap f hA hB) coeff) k ≫
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap (publicUnionComparison Z A' B') coeff) k =
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff) k ≫
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap (unionFullMap f hA hB) coeff) k at h
  rw [← publicUnionHomologyIso_hom Z A' B' oA' oB' k,
    ← publicUnionHomologyIso_hom Y A B oA oB k] at h
  apply (cancel_mono (publicUnionHomologyIso Z A' B' oA' oB' k).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [h,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
#print axioms public_inverse_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

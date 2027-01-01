import PD081057InverseCapCorrection
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

/-- The original sc' homology construction sends an actual cycle representative
to the actual middle-map cycle. No injectivity after ambient inclusion. -/
theorem actual_short_representative
    (C D : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i j k a b c : ℕ)
    (hi : (ComplexShape.down ℕ).prev j = i) (hk : (ComplexShape.down ℕ).next j = k)
    (ha : (ComplexShape.down ℕ).prev b = a) (hc : (ComplexShape.down ℕ).next b = c)
    (F : C.sc' i j k ⟶ D.sc' a b c)
    (z : C.cycles j) (w : D.cycles b)
    (h : F.τ₂ (C.iCycles j z) = D.iCycles b w) :
    ((C.homologyIsoSc' i j k hi hk).hom ≫ ShortComplex.homologyMap F ≫
      (D.homologyIsoSc' a b c ha hc).inv).hom (C.homologyπ j z) =
        D.homologyπ b w := by
  let R := (C.cyclesIsoSc' i j k hi hk).hom ≫ ShortComplex.cyclesMap F ≫
    (D.cyclesIsoSc' a b c ha hc).inv
  have hr : R ≫ D.iCycles b = C.iCycles j ≫ F.τ₂ := by
    dsimp only [R]
    simp only [Category.assoc]
    rw [D.cyclesIsoSc'_inv_iCycles,ShortComplex.cyclesMap_i,
      ←Category.assoc,C.cyclesIsoSc'_hom_iCycles]
  have hz : R z = w := by
    apply (ModuleCat.mono_iff_injective (D.iCycles b)).mp inferInstance
    exact (ConcreteCategory.congr_hom hr z).trans h
  have hp : C.homologyπ j ≫ (C.homologyIsoSc' i j k hi hk).hom ≫
      ShortComplex.homologyMap F ≫ (D.homologyIsoSc' a b c ha hc).inv =
      R ≫ D.homologyπ b := by
    rw [←Category.assoc (C.homologyπ j),C.π_homologyIsoSc'_hom]
    simp only [Category.assoc]
    rw [ShortComplex.homologyπ_naturality_assoc,D.π_homologyIsoSc'_inv]
    rfl
  exact (ConcreteCategory.congr_hom hp z).trans (congrArg (fun x => D.homologyπ b x) hz)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

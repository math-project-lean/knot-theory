import PD081057ShortRepresentativeV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

theorem actual_short_cycle_lift
    (C D : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i j k a b c : ℕ)
    (hi : (ComplexShape.down ℕ).prev j = i) (hk : (ComplexShape.down ℕ).next j = k)
    (ha : (ComplexShape.down ℕ).prev b = a) (hc : (ComplexShape.down ℕ).next b = c)
    (F : C.sc' i j k ⟶ D.sc' a b c) (z : C.cycles j) :
    ∃ w : D.cycles b, F.τ₂ (C.iCycles j z) = D.iCycles b w := by
  let R := (C.cyclesIsoSc' i j k hi hk).hom ≫ ShortComplex.cyclesMap F ≫
    (D.cyclesIsoSc' a b c ha hc).inv
  refine ⟨R z,?_⟩
  have hr : R ≫ D.iCycles b = C.iCycles j ≫ F.τ₂ := by
    dsimp only [R]
    simp only [Category.assoc]
    rw [D.cyclesIsoSc'_inv_iCycles,ShortComplex.cyclesMap_i,
      ←Category.assoc,C.cyclesIsoSc'_hom_iCycles]
  exact (ConcreteCategory.congr_hom hr z).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

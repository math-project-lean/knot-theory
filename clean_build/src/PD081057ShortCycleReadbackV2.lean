import PD081057RelativeCapShortV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

 theorem short_cycle_readback
    (C D : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i j k l m n : ℕ)
    (hi : (ComplexShape.down ℕ).prev j=i) (hk : (ComplexShape.down ℕ).next j=k)
    (hl : (ComplexShape.down ℕ).prev m=l) (hn : (ComplexShape.down ℕ).next m=n)
    (f : C.sc' i j k ⟶ D.sc' l m n) (z : C.cycles j) (w : D.cycles m)
    (h : f.τ₂ ((C.iCycles j) z) = (D.iCycles m) w) :
    ((C.homologyIsoSc' i j k hi hk).hom ≫ ShortComplex.homologyMap f ≫
      (D.homologyIsoSc' l m n hl hn).inv) ((C.homologyπ j) z) = (D.homologyπ m) w := by
  let F := (C.homologyIsoSc' i j k hi hk).hom ≫ ShortComplex.homologyMap f ≫
      (D.homologyIsoSc' l m n hl hn).inv
  let M := (D.homologyIsoSc' l m n hl hn).hom ≫ (D.sc' l m n).homologyι
  have hs : C.homologyπ j ≫ F ≫ M = C.iCycles j ≫ f.τ₂ ≫ (D.sc' l m n).pOpcycles := by
    simp only [F,M,Category.assoc,Iso.inv_hom_id_assoc,
      HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.π_homologyMap_ι,
      HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  have ht : D.homologyπ m ≫ M = D.iCycles m ≫ (D.sc' l m n).pOpcycles := by
    simp only [M,HomologicalComplex.π_homologyIsoSc'_hom_assoc,
      ShortComplex.homology_π_ι, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  apply (ModuleCat.mono_iff_injective M).mp inferInstance
  have hs' := ConcreteCategory.congr_hom hs z
  have ht' := ConcreteCategory.congr_hom ht w
  change M (F ((C.homologyπ j) z)) = (D.sc' l m n).pOpcycles (f.τ₂ ((C.iCycles j) z)) at hs'
  change M ((D.homologyπ m) w) = (D.sc' l m n).pOpcycles ((D.iCycles m) w) at ht'
  exact hs'.trans ((congrArg (fun v => (D.sc' l m n).pOpcycles v) h).trans ht'.symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

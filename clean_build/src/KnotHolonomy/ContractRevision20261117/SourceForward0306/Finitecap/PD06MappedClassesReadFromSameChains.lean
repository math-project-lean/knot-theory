import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PrimitiveCutIntegralLES
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
theorem equalMappedClassesOfSameChains {R : Type} [Ring R] {C D E : ChainComplex (ModuleCat R) ℕ}
    (f : C ⟶ E) (g : D ⟶ E) (j : ℕ) (v : C.cycles j) (w : D.cycles j)
    (h : (f.f j).hom ((C.iCycles j).hom v) = (g.f j).hom ((D.iCycles j).hom w)) :
    (HomologicalComplex.homologyMap f j).hom ((C.homologyπ j).hom v) =
      (HomologicalComplex.homologyMap g j).hom ((D.homologyπ j).hom w) := by
  have eq : (HomologicalComplex.cyclesMap f j).hom v = (HomologicalComplex.cyclesMap g j).hom w := by
    apply (ModuleCat.mono_iff_injective (E.iCycles j)).mp inferInstance
    exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f j) v).trans (h.trans (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g j) w).symm)
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f j) v).trans ((congrArg (E.homologyπ j).hom eq).trans (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g j) w).symm)
#print axioms equalMappedClassesOfSameChains
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

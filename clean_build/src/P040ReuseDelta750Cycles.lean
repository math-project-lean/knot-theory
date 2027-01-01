import P040ReuseRelative746Excision
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Delta750
open Gauss730Coefficient Relative746
abbrev cycleComparison (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :=
  (K.sc n).mapCyclesIso rationalRestriction
abbrev homologyComparison (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :=
  (K.sc n).mapHomologyIso rationalRestriction

theorem inverseCycle_i (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :
    (cycleComparison K n).inv ≫ (restrictChains.obj K).iCycles n =
      rationalRestriction.map (K.iCycles n) := by
  change (cycleComparison K n).inv ≫ ((K.sc n).map rationalRestriction).iCycles = _
  erw [←rationalCycleImage_i (K.sc n),←Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rfl

theorem inverseCycle_homology (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :
    (cycleComparison K n).inv ≫ (restrictChains.obj K).homologyπ n ≫
      (homologyComparison K n).hom = rationalRestriction.map (K.homologyπ n) := by
  erw [←rationalCycleImage_π (K.sc n),←Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Delta750

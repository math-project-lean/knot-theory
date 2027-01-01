import PD081057ActualLiftAmbientSlotsV1
import PD081057OriginalCapProjectionReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

private abbrev sameMidL (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains K ⟶ (PD05.actualSmallSupportRow K L).X₂ :=
  biprod.inl

private abbrev sameMidR (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains L ⟶ (PD05.actualSmallSupportRow K L).X₂ :=
  biprod.inr

/-- The two cochain-slot readbacks use the already chosen original middle a.
No witness selection or cap is involved. -/
theorem actual_same_middle_support_projections
    (Y : TopCat.{0}) (K L : Set Y) (p : ℕ)
    (a : (dualSupportRow K L).X₂.X p) :
    (((qSubsetPair Kᶜ).chainComplexπ coeff ≫ sameMidL Y K L).f p ≫ a =
      pairπ (subsetPair Y Kᶜ) p ≫ ((sameMidL Y K L).f p ≫ a)) ∧
    (((qSubsetPair Lᶜ).chainComplexπ coeff ≫ sameMidR Y K L).f p ≫ a =
      pairπ (subsetPair Y Lᶜ) p ≫ ((sameMidR Y K L).f p ≫ a)) := by
  constructor
  · change (((qSubsetPair Kᶜ).chainComplexπ coeff).f p ≫
      (sameMidL Y K L).f p) ≫ a = _
    exact (Category.assoc _ _ _).trans (congrArg
      (fun (π : (awQChains Y).X p ⟶ (relQ (subsetPair Y Kᶜ)).X p) =>
        π ≫ ((sameMidL Y K L).f p ≫ a))
      (actual_cap_support_projection_readback Y Kᶜ p))
  · change (((qSubsetPair Lᶜ).chainComplexπ coeff).f p ≫
      (sameMidR Y K L).f p) ≫ a = _
    exact (Category.assoc _ _ _).trans (congrArg
      (fun (π : (awQChains Y).X p ⟶ (relQ (subsetPair Y Lᶜ)).X p) =>
        π ≫ ((sameMidR Y K L).f p ≫ a))
      (actual_cap_support_projection_readback Y Lᶜ p))

#print axioms actual_same_middle_support_projections

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

import PD081057LocalSmallRefinement
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_local_support_chain (Y : TopCat.{0}) {K L U : Set Y} (h : K ⊆ L)
    (p q : ℕ) (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff) :
    (actualLocalSmallRefinement Y (U:=U) h).f (p+q) ≫
      actualLocalCapMap Y K U p q a =
    actualLocalCapMap Y L U p q ((PD05.supportRestrictChain h).f p ≫ a) := by
  have : Mono ((qPush (subsetPair Y U).hom).f q) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y U q)
  apply (cancel_mono ((qPush (subsetPair Y U).hom).f q)).mp
  rw [Category.assoc,actualLocalCapMap_readback,actualLocalCapMap_readback]
  have hf := congrArg (fun F => F.f (p+q)) (actual_local_small_refinement_forget Y (U:=U) h)
  change (actualLocalSmallRefinement Y (U:=U) h).f (p+q) ≫
    (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+q) =
    (SSet.chainComplexMap (unionSmallDenominator Y Lᶜ U).ι coeff).f (p+q) at hf
  rw [← Category.assoc,hf]
  have hp := congrArg (fun F => F.f p) (PD05.restrictionProjection h)
  change pairπ (subsetPair Y Lᶜ) p ≫ (PD05.supportRestrictChain h).f p =
    pairπ (subsetPair Y Kᶜ) p at hp
  rw [← Category.assoc,hp]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

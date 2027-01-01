import PD071056RestrictionNaturality
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem rational_compact_extension_natural {Y : TopCat.{0}} [T2Space Y]
    {U K L : Set Y} (hU : IsOpen U) (hK : IsCompact K) (hL : IsCompact L)
    (h : K ⊆ L) (hLU : L ⊆ U) (q : ℕ) :
    rationalCompactExtension hU hK (h.trans hLU) q ≫ supportCohomologyMap coeff q h =
    TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (localSupportPairMap U h) q ≫ rationalCompactExtension hU hL hLU q := by
  let := rational_support_restriction_isIso hU hL.isClosed hLU q
  apply (cancel_mono (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
    (TopPair.excisionMap U Lᶜ) q)).mp
  rw [Category.assoc, support_restriction_natural, ← Category.assoc,
    rationalCompactExtension_restrict, Category.id_comp, Category.assoc,
    rationalCompactExtension_restrict, Category.comp_id]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.rational_compact_extension_natural

import PD071056NestedExcisionV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem nestedSupportPairMap_comp {Y : TopCat.{0}} {U V W : Set Y}
    (h : U ⊆ V) (j : V ⊆ W) (K : Set Y) :
    nestedSupportPairMap h K ≫ nestedSupportPairMap j K = nestedSupportPairMap (h.trans j) K := rfl

theorem nestedSupportRestriction_comp {Y : TopCat.{0}} {U V W : Set Y}
    (h : U ⊆ V) (j : V ⊆ W) (K : Set Y) (q : ℕ) :
    nestedSupportRestriction j K q ≫ nestedSupportRestriction h K q =
      nestedSupportRestriction (h.trans j) K q := by
  unfold nestedSupportRestriction
  rw [← TopPair.singularCohomologyMap_comp,nestedSupportPairMap_comp]

theorem nestedCompactExtension_comp {Y : TopCat.{0}} {U V W K : Set Y}
    (h : U ⊆ V) (j : V ⊆ W) (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (cK : IsClosed K) (kU : K ⊆ U) (q : ℕ) :
    nestedCompactExtension h hU hV cK kU q ≫ nestedCompactExtension j hV hW cK (kU.trans h) q =
      nestedCompactExtension (h.trans j) hU hW cK kU q := by
  let := nestedSupportRestriction_isIso h hU hV cK kU q
  let := nestedSupportRestriction_isIso j hV hW cK (kU.trans h) q
  let := nestedSupportRestriction_isIso (h.trans j) hU hW cK kU q
  apply (cancel_mono (nestedSupportRestriction (h.trans j) K q)).mp
  change (inv (nestedSupportRestriction h K q) ≫ inv (nestedSupportRestriction j K q)) ≫
      nestedSupportRestriction (h.trans j) K q =
    inv (nestedSupportRestriction (h.trans j) K q) ≫ nestedSupportRestriction (h.trans j) K q
  rw [IsIso.inv_hom_id,← nestedSupportRestriction_comp h j K q,Category.assoc,
    IsIso.inv_hom_id_assoc,IsIso.inv_hom_id]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

import PD071056NestedPairSquare
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

abbrev ambientSupportRestriction (Y : TopCat.{0}) (U K : Set Y) (q : ℕ) :=
  TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) (TopPair.excisionMap U Kᶜ) q
abbrev nestedSupportRestriction {Y : TopCat.{0}} {U W : Set Y} (h : U ⊆ W) (K : Set Y) (q : ℕ) :=
  TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) (nestedSupportPairMap h K) q

theorem nestedSupportRestriction_isIso {Y : TopCat.{0}} {U W K : Set Y}
    (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W) (cK : IsClosed K) (hKU : K ⊆ U) (q : ℕ) :
    IsIso (nestedSupportRestriction h K q) := by
  let : IsIso (ambientSupportRestriction Y U K q) := rational_support_restriction_isIso hU cK hKU q
  let : IsIso (ambientSupportRestriction Y W K q) := rational_support_restriction_isIso hW cK (hKU.trans h) q
  have e : nestedSupportRestriction h K q =
      inv (ambientSupportRestriction Y W K q) ≫ ambientSupportRestriction Y U K q := by
    have sq : ambientSupportRestriction Y W K q ≫ nestedSupportRestriction h K q = ambientSupportRestriction Y U K q := nested_restriction_square h K q
    rw [← sq,IsIso.inv_hom_id_assoc]
  rw [e]
  infer_instance

/-- Genuine extension for the nested inclusion is inverse to its actual singular cohomological restriction. -/
def nestedCompactExtension {Y : TopCat.{0}} {U W K : Set Y}
    (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W) (cK : IsClosed K) (hKU : K ⊆ U) (q : ℕ) :
    (TopPair.interPair U Kᶜ).singularCohomology coeff ℚ coeff q ⟶
      (TopPair.interPair W Kᶜ).singularCohomology coeff ℚ coeff q := by
  let := nestedSupportRestriction_isIso h hU hW cK hKU q
  exact inv (nestedSupportRestriction h K q)

def ambientCompactExtension (Y : TopCat.{0}) (U K : Set Y)
    (hU : IsOpen U) (cK : IsClosed K) (hKU : K ⊆ U) (q : ℕ) :
    (TopPair.interPair U Kᶜ).singularCohomology coeff ℚ coeff q ⟶ supportCohomology Y coeff K q := by
  let : IsIso (ambientSupportRestriction Y U K q) := rational_support_restriction_isIso hU cK hKU q
  exact inv (ambientSupportRestriction Y U K q)

theorem nestedCompactExtension_coherence {Y : TopCat.{0}} {U W K : Set Y}
    (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W) (cK : IsClosed K) (hKU : K ⊆ U) (q : ℕ) :
    nestedCompactExtension h hU hW cK hKU q =
      ambientCompactExtension Y U K hU cK hKU q ≫ ambientSupportRestriction Y W K q := by
  let := nestedSupportRestriction_isIso h hU hW cK hKU q
  let : IsIso (ambientSupportRestriction Y U K q) := rational_support_restriction_isIso hU cK hKU q
  apply (cancel_mono (nestedSupportRestriction h K q)).mp
  change inv (nestedSupportRestriction h K q) ≫ nestedSupportRestriction h K q =
    (inv (ambientSupportRestriction Y U K q) ≫ ambientSupportRestriction Y W K q) ≫ nestedSupportRestriction h K q
  have sq : ambientSupportRestriction Y W K q ≫ nestedSupportRestriction h K q = ambientSupportRestriction Y U K q := nested_restriction_square h K q
  rw [IsIso.inv_hom_id,Category.assoc,sq,IsIso.inv_hom_id]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

import PD071056SupportSystem
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem support_excision_cover {Y : TopCat.{0}} {U K : Set Y}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    interior U ∪ interior Kᶜ = univ := by
  rw [hU.interior_eq, hK.isOpen_compl.interior_eq]
  ext y
  simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
  by_cases hy : y ∈ K
  · exact Or.inl (hKU hy)
  · exact Or.inr hy

/-- Original relative cohomological restriction is an isomorphism by original
chain excision and exact rational linear duality, not by a new excision premise. -/
theorem rational_support_restriction_isIso {Y : TopCat.{0}} {U K : Set Y}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (q : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (TopPair.excisionMap U Kᶜ) q) := by
  apply RationalCap.relativeCohomologyMap_isIso_of_rationalHomology
  intro n
  exact TopPair.isIso_singularHomologyMap_excisionMap coeff U Kᶜ
    (support_excision_cover hU hK hKU) n

theorem complex_support_restriction_isIso {Y : TopCat.{0}} {U K : Set Y}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (q : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=values)
      (TopPair.excisionMap U Kᶜ) q) := by
  apply DG01.relativeCohomologyMap_isIso_of_rationalHomology
  intro n
  exact TopPair.isIso_singularHomologyMap_excisionMap coeff U Kᶜ
    (support_excision_cover hU hK hKU) n

/-- Extension at a fixed compact support is the inverse of actual restriction. -/
def rationalCompactExtension {Y : TopCat.{0}} [T2Space Y] {U K : Set Y}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ) :
    (TopPair.interPair U Kᶜ).singularCohomology coeff ℚ coeff q ⟶
      supportCohomology Y coeff K q := by
  let := rational_support_restriction_isIso hU hK.isClosed hKU q
  exact inv (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
    (TopPair.excisionMap U Kᶜ) q)

theorem rationalCompactExtension_restrict {Y : TopCat.{0}} [T2Space Y] {U K : Set Y}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ) :
    rationalCompactExtension hU hK hKU q ≫
      TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
        (TopPair.excisionMap U Kᶜ) q = 𝟙 _ := by
  let := rational_support_restriction_isIso hU hK.isClosed hKU q
  exact IsIso.inv_hom_id _

theorem restrict_rationalCompactExtension {Y : TopCat.{0}} [T2Space Y] {U K : Set Y}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ) :
    TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
        (TopPair.excisionMap U Kᶜ) q ≫
      rationalCompactExtension hU hK hKU q = 𝟙 _ := by
  let := rational_support_restriction_isIso hU hK.isClosed hKU q
  exact IsIso.hom_inv_id _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.rational_support_restriction_isIso
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.complex_support_restriction_isIso
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.rationalCompactExtension_restrict

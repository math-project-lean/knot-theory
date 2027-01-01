import PD071056SupportExcisionV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

/-- The original excision source is literally the support pair in the open subspace. -/
theorem excision_source_pair (Y : TopCat.{0}) (U K : Set Y) :
    TopPair.interPair U Kᶜ =
      TopPair.ofSubset (X:=TopCat.of U) ((Subtype.val ⁻¹' K)ᶜ) := rfl

def localSupportPairMap {Y : TopCat.{0}} (U : Set Y) {K L : Set Y} (h : K ⊆ L) :
    TopPair.interPair U Lᶜ ⟶ TopPair.interPair U Kᶜ :=
  supportPairMap (Y:=TopCat.of U) (preimage_mono h)

theorem support_excision_square {Y : TopCat.{0}} (U : Set Y)
    {K L : Set Y} (h : K ⊆ L) :
    localSupportPairMap U h ≫ TopPair.excisionMap U Kᶜ =
      TopPair.excisionMap U Lᶜ ≫ supportPairMap h := by
  rfl

theorem support_restriction_natural {Y : TopCat.{0}} (M : ModuleCat.{0} ℚ)
    (U : Set Y) {K L : Set Y} (h : K ⊆ L) (q : ℕ) :
    supportCohomologyMap M q h ≫
      TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=M)
        (TopPair.excisionMap U Lᶜ) q =
    TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=M)
        (TopPair.excisionMap U Kᶜ) q ≫
      TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=M)
        (localSupportPairMap U h) q := by
  change TopPair.singularCohomologyMap (supportPairMap h) q ≫ _ = _
  rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
  rw [support_excision_square]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

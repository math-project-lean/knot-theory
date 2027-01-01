import PD071056OpenMVZerosV5
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

def nestedOpenMap {Y : TopCat.{0}} {U W : Set Y} (h : U ⊆ W) : TopCat.of U ⟶ TopCat.of W :=
  TopCat.ofHom ⟨fun x => ⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩

def nestedSupportPairMap {Y : TopCat.{0}} {U W : Set Y} (h : U ⊆ W) (K : Set Y) :
    TopPair.interPair U Kᶜ ⟶ TopPair.interPair W Kᶜ :=
  TopPair.ofSubsetMap (nestedOpenMap h) (fun _ hx => hx)

theorem nested_excision_square {Y : TopCat.{0}} {U W : Set Y} (h : U ⊆ W) (K : Set Y) :
    nestedSupportPairMap h K ≫ TopPair.excisionMap W Kᶜ = TopPair.excisionMap U Kᶜ := by
  rfl

theorem nested_restriction_square {Y : TopCat.{0}} {U W : Set Y}
    (h : U ⊆ W) (K : Set Y) (q : ℕ) :
    TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) (TopPair.excisionMap W Kᶜ) q ≫
      TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) (nestedSupportPairMap h K) q =
    TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) (TopPair.excisionMap U Kᶜ) q := by
  rw [← TopPair.singularCohomologyMap_comp,nested_excision_square]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

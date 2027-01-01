import PD071056JointV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01 DG01.RationalCap

/-- The ACTUAL original relative cohomology, retaining the coefficient object.
In particular this is not a renamed relative homology group. -/
abbrev supportCohomology (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (K : Set Y) (q : ℕ) :=
  (TopPair.ofSubset (X:=Y) Kᶜ).singularCohomology coeff ℚ M q

/-- Inclusion of compact supports reverses the pair map. -/
def supportPairMap {Y : TopCat.{0}} {K L : Set Y} (h : K ⊆ L) :
    TopPair.ofSubset (X:=Y) Lᶜ ⟶ TopPair.ofSubset (X:=Y) Kᶜ :=
  TopPair.ofSubsetMap (𝟙 Y) (fun _ hx hk => hx (h hk))

@[simp] theorem supportPairMap_id (Y : TopCat.{0}) (K : Set Y) :
    supportPairMap (Y:=Y) (Subset.refl K) = 𝟙 (TopPair.ofSubset (X:=Y) Kᶜ) := by
  rfl

theorem supportPairMap_comp {Y : TopCat.{0}} {K L N : Set Y}
    (h : K ⊆ L) (j : L ⊆ N) :
    supportPairMap j ≫ supportPairMap h = supportPairMap (h.trans j) := by
  rfl

/-- Contravariance produces the required forward directed-support arrow. -/
def supportCohomologyMap {Y : TopCat.{0}} (M : ModuleCat.{0} ℚ) (q : ℕ)
    {K L : Set Y} (h : K ⊆ L) : supportCohomology Y M K q ⟶ supportCohomology Y M L q :=
  TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=M) (supportPairMap h) q

@[simp] theorem supportCohomologyMap_id (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ)
    (q : ℕ) (K : Set Y) : supportCohomologyMap M q (Subset.refl K) = 𝟙 (supportCohomology Y M K q) := by
  unfold supportCohomologyMap
  rw [supportPairMap_id,TopPair.singularCohomologyMap_id]

theorem supportCohomologyMap_comp {Y : TopCat.{0}} (M : ModuleCat.{0} ℚ) (q : ℕ)
    {K L N : Set Y} (h : K ⊆ L) (j : L ⊆ N) :
    supportCohomologyMap M q h ≫ supportCohomologyMap M q j = supportCohomologyMap M q (h.trans j) := by
  unfold supportCohomologyMap
  rw [←TopPair.singularCohomologyMap_comp,supportPairMap_comp]

/-- A common later compact support is the literal finite union. -/
theorem compact_common_support (Y : TopCat.{0}) (K L : Set Y)
    (hK : IsCompact K) (hL : IsCompact L) :
    IsCompact (K∪L) ∧ K ⊆ K∪L ∧ L ⊆ K∪L :=
  ⟨hK.union hL,subset_union_left,subset_union_right⟩
#print axioms supportCohomologyMap_comp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

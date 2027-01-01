import PD071056ExtensionNaturality
import Mathlib.Algebra.Colimit.DirectLimit
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
abbrev CompactSupportIndex (Y : TopCat.{0}) := {K : Set Y // IsCompact K}
instance supportIndexNonempty (Y : TopCat.{0}) : Nonempty (CompactSupportIndex Y) :=
  ⟨⟨∅, isCompact_empty⟩⟩
instance supportIndexDirected (Y : TopCat.{0}) : IsDirectedOrder (CompactSupportIndex Y) :=
  ⟨fun K L => ⟨⟨K.val ∪ L.val, K.property.union L.property⟩, subset_union_left, subset_union_right⟩⟩
instance supportIndexDecidableEq (Y : TopCat.{0}) : DecidableEq (CompactSupportIndex Y) := Classical.decEq _

abbrev SupportStage (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
    (K : CompactSupportIndex Y) : Type := supportCohomology Y M K.val q

def supportStageMap (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
    (K L : CompactSupportIndex Y) (h : K ≤ L) : SupportStage Y M q K →ₗ[ℚ] SupportStage Y M q L :=
  (supportCohomologyMap M q h).hom

instance supportDirectedSystem (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ) :
    DirectedSystem (SupportStage Y M q) (fun {_ _} h => supportStageMap Y M q _ _ h) where
  map_self := by
    intro K x
    exact congrArg (fun f : supportCohomology Y M K.val q ⟶ supportCohomology Y M K.val q => f.hom x)
      (supportCohomologyMap_id Y M q K.val)
  map_map := by
    intro N L K h j x
    exact congrArg (fun f : supportCohomology Y M K.val q ⟶ supportCohomology Y M N.val q => f.hom x)
      (supportCohomologyMap_comp M q h j)

abbrev compactSupportCohomology (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ) :=
  Module.DirectLimit (SupportStage Y M q) (supportStageMap Y M q)

abbrev compactSupportOf (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ) (K : CompactSupportIndex Y) :=
  Module.DirectLimit.of ℚ (CompactSupportIndex Y) (SupportStage Y M q) (supportStageMap Y M q) K

theorem compactSupport_representative (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
    (z : compactSupportCohomology Y M q) :
    ∃ (K : CompactSupportIndex Y) (x : SupportStage Y M q K), compactSupportOf Y M q K x = z :=
  Module.DirectLimit.exists_of z

theorem compactSupport_zero_exact (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
    {K : CompactSupportIndex Y} {x : SupportStage Y M q K}
    (h : compactSupportOf Y M q K x = 0) :
    ∃ L : CompactSupportIndex Y, ∃ hKL : K ≤ L, supportStageMap Y M q K L hKL x = 0 :=
  Module.DirectLimit.of.zero_exact h

theorem compactSupport_same_stage_equality (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
    {K : CompactSupportIndex Y} {x y : SupportStage Y M q K}
    (h : compactSupportOf Y M q K x = compactSupportOf Y M q K y) :
    ∃ L : CompactSupportIndex Y, ∃ hKL : K ≤ L,
      supportStageMap Y M q K L hKL x = supportStageMap Y M q K L hKL y :=
  Module.DirectLimit.exists_eq_of_of_eq h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.compactSupport_same_stage_equality

import PD071056CompactLimit
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem compactSupport_equality_iff (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
    (K L : CompactSupportIndex Y) (x : SupportStage Y M q K) (y : SupportStage Y M q L) :
    compactSupportOf Y M q K x = compactSupportOf Y M q L y ↔
    ∃ N : CompactSupportIndex Y, ∃ hKN : K ≤ N, ∃ hLN : L ≤ N,
      supportStageMap Y M q K N hKN x = supportStageMap Y M q L N hLN y := by
  constructor
  · intro h
    let Z : CompactSupportIndex Y := ⟨K.val ∪ L.val, K.property.union L.property⟩
    have hK : K ≤ Z := subset_union_left
    have hL : L ≤ Z := subset_union_right
    have hz : compactSupportOf Y M q Z (supportStageMap Y M q K Z hK x) =
        compactSupportOf Y M q Z (supportStageMap Y M q L Z hL y) := by
      simpa only [compactSupportOf, Module.DirectLimit.of_f] using h
    obtain ⟨N,hZN,e⟩ := compactSupport_same_stage_equality Y M q hz
    refine ⟨N,hK.trans hZN,hL.trans hZN,?_⟩
    calc
      _ = supportStageMap Y M q Z N hZN (supportStageMap Y M q K Z hK x) :=
        (congrArg (fun f : supportCohomology Y M K.val q ⟶ supportCohomology Y M N.val q => f.hom x)
          (supportCohomologyMap_comp M q hK hZN)).symm
      _ = supportStageMap Y M q Z N hZN (supportStageMap Y M q L Z hL y) := e
      _ = _ := congrArg (fun f : supportCohomology Y M L.val q ⟶ supportCohomology Y M N.val q => f.hom y)
        (supportCohomologyMap_comp M q hL hZN)
  · rintro ⟨N,hKN,hLN,e⟩
    have hh := congrArg (compactSupportOf Y M q N) e
    simpa only [compactSupportOf, Module.DirectLimit.of_f] using hh
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

import TauCeti.AlgebraicTopology.UniversalCover.Classification.SubgroupQuotient
import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.Covering.Clopen

/-!
The actual based-path subgroup quotient projection is a covering map.
The proof is adapted verbatim in its mathematical content from the first
covering theorem of TauCetiProject/TauCeti, commit
 d2083f0f1dd2136d02467ba36efbbe1af612e89c,
UniversalCover/Classification/Existence.lean (Apache-2.0, Tau Ceti contributors).
Only this needed theorem is implemented here; no bundled-cover category,
cyclic fundamental-group hypothesis, or unused new monodromy API is imported.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology

namespace KnotHolonomy.ContractRevision20261109.SourceSubgroupCovering
open TauCeti TauCeti.UniversalCover

variable {X : Type*} [TopologicalSpace X]

 theorem subgroupProjection_isCovering [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsCoveringMap (subgroupQuotientProj x₀ H) := by
  let p : UniversalCover x₀ → pathComponent x₀ := fun e =>
    ⟨proj e, by rw [← range_proj x₀]; exact ⟨e, rfl⟩⟩
  have hp : IsQuotientCoveringMap p (FundamentalGroup X x₀) := {
    toIsQuotientMap :=
      ({ surjective := fun x => by
            have hx : (x : X) ∈ Set.range (proj : UniversalCover x₀ → X) := by
              simpa only [range_proj] using x.2
            obtain ⟨e, he⟩ := hx
            exact ⟨e, Subtype.ext (by simpa only [p] using he)⟩
         continuous := (continuous_proj x₀).codRestrict _
         isOpenMap := (isCoveringMap x₀).isOpenMap.codRestrict _ } :
        IsOpenQuotientMap p).isQuotientMap
    continuous_const_smul g := continuous_const_smul g
    apply_eq_iff_mem_orbit := by
      intro e₁ e₂
      simp only [p, Subtype.mk.injEq]
      exact proj_eq_iff_mem_orbit
    disjoint := exists_nhds_smul_disjoint }
  let r : SubgroupQuotient x₀ H → pathComponent x₀ := fun y =>
    ⟨subgroupQuotientProj x₀ H y, range_subgroupQuotientProj x₀ H ▸ Set.mem_range_self y⟩
  have hr : r ∘ subgroupQuotientMap x₀ H = p := by
    funext e
    apply Subtype.ext
    exact congrFun (subgroupQuotientProj_comp_subgroupQuotientMap x₀ H) e
  have hr_cov : IsCoveringMap r := hp.isCoveringMap_of_comp
    (isQuotientCoveringMap_subgroupQuotientMap x₀ H) hr
  have hr_coe : Subtype.val ∘ r = subgroupQuotientProj x₀ H := by
    funext y
    rfl
  rw [← hr_coe]
  exact hr_cov.subtypeVal_comp (IsClopen.pathComponent x₀)

#print axioms subgroupProjection_isCovering
end KnotHolonomy.ContractRevision20261109.SourceSubgroupCovering

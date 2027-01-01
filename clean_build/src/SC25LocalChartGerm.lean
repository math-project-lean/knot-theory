import SC25LocalMapGerm

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter Topology CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

/-- The original chart local map reads a coordinate formula that holds
on a genuine neighborhood. No assertion about a partial chart away from
its source is needed. -/
theorem localChart_map_readback_of_germ
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T1Space X] [T1Space Y] [T1Space Z]
    (k : ℕ) (q : X) (e : OpenPartialHomeomorph Y Z) (p : Y) (hp : p ∈ e.source)
    (f : C(X,Y)) (hfp : f q = p) (hf : MapsTo (⇑f) {q}ᶜ {p}ᶜ)
    (g : C(X,Z)) (hg : MapsTo (⇑g) {q}ᶜ {e p}ᶜ)
    (hfg : (fun y => e (f y)) =ᶠ[𝓝 q] (⇑g)) :
    (integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom ∘ₗ
      integralRelativeHomologyMap k f hf = integralRelativeHomologyMap k g hg := by
  have hsrc : ∀ᶠ y in 𝓝 q, f y ∈ e.source :=
    f.continuous.continuousAt.preimage_mem_nhds (by simpa only [hfp] using e.open_source.mem_nhds hp)
  obtain ⟨S,hS,hall⟩ := (hfg.and hsrc).exists_mem
  obtain ⟨U,hUS,hU,hq⟩ := mem_nhds_iff.mp hS
  let j : C(U,X) := singularSubspaceInclusion U
  have hj : MapsTo (⇑j) {⟨q,hq⟩}ᶜ {q}ᶜ := by
    intro y hy he
    exact hy (Subtype.ext (mem_singleton_iff.mp he))
  have hfj : ∀ y, (f.comp j) y ∈ e.source := fun y => (hall y (hUS y.property)).2
  have hc : chartComposition e (f.comp j) hfj = g.comp j := by
    ext y
    exact (hall y (hUS y.property)).1
  have h := localChart_map_readback k e p hp (f.comp j) hfj {⟨q,hq⟩}ᶜ (hf.comp hj)
  have hcmap : integralRelativeHomologyMap k (chartComposition e (f.comp j) hfj)
      (chartComposition_avoids e p hp (f.comp j) hfj {⟨q,hq⟩}ᶜ (hf.comp hj)) =
        integralRelativeHomologyMap k (g.comp j) (hg.comp hj) :=
    integralRelativeHomologyMap.congr_simp k _ _ hc _
  rw [hcmap, integralRelativeHomologyMap_comp k j f hj hf,
    integralRelativeHomologyMap_comp k j g hj hg] at h
  let E := integralLocalHomologyNeighborhoodIso k q U hU hq
  have hjE : integralRelativeHomologyMap k j hj = E.hom.hom := by
    rw [integralLocalHomologyNeighborhoodIso_hom]
  rw [hjE] at h
  ext v
  obtain ⟨w,hw⟩ := E.toLinearEquiv.surjective v
  change E.hom.hom w = v at hw
  have hh := congrArg (fun L => L w) h
  change (integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom
      (integralRelativeHomologyMap k f hf (E.hom.hom w)) =
    integralRelativeHomologyMap k g hg (E.hom.hom w) at hh
  simpa only [LinearMap.comp_apply,hw] using hh

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

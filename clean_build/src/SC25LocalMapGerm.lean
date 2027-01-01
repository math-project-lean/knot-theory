import SC25LocalChartReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

/-- Original integral local homology depends only on the genuine
continuous map near its marked point. -/
theorem localHomologyMap_germ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] (k : ℕ) (p : X) (q : Y) (f g : C(X,Y))
    (hf : MapsTo (⇑f) {p}ᶜ {q}ᶜ) (hg : MapsTo (⇑g) {p}ᶜ {q}ᶜ)
    (U : Set X) (hU : IsOpen U) (hp : p ∈ U) (hfg : EqOn (⇑f) (⇑g) U) :
    integralRelativeHomologyMap k f hf = integralRelativeHomologyMap k g hg := by
  let j : C(U,X) := singularSubspaceInclusion U
  have hj : MapsTo (⇑j) {⟨p,hp⟩}ᶜ {p}ᶜ := by
    intro y hy he
    exact hy (Subtype.ext (mem_singleton_iff.mp he))
  have he : f.comp j = g.comp j := by
    ext y
    exact hfg y.property
  let e := integralLocalHomologyNeighborhoodIso k p U hU hp
  have h := integralRelativeHomologyMap.congr_simp k (f.comp j) (g.comp j) he (hf.comp hj)
  rw [integralRelativeHomologyMap_comp k j f hj hf,
    integralRelativeHomologyMap_comp k j g hj hg] at h
  have hj' : integralRelativeHomologyMap k j hj = e.hom.hom := by
    rw [integralLocalHomologyNeighborhoodIso_hom]
  rw [hj'] at h
  ext v
  obtain ⟨w,hw⟩ := e.toLinearEquiv.surjective v
  change e.hom.hom w = v at hw
  have hv := congrArg (fun L => L w) h
  change integralRelativeHomologyMap k f hf (e.hom.hom w) =
    integralRelativeHomologyMap k g hg (e.hom.hom w) at hv
  simpa only [hw] using hv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

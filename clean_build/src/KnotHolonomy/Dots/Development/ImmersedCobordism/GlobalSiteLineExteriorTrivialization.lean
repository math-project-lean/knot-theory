import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineLocalTotalMap
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCollarMaps

/-! # The actual exterior unitary trivialization covers both retained old collars -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1000000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteLineExterior_baseSet (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    (globalSiteLineTrivialization d y none).baseSet = (globalFormSiteRegion d y)ᶜ := rfl

theorem globalSiteLineExterior_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiffOn ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ∞
      (globalSiteLineTrivialization d y none) (globalSiteLineTrivialization d y none).source :=
  (globalSiteLineTrivialization d y none).contMDiffOn

theorem globalSiteLineExterior_inverse_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiffOn ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ∞
      (globalSiteLineTrivialization d y none).toOpenPartialHomeomorph.symm
        (globalSiteLineTrivialization d y none).target :=
  (globalSiteLineTrivialization d y none).contMDiffOn_symm

theorem globalSiteLineExterior_contains_old (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalExteriorOpen d) :
    globalExteriorInclusion d q ∈ (globalSiteLineTrivialization d y none).baseSet := by
  change globalExteriorInclusion d q ∉ globalFormSiteRegion d y
  intro h
  exact Set.disjoint_left.mp (globalFormSiteRegion_disjoint_exterior d y) h ⟨q,rfl⟩

theorem globalSiteLineExterior_outer_collar (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalOuterCollar d p ∈ (globalSiteLineTrivialization d y none).baseSet :=
  globalSiteLineExterior_contains_old d y (globalOuterCollarExterior d p)

theorem globalSiteLineExterior_inner_collar (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalInnerCollar d p ∈ (globalSiteLineTrivialization d y none).baseSet :=
  globalSiteLineExterior_contains_old d y (globalInnerCollarExterior d p)

end KnotHolonomy.Dots.Development.ImmersedCobordism

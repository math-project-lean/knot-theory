import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineComparisonInverse

/-! # Genuine smooth unitary local comparison of the actual global line bundle -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalSiteLineComparisonDiffeomorph (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Diffeomorph ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ))
      (GlobalSiteRestrictedTotal d y) (GlobalSitePulledLocalTotal d y) ∞ where
  toEquiv := globalSiteLineComparisonEquiv d y
  contMDiff_toFun := globalSiteLineComparisonEquiv_smooth d y
  contMDiff_invFun := globalSiteLineComparisonEquiv_inverse_smooth d y

theorem globalSiteLineComparisonDiffeomorph_base (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : GlobalSiteRestrictedTotal d y) :
    (globalSiteLineComparisonDiffeomorph d y p).proj = p.proj := rfl

def globalSiteLineComparisonVector (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : GlobalSitePulledLocalTotal d y) : ℂ × ℂ := p.snd.val

theorem globalSiteLineComparisonDiffeomorph_fiber (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) (v : GlobalSiteRestrictedFiber d y q) :
    globalSiteLineComparisonDiffeomorph d y ⟨q,v⟩ =
      (⟨q,globalSiteLineComparisonFiber d y q v⟩ : GlobalSitePulledLocalTotal d y) := rfl

def globalSiteLineComparisonMappedVector (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) (v : GlobalSiteRestrictedFiber d y q) : ℂ × ℂ :=
  globalSiteLineComparisonVector d y (globalSiteLineComparisonDiffeomorph d y ⟨q,v⟩)

theorem globalSiteLineComparisonDiffeomorph_complex_linear (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) (c : ℂ) (v w : GlobalSiteRestrictedFiber d y q) :
    globalSiteLineComparisonMappedVector d y q (c • v + w) =
      c • globalSiteLineComparisonMappedVector d y q v +
        globalSiteLineComparisonMappedVector d y q w := by
  change (globalSiteLineComparisonFiber d y q (c • v + w)).val =
    c • (globalSiteLineComparisonFiber d y q v).val + (globalSiteLineComparisonFiber d y q w).val
  rw [map_add, map_smul]
  rfl

theorem globalSiteLineComparisonDiffeomorph_unitary (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) (v w : GlobalSiteRestrictedFiber d y q) :
    physicalHermitian (globalSiteLineComparisonMappedVector d y q v)
      (globalSiteLineComparisonMappedVector d y q w) =
        globalSiteLineHermitian d y q.val v w :=
  globalSiteLineFiberToLocal_hermitian d y q.val q.property v w

end KnotHolonomy.Dots.Development.ImmersedCobordism

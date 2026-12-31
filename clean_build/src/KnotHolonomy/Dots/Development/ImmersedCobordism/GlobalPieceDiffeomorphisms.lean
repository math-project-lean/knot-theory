import KnotHolonomy.Dots.Development.ImmersedCobordism.OpenEmbeddingDiffeomorphism

/-! # Genuine diffeomorphisms from the actual pieces to their actual global images -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalExteriorImage (d : ImmersedDisk K) : TopologicalSpace.Opens (GlobalBlowup d) :=
  HalfspaceOpenEmbedding.imageOpen (globalExteriorInclusion_isOpenEmbedding d)

def globalLocalSiteImage (d : ImmersedDisk K) (y : ActualDoublePoint d) : TopologicalSpace.Opens (GlobalBlowup d) :=
  HalfspaceOpenEmbedding.imageOpen (globalLocalSiteInclusion_isOpenEmbedding d y)

theorem globalExteriorInclusion_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (globalExteriorInclusion d) :=
  HalfspaceOpenEmbedding.smooth (globalExteriorInclusion_isOpenEmbedding d)
    (globalExteriorChart_mem_maximalAtlas d)

theorem globalLocalSiteInclusion_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (globalLocalSiteInclusion d y) :=
  HalfspaceOpenEmbedding.smooth (globalLocalSiteInclusion_isOpenEmbedding d y)
    (globalLocalChart_mem_maximalAtlas d y)

def globalExteriorDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph (𝓡∂ 4) (𝓡∂ 4) (globalExteriorOpen d) (globalExteriorImage d) ∞ :=
  HalfspaceOpenEmbedding.diffeomorph (globalExteriorInclusion_isOpenEmbedding d)
    (globalExteriorChart_mem_maximalAtlas d)

def globalLocalSiteDiffeomorph (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Diffeomorph (𝓡∂ 4) (𝓡∂ 4) (globalLocalOpen d y) (globalLocalSiteImage d y) ∞ :=
  HalfspaceOpenEmbedding.diffeomorph (globalLocalSiteInclusion_isOpenEmbedding d y)
    (globalLocalChart_mem_maximalAtlas d y)

@[simp] theorem globalExteriorDiffeomorph_value (d : ImmersedDisk K) (q : globalExteriorOpen d) :
    (globalExteriorDiffeomorph d q).val = globalExteriorInclusion d q := rfl

@[simp] theorem globalLocalSiteDiffeomorph_value (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    (globalLocalSiteDiffeomorph d y x).val = globalLocalSiteInclusion d y x := rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism

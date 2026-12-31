import KnotHolonomy.Dots.Development.ImmersedCobordism.SheetHalfspaceNormalCharts

/-! # An actual original-source half-space chart contained in each unchanged sheet ball -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

theorem properTransformSheet_source_interior (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) : (p.val : E2) ∈ interior (PuncturedSource d) :=
  (disjointDoublePointSites d a.1).sourceClosed_subset_interior
    (siteSourceBall_subset _ _ (properTransformSheet_mem_closed d a p))

def sheetSourceChartRegion (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) : Set E2 :=
  interior (PuncturedSource d) ∩
    Metric.ball (siteSheetCenter (disjointDoublePointSites d a.1) a.2) (disjointDoublePointSites d a.1).radius ∩
    {q | 0 < ((EuclideanSpace.single 0 1 : E2) - (p.val : E2) + q) 0}

theorem sheetSourceChartRegion_isOpen (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) : IsOpen (sheetSourceChartRegion d a p) :=
  (isOpen_interior.inter Metric.isOpen_ball).inter (isOpen_lt continuous_const (by fun_prop))

def sheetSourceAmbientChart (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) : AmbientHalfspaceChart (PuncturedSource d) where
  ambient := (Homeomorph.addLeft ((EuclideanSpace.single 0 1 : E2) - (p.val : E2))).toOpenPartialHomeomorph.restrOpen
    (sheetSourceChartRegion d a p) (sheetSourceChartRegion_isOpen d a p)
  smooth := by
    change ContDiffOn ℝ ∞ (fun q : E2 => (EuclideanSpace.single 0 1 : E2) - (p.val : E2) + q) _
    exact (contDiff_const.add contDiff_id).contDiffOn
  smooth_symm := by
    change ContDiffOn ℝ ∞ (fun q : E2 => -((EuclideanSpace.single 0 1 : E2) - (p.val : E2)) + q) _
    exact (contDiff_const.add contDiff_id).contDiffOn
  cut q hq := iff_of_true (interior_subset hq.2.1.1) hq.2.2.le

theorem sheetSourceAmbientChart_mem_source (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) : (p.val : E2) ∈ (sheetSourceAmbientChart d a p).ambient.source := by
  refine ⟨mem_univ _, ⟨properTransformSheet_source_interior d a p, p.property⟩, ?_⟩
  simp

theorem sheetSourceAmbientChart_mem_sheet (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) (q : PuncturedSource d)
    (hq : (q : E2) ∈ (sheetSourceAmbientChart d a p).ambient.source) :
    q ∈ properTransformSheetOpen d a := hq.2.1.2

theorem sheetSourceAmbientChart_positive (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) (q : PuncturedSource d)
    (hq : (q : E2) ∈ (sheetSourceAmbientChart d a p).ambient.source) :
    0 < ((EuclideanSpace.single 0 1 : E2) - (p.val : E2) + (q : E2)) 0 := hq.2.2

@[simp] theorem sheetSourceAmbientChart_apply (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) (q : E2) :
    (sheetSourceAmbientChart d a p).ambient q = (EuclideanSpace.single 0 1 : E2) - (p.val : E2) + q := rfl

theorem sheetSourceAmbientChart_mem_maximalAtlas (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) :
    (sheetSourceAmbientChart d a p).chart p.val ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (PuncturedSource d) :=
  (sheetSourceAmbientChart d a p).mem_maximalAtlas
    (annulusCharts (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball)
    (annulusCharts_cover (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball) p.val

end KnotHolonomy.Dots.Development.ImmersedCobordism

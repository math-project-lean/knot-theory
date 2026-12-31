import KnotHolonomy.Dots.Development.ImmersedCobordism.SheetNormalCoordinates

/-! # Compatible strictly interior half-space charts adapted to the actual lifted sheets -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def sheetNormalShift {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (p : E2) : E4 :=
  sourcePlane ((EuclideanSpace.single 0 1 : E2) - (p - siteSheetCenter s b))

def sheetHalfspaceChart {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (p : E2) : OpenPartialHomeomorph LocalBlowup (EuclideanHalfSpace 4) :=
  (sheetEuclideanChart s b).trans (positiveHalfspaceChart (sheetNormalShift s b p))

theorem sheetNormalShift_source_formula {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (p q : E2) :
    sheetNormalShift s b p + sheetEuclideanChart s b (siteSourceLift s b q) =
      sourcePlane ((EuclideanSpace.single 0 1 : E2) - p + q) := by
  rw [sheetEuclideanChart_siteSourceLift]
  change sourcePlane ((EuclideanSpace.single 0 1 : E2) - (p - siteSheetCenter s b)) +
    sourcePlane (q - siteSheetCenter s b) = _
  rw [← map_add]
  congr 1
  abel

theorem siteSourceLift_mem_sheetHalfspaceChart {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (p q : E2)
    (hq : 0 < ((EuclideanSpace.single 0 1 : E2) - p + q) 0) :
    siteSourceLift s b q ∈ (sheetHalfspaceChart s b p).source := by
  refine ⟨sheetEuclideanChart_mem_source s b q, ?_⟩
  change 0 < (sheetNormalShift s b p + sheetEuclideanChart s b (siteSourceLift s b q)) 0
  rw [sheetNormalShift_source_formula, sourcePlane_coordinates]
  exact hq

/-- The actual extended target coordinates equal the original source coordinates followed by the standard plane. -/
theorem sheetHalfspaceChart_source_formula {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (p q : E2)
    (hq : 0 < ((EuclideanSpace.single 0 1 : E2) - p + q) 0) :
    (𝓡∂ 4) (sheetHalfspaceChart s b p (siteSourceLift s b q)) =
      sourcePlane ((EuclideanSpace.single 0 1 : E2) - p + q) := by
  change (𝓡∂ 4) (positiveHalfspaceChart (sheetNormalShift s b p)
    (sheetEuclideanChart s b (siteSourceLift s b q))) = _
  exact (positiveHalfspaceChart_model_apply (sheetNormalShift s b p)
    (sheetEuclideanChart s b (siteSourceLift s b q))
    (siteSourceLift_mem_sheetHalfspaceChart s b p q hq).2).trans (sheetNormalShift_source_formula s b p q)

theorem sheetHalfspaceChart_mem_source_center {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (p : E2) :
    siteSourceLift s b p ∈ (sheetHalfspaceChart s b p).source := by
  apply siteSourceLift_mem_sheetHalfspaceChart
  simp

theorem sheetHalfspaceChart_smooth_old {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (p : E2) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (sheetHalfspaceChart s b p) (sheetHalfspaceChart s b p).source :=
  (positiveHalfspaceChart_smooth _).comp ((sheetEuclideanChart_smooth s b).mono inter_subset_left)
    (fun _ hx => hx.2)

theorem sheetHalfspaceChart_inverse_smooth_old {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (p : E2) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (sheetHalfspaceChart s b p).symm (sheetHalfspaceChart s b p).target :=
  (sheetEuclideanChart_inverse_smooth s b).comp (positiveHalfspaceChart_inverse_smooth _).contMDiffOn
    (fun _ hx => hx.2)

theorem sheetHalfspaceChart_mem_maximalAtlas {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (p : E2) :
    sheetHalfspaceChart s b p ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ LocalBlowup := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (sheetHalfspaceChart_smooth_old s b p).comp localBlowup_model_inverse_smooth.contMDiffOn
      (fun _ hx => hx)
  · exact localBlowup_model_forward_smooth.comp_contMDiffOn (sheetHalfspaceChart_inverse_smooth_old s b p)

end KnotHolonomy.Dots.Development.ImmersedCobordism

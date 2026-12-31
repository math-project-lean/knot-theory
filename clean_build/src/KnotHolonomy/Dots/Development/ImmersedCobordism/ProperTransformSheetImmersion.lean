import KnotHolonomy.Dots.Development.ImmersedCobordism.SheetSourceHalfspaceChart

/-! # Actual strong immersion charts at every point of every lifted source sheet -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

/-- Restrict the explicit local normal chart to the actual local piece, then lift it through the quotient embedding. -/
def sheetGlobalNormalChart (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) : OpenPartialHomeomorph (GlobalBlowup d) (EuclideanHalfSpace 4) :=
  ((sheetHalfspaceChart (disjointDoublePointSites d a.1) a.2 p.val).subtypeRestr
    (show Nonempty (globalLocalOpen d a.1) from ⟨properTransformSheetLocal d a p⟩)).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d a.1)

theorem sheetGlobalNormalChart_mem_maximalAtlas (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (p : properTransformSheetOpen d a) :
    sheetGlobalNormalChart d a p ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (GlobalBlowup d) :=
  halfspace_chart_lift_mem_maximalAtlas (globalLocalSiteInclusion_isOpenEmbedding d a.1)
    (globalLocalChart_mem_maximalAtlas d a.1) _
    (halfspace_chart_restrict_mem_maximalAtlas _ (sheetHalfspaceChart_mem_maximalAtlas _ _ _)
      (globalLocalOpen d a.1) ⟨properTransformSheetLocal d a p⟩)

theorem globalProperTransform_mem_sheetGlobalNormalChart (d : ImmersedDisk K)
    (a : ActualDoublePoint d × Bool) (p q : properTransformSheetOpen d a)
    (hq : 0 < ((EuclideanSpace.single 0 1 : E2) - (p.val : E2) + (q.val : E2)) 0) :
    globalProperTransform d q.val ∈ (sheetGlobalNormalChart d a p).source := by
  rw [globalProperTransform_on_sheet d a q]
  refine ⟨properTransformSheetLocal d a q, ?_, rfl⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact siteSourceLift_mem_sheetHalfspaceChart _ _ _ _ hq

theorem sheetGlobalNormalChart_source_formula (d : ImmersedDisk K)
    (a : ActualDoublePoint d × Bool) (p q : properTransformSheetOpen d a)
    (hq : 0 < ((EuclideanSpace.single 0 1 : E2) - (p.val : E2) + (q.val : E2)) 0) :
    (𝓡∂ 4) (sheetGlobalNormalChart d a p (globalProperTransform d q.val)) =
      sourcePlane ((EuclideanSpace.single 0 1 : E2) - (p.val : E2) + (q.val : E2)) := by
  rw [globalProperTransform_on_sheet d a q]
  change (𝓡∂ 4) (((sheetHalfspaceChart (disjointDoublePointSites d a.1) a.2 p.val).subtypeRestr
    (show Nonempty (globalLocalOpen d a.1) from ⟨properTransformSheetLocal d a p⟩)).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d a.1)
        (globalLocalSiteInclusion d a.1 (properTransformSheetLocal d a q))) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact sheetHalfspaceChart_source_formula _ _ _ _ hq

/-- The actual map in actual compatible source/target half-space charts is u -> (u,0). -/
theorem globalProperTransform_isImmersionAt_sheet (d : ImmersedDisk K)
    (a : ActualDoublePoint d × Bool) (p : properTransformSheetOpen d a) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (globalProperTransform d) p.val := by
  let c := sheetSourceAmbientChart d a p
  let e := sheetGlobalNormalChart d a p
  have hp : (p.val : E2) ∈ c.ambient.source := sheetSourceAmbientChart_mem_source d a p
  have hgp : globalProperTransform d p.val ∈ e.source :=
    globalProperTransform_mem_sheetGlobalNormalChart d a p p (by simp)
  apply IsImmersionAtOfComplement.mk_of_continuousAt (globalProperTransform d).continuous.continuousAt
    splitFour.symm (c.chart p.val) e hp hgp
    (sheetSourceAmbientChart_mem_maximalAtlas d a p) (sheetGlobalNormalChart_mem_maximalAtlas d a p)
  intro u hu
  have hu' : (𝓡∂ 2).symm u ∈ (c.chart p.val).target ∧ u ∈ range (𝓡∂ 2) := by
    rwa [OpenPartialHomeomorph.extend_target] at hu
  let q : PuncturedSource d := (c.chart p.val).symm ((𝓡∂ 2).symm u)
  have hq : (q : E2) ∈ c.ambient.source := (c.chart p.val).map_target hu'.1
  have hsheet : q ∈ properTransformSheetOpen d a := sheetSourceAmbientChart_mem_sheet d a p q hq
  have hpos := sheetSourceAmbientChart_positive d a p q hq
  change (𝓡∂ 4) (sheetGlobalNormalChart d a p (globalProperTransform d q)) = splitFour.symm (u, 0)
  rw [sheetGlobalNormalChart_source_formula d a p ⟨q, hsheet⟩ hpos]
  change sourcePlane (c.ambient q) = sourcePlane u
  have hi : (c.chart p.val) q = (𝓡∂ 2).symm u := (c.chart p.val).right_inv hu'.1
  have hm := congrArg (𝓡∂ 2) hi
  have hc : (𝓡∂ 2) ((c.chart p.val) q) = c.ambient q :=
    halfspaceChart_apply_val p.val c.ambient c.cut hq
  rw [hc, (𝓡∂ 2).right_inv hu'.2] at hm
  exact congrArg sourcePlane hm

end KnotHolonomy.Dots.Development.ImmersedCobordism

import KnotHolonomy.Dots.Development.ImmersedCobordism.SelectedLocalOrientationCoordinates

/-! # Literal global local-to-exterior coordinate maps and their actual ambient formulas -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

def oldShellAmbientChartAt (d : ImmersedDisk K) (q : PuncturedSpace d) : AmbientHalfspaceChart (PuncturedSpace d) :=
  shellCharts (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
    (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target q

def selectedNormalizedBlowdown (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) : E4 → E4 :=
  normalizedSiteChart (disjointDoublePointSites d y) ∘ selectedLocalPhysicalBlowdown x.val

theorem selectedNormalizedBlowdown_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    ContDiff ℝ ∞ (selectedNormalizedBlowdown d y x) :=
  (normalizedSiteChart_smooth _).comp (selectedLocalPhysicalBlowdown_smooth x.val)

theorem selectedNormalizedBlowdown_jacobian_pos (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (v : E4)
    (h0 : selectedLocalPhysicalBlowdown x.val v ≠ 0)
    (hs : selectedLocalPhysicalBlowdown x.val v ∈ (normalizedSiteChart (disjointDoublePointSites d y)).source) :
    0 < LinearMap.det (fderiv ℝ (selectedNormalizedBlowdown d y x) v).toLinearMap := by
  change 0 < LinearMap.det (fderiv ℝ (normalizedSiteChart (disjointDoublePointSites d y) ∘
    selectedLocalPhysicalBlowdown x.val) v).toLinearMap
  rw [fderiv_comp v ((normalizedSiteChart_smooth _).differentiable (by simp) _)
    ((selectedLocalPhysicalBlowdown_smooth x.val).differentiable (by simp) _),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, selectedLocalPhysicalBlowdown_jacobian]
  exact mul_pos (normalizedSiteChart_jacobian_pos _ _ hs)
    (Complex.normSq_pos.mpr (fun h => h0 ((selectedLocalPhysicalBlowdown_eq_zero_iff x.val v).mpr h)))

def globalLocalToExteriorCoordinates (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (a : globalExteriorOpen d) (v : E4) : E4 :=
  (𝓡∂ 4) (((globalLocalChart d y x).symm.trans (globalExteriorChart d a)) ((𝓡∂ 4).symm v))

def globalLocalToExteriorDomain (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (a : globalExteriorOpen d) : Set E4 :=
  (𝓡∂ 4).symm ⁻¹' ((globalLocalChart d y x).symm.trans (globalExteriorChart d a)).source ∩ range (𝓡∂ 4)

/-- All domains and the literal ambient formula are proved from the actual global quotient overlap. -/
theorem globalLocalToExterior_actual_data (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (a : globalExteriorOpen d) {v : E4}
    (hv : v ∈ globalLocalToExteriorDomain d y x a) :
    selectedLocalPhysicalBlowdown x.val v ≠ 0 ∧
      selectedLocalPhysicalBlowdown x.val v ∈ (normalizedSiteChart (disjointDoublePointSites d y)).source ∧
      selectedNormalizedBlowdown d y x v ∈ (oldShellAmbientChartAt d a.val).ambient.source ∧
      globalLocalToExteriorCoordinates d y x a v =
        (oldShellAmbientChartAt d a.val).ambient (selectedNormalizedBlowdown d y x v) := by
  obtain ⟨q, hq, he, hshell⟩ := global_local_to_old_overlap d y x a ((𝓡∂ 4).symm v) hv.1
  let z := (chartAt (EuclideanHalfSpace 4) x).symm ((𝓡∂ 4).symm v)
  have hrel : (q.val : E4) = globalLocalMap d ⟨y, z⟩ := (globalExterior_local_eq_iff d q ⟨y, z⟩).mp he
  have hat := globalLocal_mem_attachment_source d q ⟨y, z⟩ hrel
  have hphys : realBlowdown z.val = selectedLocalPhysicalBlowdown x.val v :=
    selectedLocalPhysicalBlowdown_actual_piece d y x v hv.1.1 hv.2
  have hvalue : (q.val : E4) = selectedNormalizedBlowdown d y x v :=
    hrel.trans (congrArg (normalizedSiteChart (disjointDoublePointSites d y)) hphys)
  have hqold : (q.val : E4) ∈ (oldShellAmbientChartAt d a.val).ambient.source := by
    rw [open_halfspace_chart_source] at hq
    exact hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hphys]
    exact hat.1
  · rw [← hphys]
    exact hat.2
  · rw [← hvalue]
    exact hqold
  · change (𝓡∂ 4) (((globalLocalChart d y x).symm.trans (globalExteriorChart d a)) ((𝓡∂ 4).symm v)) = _
    rw [global_local_to_old_formula d y x a ((𝓡∂ 4).symm v) hv.1, hshell]
    have hmodel : (𝓡∂ 4) (chartAt (EuclideanHalfSpace 4) a.val q.val) =
        (oldShellAmbientChartAt d a.val).ambient (q.val : E4) :=
      halfspaceChart_apply_val a.val (oldShellAmbientChartAt d a.val).ambient
        (oldShellAmbientChartAt d a.val).cut hqold
    rw [hmodel, hvalue]

theorem globalLocalToExteriorDomain_mem_nhdsWithin (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (a : globalExteriorOpen d) {v : E4}
    (hv : v ∈ globalLocalToExteriorDomain d y x a) :
    globalLocalToExteriorDomain d y x a ∈ 𝓝[range (𝓡∂ 4)] v :=
  inter_mem (mem_nhdsWithin_of_mem_nhds
    ((((globalLocalChart d y x).symm.trans (globalExteriorChart d a)).open_source.preimage
      (𝓡∂ 4).continuous_symm).mem_nhds hv.1)) self_mem_nhdsWithin

/-- Actual global transition within-derivative, with all physical center exclusions discharged. -/
theorem globalLocalToExterior_fderivWithin (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (a : globalExteriorOpen d) {v : E4}
    (hv : v ∈ globalLocalToExteriorDomain d y x a) :
    fderivWithin ℝ (globalLocalToExteriorCoordinates d y x a) (range (𝓡∂ 4)) v =
      fderiv ℝ ((oldShellAmbientChartAt d a.val).ambient ∘ selectedNormalizedBlowdown d y x) v := by
  have heq : globalLocalToExteriorCoordinates d y x a =ᶠ[𝓝[range (𝓡∂ 4)] v]
      (oldShellAmbientChartAt d a.val).ambient ∘ selectedNormalizedBlowdown d y x := by
    filter_upwards [globalLocalToExteriorDomain_mem_nhdsWithin d y x a hv] with w hw
    exact (globalLocalToExterior_actual_data d y x a hw).2.2.2
  rw [heq.fderivWithin_eq (globalLocalToExterior_actual_data d y x a hv).2.2.2]
  have hc := (globalLocalToExterior_actual_data d y x a hv).2.2.1
  have ho := ((oldShellAmbientChartAt d a.val).smooth.contDiffAt
    ((oldShellAmbientChartAt d a.val).ambient.open_source.mem_nhds hc)).differentiableAt (by simp)
  exact (ho.comp v ((selectedNormalizedBlowdown_smooth d y x).differentiable (by simp) _)).fderivWithin
    ((𝓡∂ 4).uniqueDiffOn v hv.2)

/-- The canonical local orientation and original ambient orientation agree on the actual global mixed overlap. -/
theorem globalLocalToExterior_orientation_positive (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (a : globalExteriorOpen d) {v : E4}
    (hv : v ∈ globalLocalToExteriorDomain d y x a) :
    0 < orientationDensity (oldShellAmbientChartAt d a.val) (globalLocalToExteriorCoordinates d y x a v) *
      LinearMap.det (fderivWithin ℝ (globalLocalToExteriorCoordinates d y x a) (range (𝓡∂ 4)) v).toLinearMap := by
  obtain ⟨h0, hs, hc, he⟩ := globalLocalToExterior_actual_data d y x a hv
  rw [he, globalLocalToExterior_fderivWithin d y x a hv,
    ambient_weighted_coordinate_transition _ _ v
      ((selectedNormalizedBlowdown_smooth d y x).differentiable (by simp) _) hc]
  exact selectedNormalizedBlowdown_jacobian_pos d y x v h0 hs

end KnotHolonomy.Dots.Development.ImmersedCobordism

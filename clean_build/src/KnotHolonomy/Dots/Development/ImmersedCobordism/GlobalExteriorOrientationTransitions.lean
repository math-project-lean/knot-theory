import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalReverseMixedOrientation

/-! # Actual old-exterior orientation transitions, including both original boundary components -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

def globalExteriorToExteriorCoordinates (d : ImmersedDisk K) (a b : globalExteriorOpen d) (v : E4) : E4 :=
  (𝓡∂ 4) (((globalExteriorChart d a).symm.trans (globalExteriorChart d b)) ((𝓡∂ 4).symm v))

def globalExteriorToExteriorDomain (d : ImmersedDisk K) (a b : globalExteriorOpen d) : Set E4 :=
  (𝓡∂ 4).symm ⁻¹' ((globalExteriorChart d a).symm.trans (globalExteriorChart d b)).source ∩ range (𝓡∂ 4)

theorem globalExteriorToExterior_actual_data (d : ImmersedDisk K) (a b : globalExteriorOpen d)
    {v : E4} (hv : v ∈ globalExteriorToExteriorDomain d a b) :
    v ∈ actualHalfspaceTransitionDomain (oldShellAmbientChartAt d a.val) (oldShellAmbientChartAt d b.val) a.val b.val ∧
      globalExteriorToExteriorCoordinates d a b v =
        actualHalfspaceTransition (oldShellAmbientChartAt d a.val) (oldShellAmbientChartAt d b.val) a.val b.val v := by
  have hu : (𝓡∂ 4).symm v ∈ ((chartAt (EuclideanHalfSpace 4) a).symm.trans (chartAt (EuclideanHalfSpace 4) b)).source := by
    have h := hv.1
    change (𝓡∂ 4).symm v ∈ ((globalExteriorChart d a).symm.trans (globalExteriorChart d b)).source at h
    rwa [globalExterior_same_transition] at h
  let q := (chartAt (EuclideanHalfSpace 4) a).symm ((𝓡∂ 4).symm v)
  have hqval : q.val = (chartAt (EuclideanHalfSpace 4) a.val).symm ((𝓡∂ 4).symm v) :=
    open_halfspace_chart_inverse_val a ((𝓡∂ 4).symm v) hu.1
  have hqb : q ∈ (chartAt (EuclideanHalfSpace 4) b).source := hu.2
  rw [open_halfspace_chart_source] at hqb
  have htarget : (𝓡∂ 4).symm v ∈ (chartAt (EuclideanHalfSpace 4) a.val).target :=
    (chartAt (EuclideanHalfSpace 4) a.val).subtypeRestr_target_subset ⟨a⟩ hu.1
  constructor
  · refine ⟨⟨htarget, ?_⟩, hv.2⟩
    change (chartAt (EuclideanHalfSpace 4) a.val).symm ((𝓡∂ 4).symm v) ∈
      (chartAt (EuclideanHalfSpace 4) b.val).source
    rw [← hqval]
    exact hqb
  · change (𝓡∂ 4) (((globalExteriorChart d a).symm.trans (globalExteriorChart d b)) ((𝓡∂ 4).symm v)) = _
    rw [globalExterior_same_transition]
    change (𝓡∂ 4) (chartAt (EuclideanHalfSpace 4) b q) = _
    rw [open_halfspace_chart_apply b q, hqval]
    rfl

theorem globalExteriorToExterior_fderivWithin (d : ImmersedDisk K) (a b : globalExteriorOpen d)
    {v : E4} (hv : v ∈ globalExteriorToExteriorDomain d a b) :
    fderivWithin ℝ (globalExteriorToExteriorCoordinates d a b) (range (𝓡∂ 4)) v =
      fderivWithin ℝ (actualHalfspaceTransition (oldShellAmbientChartAt d a.val)
        (oldShellAmbientChartAt d b.val) a.val b.val) (range (𝓡∂ 4)) v := by
  have hn : globalExteriorToExteriorDomain d a b ∈ 𝓝[range (𝓡∂ 4)] v :=
    inter_mem (mem_nhdsWithin_of_mem_nhds
      ((((globalExteriorChart d a).symm.trans (globalExteriorChart d b)).open_source.preimage
        (𝓡∂ 4).continuous_symm).mem_nhds hv.1)) self_mem_nhdsWithin
  have heq : globalExteriorToExteriorCoordinates d a b =ᶠ[𝓝[range (𝓡∂ 4)] v]
      actualHalfspaceTransition (oldShellAmbientChartAt d a.val) (oldShellAmbientChartAt d b.val) a.val b.val := by
    filter_upwards [hn] with w hw
    exact (globalExteriorToExterior_actual_data d a b hw).2
  exact heq.fderivWithin_eq (globalExteriorToExterior_actual_data d a b hv).2

theorem globalExteriorToExterior_orientation_positive (d : ImmersedDisk K) (a b : globalExteriorOpen d)
    {v : E4} (hv : v ∈ globalExteriorToExteriorDomain d a b) :
    0 < orientationDensity (oldShellAmbientChartAt d a.val) v *
      orientationDensity (oldShellAmbientChartAt d b.val) (globalExteriorToExteriorCoordinates d a b v) *
      LinearMap.det (fderivWithin ℝ (globalExteriorToExteriorCoordinates d a b) (range (𝓡∂ 4)) v).toLinearMap := by
  rw [(globalExteriorToExterior_actual_data d a b hv).2, globalExteriorToExterior_fderivWithin d a b hv]
  exact actualHalfspaceTransition_orientation_positive _ _ _ _ (globalExteriorToExterior_actual_data d a b hv).1

end KnotHolonomy.Dots.Development.ImmersedCobordism

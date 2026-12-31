import KnotHolonomy.Dots.Development.ImmersedCobordism.SelectedComplexOrientationTransitions

/-! # Positive actual global transitions within each canonical local blow-up piece -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def selectedLocalTransitionAmbient (x z : LocalBlowup) (v : E4) : E4 :=
  selectedLocalChartShift z + complexFour (selectedComplexTransition x z
    (complexCoordinates (-selectedLocalChartShift x + v)))

def globalLocalToLocalCoordinates (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x z : globalLocalOpen d y) (v : E4) : E4 :=
  (𝓡∂ 4) (((globalLocalChart d y x).symm.trans (globalLocalChart d y z)) ((𝓡∂ 4).symm v))

def globalLocalToLocalDomain (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x z : globalLocalOpen d y) : Set E4 :=
  (𝓡∂ 4).symm ⁻¹' ((globalLocalChart d y x).symm.trans (globalLocalChart d y z)).source ∩ range (𝓡∂ 4)

/-- The actual global transition is the translated real conjugate of the actual complex transition. -/
theorem globalLocalToLocal_actual_data (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x z : globalLocalOpen d y) {v : E4} (hv : v ∈ globalLocalToLocalDomain d y x z) :
    complexCoordinates (-selectedLocalChartShift x.val + v) ∈ (selectedComplexTransition x.val z.val).source ∧
      globalLocalToLocalCoordinates d y x z v = selectedLocalTransitionAmbient x.val z.val v := by
  have hu : (𝓡∂ 4).symm v ∈ ((chartAt (EuclideanHalfSpace 4) x).symm.trans (chartAt (EuclideanHalfSpace 4) z)).source := by
    have h := hv.1
    change (𝓡∂ 4).symm v ∈ ((globalLocalChart d y x).symm.trans (globalLocalChart d y z)).source at h
    rwa [globalLocal_same_transition] at h
  let q := (chartAt (EuclideanHalfSpace 4) x).symm ((𝓡∂ 4).symm v)
  have hqval : q.val = (chartAt (ℂ × ℂ) x.val).symm
      (complexCoordinates (-selectedLocalChartShift x.val + v)) := by
    rw [open_halfspace_chart_inverse_val x ((𝓡∂ 4).symm v) hu.1]
    exact selectedLocalHalfspace_inverse x.val v hv.2
  have hqz : q ∈ (chartAt (EuclideanHalfSpace 4) z).source := hu.2
  rw [open_halfspace_chart_source] at hqz
  change q.val ∈ (localBlowupHalfspaceChart z.val).source at hqz
  constructor
  · refine ⟨?_, ?_⟩
    · change complexCoordinates (-selectedLocalChartShift x.val + v) ∈ (chartAt (ℂ × ℂ) x.val).target
      rw [selectedComplexChart_target_univ]
      exact mem_univ _
    · change (chartAt (ℂ × ℂ) x.val).symm (complexCoordinates (-selectedLocalChartShift x.val + v)) ∈
        (chartAt (ℂ × ℂ) z.val).source
      rw [← hqval]
      exact hqz.1.1
  · change (𝓡∂ 4) (((globalLocalChart d y x).symm.trans (globalLocalChart d y z)) ((𝓡∂ 4).symm v)) = _
    rw [globalLocal_same_transition]
    change (𝓡∂ 4) (chartAt (EuclideanHalfSpace 4) z q) = _
    rw [open_halfspace_chart_apply z q]
    change (𝓡∂ 4) (positiveHalfspaceChart (selectedLocalChartShift z.val) (localBlowupEuclideanChart z.val q.val)) = _
    rw [positiveHalfspaceChart_model_apply (selectedLocalChartShift z.val) (localBlowupEuclideanChart z.val q.val) hqz.2]
    change selectedLocalChartShift z.val + complexFour ((chartAt (ℂ × ℂ) z.val) q.val) = _
    rw [hqval]
    rfl

theorem selectedLocalTransitionAmbient_differentiableAt (x z : LocalBlowup) (v : E4)
    (hv : complexCoordinates (-selectedLocalChartShift x + v) ∈ (selectedComplexTransition x z).source) :
    DifferentiableAt ℝ (selectedLocalTransitionAmbient x z) v := by
  have hf := ((selectedComplexTransition_smooth x z).contDiffAt
    ((selectedComplexTransition x z).open_source.mem_nhds hv)).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ (fun w : E4 => -selectedLocalChartShift x + w) v :=
    (contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun w : E4 => -selectedLocalChartShift x + w)).differentiable (by simp) v
  exact (complexFour.differentiableAt.comp v (hf.comp v (complexCoordinates.differentiableAt.comp v ht))).const_add
    (selectedLocalChartShift z)

theorem globalLocalToLocal_fderivWithin (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x z : globalLocalOpen d y) {v : E4} (hv : v ∈ globalLocalToLocalDomain d y x z) :
    fderivWithin ℝ (globalLocalToLocalCoordinates d y x z) (range (𝓡∂ 4)) v =
      fderiv ℝ (selectedLocalTransitionAmbient x.val z.val) v := by
  have hn : globalLocalToLocalDomain d y x z ∈ 𝓝[range (𝓡∂ 4)] v :=
    inter_mem (mem_nhdsWithin_of_mem_nhds
      ((((globalLocalChart d y x).symm.trans (globalLocalChart d y z)).open_source.preimage
        (𝓡∂ 4).continuous_symm).mem_nhds hv.1)) self_mem_nhdsWithin
  have heq : globalLocalToLocalCoordinates d y x z =ᶠ[𝓝[range (𝓡∂ 4)] v]
      selectedLocalTransitionAmbient x.val z.val := by
    filter_upwards [hn] with w hw
    exact (globalLocalToLocal_actual_data d y x z hw).2
  rw [heq.fderivWithin_eq (globalLocalToLocal_actual_data d y x z hv).2]
  exact (selectedLocalTransitionAmbient_differentiableAt x.val z.val v
    (globalLocalToLocal_actual_data d y x z hv).1).fderivWithin ((𝓡∂ 4).uniqueDiffOn v hv.2)

/-- This includes overlaps on the exceptional sphere itself, where ambient blowdown is singular. -/
theorem globalLocalToLocal_jacobian_pos (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x z : globalLocalOpen d y) {v : E4} (hv : v ∈ globalLocalToLocalDomain d y x z) :
    0 < LinearMap.det (fderivWithin ℝ (globalLocalToLocalCoordinates d y x z) (range (𝓡∂ 4)) v).toLinearMap := by
  have hc := (globalLocalToLocal_actual_data d y x z hv).1
  have hf := ((selectedComplexTransition_smooth x.val z.val).contDiffAt
    ((selectedComplexTransition x.val z.val).open_source.mem_nhds hc)).differentiableAt (by simp)
  rw [globalLocalToLocal_fderivWithin d y x z hv]
  unfold selectedLocalTransitionAmbient
  rw [affine_complexFour_jacobian _ _ _ _ hf]
  exact selectedComplexTransition_jacobian_pos x.val z.val _ hc

end KnotHolonomy.Dots.Development.ImmersedCobordism

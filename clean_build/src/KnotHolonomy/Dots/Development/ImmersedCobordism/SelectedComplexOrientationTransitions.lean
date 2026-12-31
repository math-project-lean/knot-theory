import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalMixedOrientationCoordinates

/-! # Actual positive Jacobians of all selected canonical complex chart transitions -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem complex_chart_self_transition_jacobian (e : OpenPartialHomeomorph LocalBlowup (ℂ × ℂ))
    (v : ℂ × ℂ) (hv : v ∈ (e.symm.trans e).source) :
    LinearMap.det (fderiv ℝ (e.symm.trans e) v).toLinearMap = 1 := by
  have heq : (e.symm.trans e : (ℂ × ℂ) → (ℂ × ℂ)) =ᶠ[𝓝 v] id := by
    filter_upwards [(e.symm.trans e).open_source.mem_nhds hv] with w hw
    exact e.right_inv hw.1
  rw [heq.fderiv_eq, fderiv_id]
  exact LinearMap.det_id

theorem north_to_south_actual_jacobian_pos (v : ℂ × ℂ)
    (hv : v ∈ (northBlowupChart.symm.trans southBlowupChart).source) :
    0 < LinearMap.det (fderiv ℝ (northBlowupChart.symm.trans southBlowupChart) v).toLinearMap := by
  have hv0 : v.1 ≠ 0 := by simpa only [north_to_south_source, mem_ofPred_eq] using hv
  have heq : (northBlowupChart.symm.trans southBlowupChart : (ℂ × ℂ) → (ℂ × ℂ)) =ᶠ[𝓝 v] blowupChartSwitch := by
    filter_upwards [(northBlowupChart.symm.trans southBlowupChart).open_source.mem_nhds hv] with w hw
    exact north_to_south_formula w (by simpa only [north_to_south_source, mem_ofPred_eq] using hw)
  rw [heq.fderiv_eq]
  exact blowupChartSwitch_real_jacobian_pos v hv0

theorem south_to_north_actual_jacobian_pos (v : ℂ × ℂ)
    (hv : v ∈ (southBlowupChart.symm.trans northBlowupChart).source) :
    0 < LinearMap.det (fderiv ℝ (southBlowupChart.symm.trans northBlowupChart) v).toLinearMap := by
  have hv0 : v.1 ≠ 0 := by simpa only [south_to_north_source, mem_ofPred_eq] using hv
  have heq : (southBlowupChart.symm.trans northBlowupChart : (ℂ × ℂ) → (ℂ × ℂ)) =ᶠ[𝓝 v] blowupChartSwitch := by
    filter_upwards [(southBlowupChart.symm.trans northBlowupChart).open_source.mem_nhds hv] with w hw
    exact south_to_north_formula w (by simpa only [south_to_north_source, mem_ofPred_eq] using hw)
  rw [heq.fderiv_eq]
  exact blowupChartSwitch_real_jacobian_pos v hv0

def selectedComplexTransition (x z : LocalBlowup) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  (chartAt (ℂ × ℂ) x).symm.trans (chartAt (ℂ × ℂ) z)

theorem selectedComplexTransition_smooth (x z : LocalBlowup) :
    ContDiffOn ℝ ∞ (selectedComplexTransition x z) (selectedComplexTransition x z).source := by
  have hx := chart_mem_atlas (ℂ × ℂ) x
  have hz := chart_mem_atlas (ℂ × ℂ) z
  change chartAt (ℂ × ℂ) x ∈ ({northBlowupChart, southBlowupChart} : Set _) at hx
  change chartAt (ℂ × ℂ) z ∈ ({northBlowupChart, southBlowupChart} : Set _) at hz
  simp only [mem_insert_iff, mem_singleton_iff] at hx hz
  unfold selectedComplexTransition
  rcases hx with hx | hx <;> rcases hz with hz | hz <;> rw [hx, hz]
  · exact blowup_self_transition_smooth _
  · exact north_to_south_smooth
  · exact south_to_north_smooth
  · exact blowup_self_transition_smooth _

theorem selectedComplexTransition_jacobian_pos (x z : LocalBlowup) (v : ℂ × ℂ)
    (hv : v ∈ (selectedComplexTransition x z).source) :
    0 < LinearMap.det (fderiv ℝ (selectedComplexTransition x z) v).toLinearMap := by
  have hx := chart_mem_atlas (ℂ × ℂ) x
  have hz := chart_mem_atlas (ℂ × ℂ) z
  change chartAt (ℂ × ℂ) x ∈ ({northBlowupChart, southBlowupChart} : Set _) at hx
  change chartAt (ℂ × ℂ) z ∈ ({northBlowupChart, southBlowupChart} : Set _) at hz
  simp only [mem_insert_iff, mem_singleton_iff] at hx hz
  unfold selectedComplexTransition at hv ⊢
  rcases hx with hx | hx <;> rcases hz with hz | hz <;> rw [hx, hz] at hv ⊢
  · rw [complex_chart_self_transition_jacobian _ v hv]; exact zero_lt_one
  · exact north_to_south_actual_jacobian_pos v hv
  · exact south_to_north_actual_jacobian_pos v hv
  · rw [complex_chart_self_transition_jacobian _ v hv]; exact zero_lt_one

theorem selectedComplexChart_target_univ (x : LocalBlowup) : (chartAt (ℂ × ℂ) x).target = univ := by
  change (if blowupHeight x.val.2 ≠ -1 then northBlowupChart else southBlowupChart).target = univ
  split_ifs <;> rfl

theorem selectedLocalHalfspace_inverse (x : LocalBlowup) (v : E4) (hv : v ∈ range (𝓡∂ 4)) :
    (localBlowupHalfspaceChart x).symm ((𝓡∂ 4).symm v) =
      (chartAt (ℂ × ℂ) x).symm (complexCoordinates (-selectedLocalChartShift x + v)) := by
  change (chartAt (ℂ × ℂ) x).symm
    (complexCoordinates (-selectedLocalChartShift x + (𝓡∂ 4) ((𝓡∂ 4).symm v))) = _
  rw [(𝓡∂ 4).right_inv hv]

/-- Actual affine model adapters contribute determinant one on either side of the complex transition. -/
theorem affine_complexFour_jacobian (f : (ℂ × ℂ) → (ℂ × ℂ)) (a b v : E4)
    (hf : DifferentiableAt ℝ f (complexCoordinates (a + v))) :
    LinearMap.det (fderiv ℝ (fun w : E4 => b + complexFour (f (complexCoordinates (a + w)))) v).toLinearMap =
      LinearMap.det (fderiv ℝ f (complexCoordinates (a + v))).toLinearMap := by
  have h := (complexFour.hasFDerivAt.comp v (hf.hasFDerivAt.comp v
    (complexCoordinates.hasFDerivAt.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).const_add a)))).const_add b
  change HasFDerivAt (fun w : E4 => b + complexFour (f (complexCoordinates (a + w)))) _ v at h
  simp only [ContinuousLinearMap.comp_id] at h
  rw [h.fderiv]
  change LinearMap.det (complexFour.toLinearEquiv.toLinearMap ∘ₗ
    (fderiv ℝ f (complexCoordinates (a + v))).toLinearMap ∘ₗ complexFour.toLinearEquiv.symm.toLinearMap) = _
  exact LinearMap.det_conj _ _

end KnotHolonomy.Dots.Development.ImmersedCobordism

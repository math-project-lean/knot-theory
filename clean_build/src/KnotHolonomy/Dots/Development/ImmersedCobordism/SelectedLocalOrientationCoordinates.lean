import KnotHolonomy.Dots.Development.ImmersedCobordism.ActualHalfspaceOrientationTransition

/-! # Literal real blowdown coordinates of the selected actual local half-space charts -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def selectedLocalChartShift (x : LocalBlowup) : E4 :=
  interiorChartShift (localBlowupEuclideanChart x x)

def selectedLocalPhysicalBlowdown (x : LocalBlowup) (v : E4) : E4 :=
  realBlowdown ((chartAt (ℂ × ℂ) x).symm (complexCoordinates (-selectedLocalChartShift x + v)))

theorem selectedLocalPhysicalBlowdown_north (x : LocalBlowup)
    (hx : blowupHeight x.val.2 ≠ -1) (v : E4) :
    selectedLocalPhysicalBlowdown x v = northPhysicalBlowdown (-selectedLocalChartShift x + v) := by
  change realBlowdown ((if blowupHeight x.val.2 ≠ -1 then northBlowupChart else southBlowupChart).symm
    (complexCoordinates (-selectedLocalChartShift x + v))) = _
  rw [ite_eq_left hx]
  rfl

theorem selectedLocalPhysicalBlowdown_south (x : LocalBlowup)
    (hx : ¬ blowupHeight x.val.2 ≠ -1) (v : E4) :
    selectedLocalPhysicalBlowdown x v = southPhysicalBlowdown (-selectedLocalChartShift x + v) := by
  change realBlowdown ((if blowupHeight x.val.2 ≠ -1 then northBlowupChart else southBlowupChart).symm
    (complexCoordinates (-selectedLocalChartShift x + v))) = _
  rw [ite_eq_right hx]
  rfl

theorem selectedLocalPhysicalBlowdown_smooth (x : LocalBlowup) :
    ContDiff ℝ ∞ (selectedLocalPhysicalBlowdown x) := by
  by_cases hx : blowupHeight x.val.2 ≠ -1
  · rw [funext (selectedLocalPhysicalBlowdown_north x hx)]
    exact northPhysicalBlowdown_smooth.comp (contDiff_const.add contDiff_id)
  · rw [funext (selectedLocalPhysicalBlowdown_south x hx)]
    exact southPhysicalBlowdown_smooth.comp (contDiff_const.add contDiff_id)

/-- Precomposing with a literal translation changes no determinant factor. -/
theorem translated_real_jacobian (f : E4 → E4) (a v : E4) (hf : DifferentiableAt ℝ f (a + v)) :
    LinearMap.det (fderiv ℝ (fun w => f (a + w)) v).toLinearMap =
      LinearMap.det (fderiv ℝ f (a + v)).toLinearMap := by
  have h := hf.hasFDerivAt.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).const_add a)
  change HasFDerivAt (fun w => f (a + w)) _ v at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_id]

theorem selectedLocalPhysicalBlowdown_jacobian (x : LocalBlowup) (v : E4) :
    LinearMap.det (fderiv ℝ (selectedLocalPhysicalBlowdown x) v).toLinearMap =
      Complex.normSq (complexCoordinates (-selectedLocalChartShift x + v)).2 := by
  by_cases hx : blowupHeight x.val.2 ≠ -1
  · rw [funext (selectedLocalPhysicalBlowdown_north x hx), translated_real_jacobian _ _ _
      (northPhysicalBlowdown_smooth.differentiable (by simp) _), northPhysicalBlowdown_jacobian]
  · rw [funext (selectedLocalPhysicalBlowdown_south x hx), translated_real_jacobian _ _ _
      (southPhysicalBlowdown_smooth.differentiable (by simp) _), southPhysicalBlowdown_jacobian]

theorem northPhysicalBlowdown_eq_zero_iff (v : E4) :
    northPhysicalBlowdown v = 0 ↔ (complexCoordinates v).2 = 0 := by
  rw [northPhysicalBlowdown_formula, complexFour.map_eq_zero_iff]
  simp [northCanonicalBlowdown, Prod.ext_iff]
  tauto

theorem southPhysicalBlowdown_eq_zero_iff (v : E4) :
    southPhysicalBlowdown v = 0 ↔ (complexCoordinates v).2 = 0 := by
  rw [southPhysicalBlowdown_formula, complexFour.map_eq_zero_iff]
  simp [southCanonicalBlowdown, Prod.ext_iff]
  tauto

theorem selectedLocalPhysicalBlowdown_eq_zero_iff (x : LocalBlowup) (v : E4) :
    selectedLocalPhysicalBlowdown x v = 0 ↔
      (complexCoordinates (-selectedLocalChartShift x + v)).2 = 0 := by
  by_cases hx : blowupHeight x.val.2 ≠ -1
  · rw [selectedLocalPhysicalBlowdown_north x hx, northPhysicalBlowdown_eq_zero_iff]
  · rw [selectedLocalPhysicalBlowdown_south x hx, southPhysicalBlowdown_eq_zero_iff]

/-- This formula uses the actual inverse half-space chart, not an invented Euclidean parameter. -/
theorem selectedLocalPhysicalBlowdown_actual_inverse (x : LocalBlowup) (v : E4)
    (hv : v ∈ range (𝓡∂ 4)) :
    realBlowdown ((localBlowupHalfspaceChart x).symm ((𝓡∂ 4).symm v)) =
      selectedLocalPhysicalBlowdown x v := by
  change realBlowdown ((chartAt (ℂ × ℂ) x).symm
    (complexCoordinates (-selectedLocalChartShift x + (𝓡∂ 4) ((𝓡∂ 4).symm v)))) = _
  rw [(𝓡∂ 4).right_inv hv]
  rfl

/-- The same exact physical formula after restricting to an actual local gluing piece. -/
theorem selectedLocalPhysicalBlowdown_actual_piece (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (v : E4)
    (ht : (𝓡∂ 4).symm v ∈ (chartAt (EuclideanHalfSpace 4) x).target) (hv : v ∈ range (𝓡∂ 4)) :
    realBlowdown (((chartAt (EuclideanHalfSpace 4) x).symm ((𝓡∂ 4).symm v)).val) =
      selectedLocalPhysicalBlowdown x.val v := by
  rw [open_halfspace_chart_inverse_val x ((𝓡∂ 4).symm v) ht]
  exact selectedLocalPhysicalBlowdown_actual_inverse x.val v hv

end KnotHolonomy.Dots.Development.ImmersedCobordism

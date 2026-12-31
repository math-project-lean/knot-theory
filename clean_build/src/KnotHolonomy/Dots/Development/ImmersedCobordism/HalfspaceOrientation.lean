import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceInclusion

/-!
# Orientation induced by the actual ambient inclusion

The local top-degree coefficients below are actual inverse-chart Jacobians.
They are continuous and nowhere zero, and obey the exact determinant transition
law. Thus the ambient orientation is transported coherently through the constructed
atlas; no compatibility or orientation sign is assumed as a field.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
variable {n : ℕ} [NeZero n] {S : Set (EN n)}

/-- Coefficient of the standard ambient volume form in the actual local domain coordinates. -/
def orientationDensity (c : AmbientHalfspaceChart S) (y : EN n) : ℝ :=
  LinearMap.det (fderiv ℝ c.ambient.symm y).toLinearMap

/-- The actual inverse-chart derivative really is inverse to the forward derivative. -/
theorem inverse_derivative_identity (c : AmbientHalfspaceChart S) {y : EN n}
    (hy : y ∈ c.ambient.target) :
    (fderiv ℝ c.ambient (c.ambient.symm y)).comp (fderiv ℝ c.ambient.symm y) =
      ContinuousLinearMap.id ℝ (EN n) := by
  have hF := (c.smooth.contDiffAt (c.ambient.open_source.mem_nhds (c.ambient.map_target hy))).differentiableAt (by simp)
  have hG := (c.smooth_symm.contDiffAt (c.ambient.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hEq : (c.ambient ∘ c.ambient.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [c.ambient.open_target.mem_nhds hy] with z hz
    exact c.ambient.right_inv hz
  have h := hEq.fderiv_eq (𝕜 := ℝ)
  rwa [fderiv_comp y hF hG, fderiv_id] at h

theorem orientationDensity_ne_zero (c : AmbientHalfspaceChart S) {y : EN n}
    (hy : y ∈ c.ambient.target) : orientationDensity c y ≠ 0 := by
  have h := congrArg (fun L : EN n →L[ℝ] EN n => LinearMap.det L.toLinearMap)
    (inverse_derivative_identity c hy)
  have hid : LinearMap.det (fderiv ℝ c.ambient (c.ambient.symm y)).toLinearMap * orientationDensity c y = 1 := by
    have hid0 : LinearMap.det (ContinuousLinearMap.id ℝ (EN n)).toLinearMap = 1 := LinearMap.det_id
    simpa only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      hid0, orientationDensity] using h
  intro hz
  rw [hz, mul_zero] at hid
  exact zero_ne_one hid

theorem orientationDensity_continuousOn (c : AmbientHalfspaceChart S) :
    ContinuousOn (orientationDensity c) c.ambient.target :=
  ContinuousLinearMap.continuous_det.comp_continuousOn
    (c.smooth_symm.continuousOn_fderiv_of_isOpen c.ambient.open_target (by simp))

/-- Exact transition law for the actual local top-form coefficients. This includes
negative chart-coordinate choices; the represented ambient orientation is unchanged. -/
theorem orientationDensity_transition (c d : AmbientHalfspaceChart S) {y : EN n}
    (hy : y ∈ c.ambient.target) (hxy : c.ambient.symm y ∈ d.ambient.source) :
    orientationDensity c y = orientationDensity d (d.ambient (c.ambient.symm y)) *
      LinearMap.det (fderiv ℝ (d.ambient ∘ c.ambient.symm) y).toLinearMap := by
  have hc := c.smooth_symm.contDiffAt (c.ambient.open_target.mem_nhds hy)
  have hd := d.smooth.contDiffAt (d.ambient.open_source.mem_nhds hxy)
  have hdi := d.smooth_symm.contDiffAt (d.ambient.open_target.mem_nhds (d.ambient.map_source hxy))
  have hEq : (d.ambient.symm ∘ (d.ambient ∘ c.ambient.symm)) =ᶠ[𝓝 y] c.ambient.symm := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (d.ambient.open_source.mem_nhds hxy)] with z hz
    exact d.ambient.left_inv hz
  have h := hEq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y (hdi.differentiableAt (by simp)) ((hd.comp y hc).differentiableAt (by simp))] at h
  have hdet := congrArg (fun L : EN n →L[ℝ] EN n => LinearMap.det L.toLinearMap) h
  simpa only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    orientationDensity, Function.comp_apply] using hdet.symm


/-- The actual subtype inclusion written in a restricted extended chart. -/
def coordinateInclusion (c : AmbientHalfspaceChart S) (x₀ : S) (y : EN n) : EN n :=
  ((c.chart x₀).extend (𝓡∂ n)).symm y

/-- On the genuine half-space chart target the inclusion has the actual smooth ambient inverse formula. -/
theorem coordinateInclusion_eq (c : AmbientHalfspaceChart S) (x₀ : S) {y : EN n}
    (hy : y ∈ ((c.chart x₀).extend (𝓡∂ n)).target) :
    coordinateInclusion c x₀ y = c.ambient.symm y := by
  have hy' : (𝓡∂ n).symm y ∈ (c.chart x₀).target ∧ y ∈ range (𝓡∂ n) := by
    rwa [OpenPartialHomeomorph.extend_target] at hy
  have hcoord : ((𝓡∂ n).symm y).val = y := (𝓡∂ n).right_inv hy'.2
  have hInv : ((c.chart x₀).symm ((𝓡∂ n).symm y) : EN n) = c.ambient.symm ((𝓡∂ n).symm y).val :=
    halfspaceChart_symm_val x₀ c.ambient c.cut hy'.1
  change ((c.chart x₀).symm ((𝓡∂ n).symm y) : EN n) = c.ambient.symm y
  rw [hInv, hcoord]

/-- The inverse-coordinate Jacobian is also the actual within-derivative of the
inclusion at boundary points; no nonexistent two-sided derivative of the clamp is used. -/
theorem coordinateInclusion_fderivWithin (c : AmbientHalfspaceChart S) (x₀ : S) {y : EN n}
    (hy : y ∈ ((c.chart x₀).extend (𝓡∂ n)).target) :
    fderivWithin ℝ (coordinateInclusion c x₀) (range (𝓡∂ n)) y = fderiv ℝ c.ambient.symm y := by
  have hy' : (𝓡∂ n).symm y ∈ (c.chart x₀).target ∧ y ∈ range (𝓡∂ n) := by
    rwa [OpenPartialHomeomorph.extend_target] at hy
  have htarget : y ∈ c.ambient.target := by
    have h : ((𝓡∂ n).symm y).val ∈ c.ambient.target := hy'.1
    rwa [show ((𝓡∂ n).symm y).val = y from (𝓡∂ n).right_inv hy'.2] at h
  have hD : ((c.chart x₀).extend (𝓡∂ n)).target ∈ 𝓝[range (𝓡∂ n)] y := by
    rw [OpenPartialHomeomorph.extend_target]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds
      (((c.chart x₀).open_target.preimage (𝓡∂ n).continuous_symm).mem_nhds hy'.1)) self_mem_nhdsWithin
  have hEq : coordinateInclusion c x₀ =ᶠ[𝓝[range (𝓡∂ n)] y] c.ambient.symm := by
    filter_upwards [hD] with z hz
    exact coordinateInclusion_eq c x₀ hz
  rw [hEq.fderivWithin_eq (coordinateInclusion_eq c x₀ hy)]
  exact ((c.smooth_symm.contDiffAt (c.ambient.open_target.mem_nhds htarget)).differentiableAt
    (by simp)).fderivWithin ((𝓡∂ n).uniqueDiffOn y hy'.2)

/-- The coherent nonzero orientation coefficient is the determinant of the literal
inclusion's actual half-space differential in this chart. -/
theorem orientationDensity_eq_coordinateInclusion (c : AmbientHalfspaceChart S) (x₀ : S) {y : EN n}
    (hy : y ∈ ((c.chart x₀).extend (𝓡∂ n)).target) :
    orientationDensity c y =
      LinearMap.det (fderivWithin ℝ (coordinateInclusion c x₀) (range (𝓡∂ n)) y).toLinearMap := by
  rw [coordinateInclusion_fderivWithin c x₀ hy]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas

import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCanonicalDensity

/-! # Actual signed-normalized attachment Jacobians and old-chart orientation comparison -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

def northNormalizedCanonicalBlowdown {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : E4 → E4 := normalizedSiteChart s ∘ northPhysicalBlowdown

def southNormalizedCanonicalBlowdown {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : E4 → E4 := normalizedSiteChart s ∘ southPhysicalBlowdown

theorem northNormalizedCanonicalBlowdown_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : ContDiff ℝ ∞ (northNormalizedCanonicalBlowdown s) :=
  (normalizedSiteChart_smooth s).comp northPhysicalBlowdown_smooth

theorem southNormalizedCanonicalBlowdown_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : ContDiff ℝ ∞ (southNormalizedCanonicalBlowdown s) :=
  (normalizedSiteChart_smooth s).comp southPhysicalBlowdown_smooth

theorem northNormalizedCanonicalBlowdown_jacobian {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) :
    LinearMap.det (fderiv ℝ (northNormalizedCanonicalBlowdown s) v).toLinearMap =
      LinearMap.det (fderiv ℝ (normalizedSiteChart s) (northPhysicalBlowdown v)).toLinearMap *
        Complex.normSq (complexCoordinates v).2 := by
  change LinearMap.det (fderiv ℝ (normalizedSiteChart s ∘ northPhysicalBlowdown) v).toLinearMap = _
  rw [fderiv_comp v ((normalizedSiteChart_smooth s).differentiable (by simp) _)
    (northPhysicalBlowdown_smooth.differentiable (by simp) _), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, northPhysicalBlowdown_jacobian]

theorem southNormalizedCanonicalBlowdown_jacobian {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) :
    LinearMap.det (fderiv ℝ (southNormalizedCanonicalBlowdown s) v).toLinearMap =
      LinearMap.det (fderiv ℝ (normalizedSiteChart s) (southPhysicalBlowdown v)).toLinearMap *
        Complex.normSq (complexCoordinates v).2 := by
  change LinearMap.det (fderiv ℝ (normalizedSiteChart s ∘ southPhysicalBlowdown) v).toLinearMap = _
  rw [fderiv_comp v ((normalizedSiteChart_smooth s).differentiable (by simp) _)
    (southPhysicalBlowdown_smooth.differentiable (by simp) _), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, southPhysicalBlowdown_jacobian]

theorem northNormalizedCanonicalBlowdown_jacobian_pos {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) (hf : (complexCoordinates v).2 ≠ 0)
    (hv : northPhysicalBlowdown v ∈ (normalizedSiteChart s).source) :
    0 < LinearMap.det (fderiv ℝ (northNormalizedCanonicalBlowdown s) v).toLinearMap := by
  rw [northNormalizedCanonicalBlowdown_jacobian]
  exact mul_pos (normalizedSiteChart_jacobian_pos s _ hv) (Complex.normSq_pos.mpr hf)

theorem southNormalizedCanonicalBlowdown_jacobian_pos {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) (hf : (complexCoordinates v).2 ≠ 0)
    (hv : southPhysicalBlowdown v ∈ (normalizedSiteChart s).source) :
    0 < LinearMap.det (fderiv ℝ (southNormalizedCanonicalBlowdown s) v).toLinearMap := by
  rw [southNormalizedCanonicalBlowdown_jacobian]
  exact mul_pos (normalizedSiteChart_jacobian_pos s _ hv) (Complex.normSq_pos.mpr hf)

/-- Any actual old ambient cut chart has this exact inverse/forward orientation factor. -/
theorem ambient_orientationDensity_forward {S : Set E4} (c : AmbientHalfspaceChart S)
    (p : E4) (hp : p ∈ c.ambient.source) :
    orientationDensity c (c.ambient p) * LinearMap.det (fderiv ℝ c.ambient p).toLinearMap = 1 := by
  have h := congrArg (fun L : E4 →L[ℝ] E4 => LinearMap.det L.toLinearMap)
    (inverse_derivative_identity c (c.ambient.map_source hp))
  have hid : LinearMap.det (ContinuousLinearMap.id ℝ E4).toLinearMap = 1 := LinearMap.det_id
  have he : LinearMap.det (fderiv ℝ c.ambient p).toLinearMap * orientationDensity c (c.ambient p) = 1 := by
    simpa only [c.ambient.left_inv hp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      orientationDensity, hid] using h
  simpa only [mul_comm] using he

/-- The actual ambient orientation coefficient cancels the old chart's Jacobian exactly. -/
theorem ambient_weighted_coordinate_transition {S : Set E4} (c : AmbientHalfspaceChart S)
    (f : E4 → E4) (v : E4) (hf : DifferentiableAt ℝ f v) (hc : f v ∈ c.ambient.source) :
    orientationDensity c (c.ambient (f v)) * LinearMap.det (fderiv ℝ (c.ambient ∘ f) v).toLinearMap =
      LinearMap.det (fderiv ℝ f v).toLinearMap := by
  rw [fderiv_comp v ((c.smooth.contDiffAt (c.ambient.open_source.mem_nhds hc)).differentiableAt (by simp)) hf,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ← mul_assoc,
    ambient_orientationDensity_forward c (f v) hc, one_mul]

/-- Canonical north local coordinates agree positively with the original ambient orientation on every actual overlap. -/
theorem north_attachment_old_orientation_positive {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (c : AmbientHalfspaceChart (PuncturedSpace d)) (v : E4)
    (hf : (complexCoordinates v).2 ≠ 0) (hs : northPhysicalBlowdown v ∈ (normalizedSiteChart s).source)
    (hc : northNormalizedCanonicalBlowdown s v ∈ c.ambient.source) :
    0 < orientationDensity c (c.ambient (northNormalizedCanonicalBlowdown s v)) *
      LinearMap.det (fderiv ℝ (c.ambient ∘ northNormalizedCanonicalBlowdown s) v).toLinearMap := by
  rw [ambient_weighted_coordinate_transition c _ v
    ((northNormalizedCanonicalBlowdown_smooth s).differentiable (by simp) _) hc]
  exact northNormalizedCanonicalBlowdown_jacobian_pos s v hf hs

theorem south_attachment_old_orientation_positive {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (c : AmbientHalfspaceChart (PuncturedSpace d)) (v : E4)
    (hf : (complexCoordinates v).2 ≠ 0) (hs : southPhysicalBlowdown v ∈ (normalizedSiteChart s).source)
    (hc : southNormalizedCanonicalBlowdown s v ∈ c.ambient.source) :
    0 < orientationDensity c (c.ambient (southNormalizedCanonicalBlowdown s v)) *
      LinearMap.det (fderiv ℝ (c.ambient ∘ southNormalizedCanonicalBlowdown s) v).toLinearMap := by
  rw [ambient_weighted_coordinate_transition c _ v
    ((southNormalizedCanonicalBlowdown_smooth s).differentiable (by simp) _) hc]
  exact southNormalizedCanonicalBlowdown_jacobian_pos s v hf hs

end KnotHolonomy.Dots.Development.ImmersedCobordism

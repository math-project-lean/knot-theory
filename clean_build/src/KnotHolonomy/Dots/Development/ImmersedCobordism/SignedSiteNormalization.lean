import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedCoordinateReflection
import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointSiteCounts

/-! # Positive ambient charts with unchanged actual double-point signs

The branch selector is the original frozen negative image predicate. A negative
site is precomposed with exactly (z0,z1) ↦ (z0,conj z1). The original site,
source parameters, map and signed image counts are never replaced.
-/
noncomputable section
open Set Function Filter Manifold Classical
open scoped Topology ContDiff Manifold NNReal ComplexConjugate BigOperators
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Identity at positive sites, literal second-plane conjugation at negative sites. -/
def siteNormalizer {d : ImmersedDisk K} {y : ActualDoublePoint d} (_s : DoublePointSite d y) :
    E4 ≃L[ℝ] E4 := by
  classical
  exact if y.val ∈ negativeDoubleImages d.map then secondPlaneReflection else ContinuousLinearEquiv.refl ℝ E4

theorem siteNormalizer_of_negative {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (h : y.val ∈ negativeDoubleImages d.map) :
    siteNormalizer s = secondPlaneReflection := by simp [siteNormalizer, h]

theorem siteNormalizer_of_positive {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (h : y.val ∈ positiveDoubleImages d.map) :
    siteNormalizer s = ContinuousLinearEquiv.refl ℝ E4 := by
  have hn : y.val ∉ negativeDoubleImages d.map := fun hn =>
    Set.disjoint_left.mp (signedDoubleImages_disjoint d) h hn
  simp [siteNormalizer, hn]

@[simp] theorem siteNormalizer_involutive {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) : siteNormalizer s (siteNormalizer s v) = v := by
  classical
  by_cases h : y.val ∈ negativeDoubleImages d.map <;> simp [siteNormalizer, h]

@[simp] theorem siteNormalizer_norm {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) : ‖siteNormalizer s v‖ = ‖v‖ := by
  classical
  by_cases h : y.val ∈ negativeDoubleImages d.map <;> simp [siteNormalizer, h]

theorem siteNormalizer_symm_apply {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) : (siteNormalizer s).symm v = siteNormalizer s v := by
  apply (siteNormalizer s).injective
  simp

/-- This is an actual partial homeomorphism, composed with the original site chart. -/
def normalizedSiteChart {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : OpenPartialHomeomorph E4 E4 :=
  (siteNormalizer s).toHomeomorph.toOpenPartialHomeomorph.trans s.chart

@[simp] theorem normalizedSiteChart_apply {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) :
    normalizedSiteChart s v = s.chart (siteNormalizer s v) := rfl

@[simp] theorem normalizedSiteChart_symm_apply {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) :
    (normalizedSiteChart s).symm v = (siteNormalizer s).symm (s.chart.symm v) := rfl

theorem normalizedSiteChart_source {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    (normalizedSiteChart s).source = (siteNormalizer s) ⁻¹' s.chart.source := by
  ext v
  simp [normalizedSiteChart]

theorem normalizedSiteChart_target {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : (normalizedSiteChart s).target = s.chart.target := by
  ext v
  simp [normalizedSiteChart]

@[simp] theorem normalizedSiteChart_zero {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : normalizedSiteChart s 0 = y.val := by simp

theorem normalizedSiteChart_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : ContDiff ℝ ∞ (normalizedSiteChart s) :=
  s.smooth.comp (siteNormalizer s).contDiff

theorem normalizedSiteChart_inverse_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    ContDiffOn ℝ ∞ (normalizedSiteChart s).symm (normalizedSiteChart s).target := by
  rw [normalizedSiteChart_target]
  exact (siteNormalizer s).symm.contDiff.comp_contDiffOn s.smooth_symm

/-- Exact chain rule for the actual normalized chart, before any sign conclusion. -/
theorem normalizedSiteChart_jacobian {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) :
    LinearMap.det (fderiv ℝ (normalizedSiteChart s) v).toLinearMap =
      LinearMap.det (fderiv ℝ s.chart (siteNormalizer s v)).toLinearMap *
      LinearMap.det (siteNormalizer s).toLinearEquiv.toLinearMap := by
  have hf := (s.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp v
    (siteNormalizer s).toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt (normalizedSiteChart s) _ v at hf
  rw [hf.fderiv]
  exact LinearMap.det_comp _ _

/-- Both branches give a strictly positive ambient Jacobian on the actual source. -/
theorem normalizedSiteChart_jacobian_pos {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (v : E4) (hv : v ∈ (normalizedSiteChart s).source) :
    0 < LinearMap.det (fderiv ℝ (normalizedSiteChart s) v).toLinearMap := by
  classical
  rw [normalizedSiteChart_source] at hv
  rw [normalizedSiteChart_jacobian]
  by_cases hn : y.val ∈ negativeDoubleImages d.map
  · have hneg := ((s.orientation_sign (siteNormalizer s v) hv).2).mp hn
    rw [siteNormalizer_of_negative s hn, secondPlaneReflection_det]
    simpa [siteNormalizer_of_negative s hn] using neg_pos.mpr hneg
  · have hp : y.val ∈ positiveDoubleImages d.map := by
      have hh : y.val ∈ positiveDoubleImages d.map ∪ negativeDoubleImages d.map := by
        rw [signedDoubleImages_union]
        exact y.property
      exact hh.resolve_right hn
    have hpos := ((s.orientation_sign (siteNormalizer s v) hv).1).mp hp
    rw [siteNormalizer_of_positive s hp]
    change 0 < LinearMap.det (fderiv ℝ s.chart v).toLinearMap *
      LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4)
    rw [LinearMap.det_id, mul_one]
    simpa [siteNormalizer_of_positive s hp] using hpos

/-- The physical coordinate ball image is identical to the original signed site. -/
theorem normalizedSiteChart_image_closedBall {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (r : ℝ) :
    normalizedSiteChart s '' Metric.closedBall (0 : E4) r =
      s.chart '' Metric.closedBall (0 : E4) r := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨siteNormalizer s v, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  · rintro ⟨v, hv, rfl⟩
    refine ⟨siteNormalizer s v, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hv
    · simp

theorem normalizedSiteChart_closedBall_source {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    Metric.closedBall (0 : E4) s.radius ⊆ (normalizedSiteChart s).source := by
  intro v hv
  rw [normalizedSiteChart_source]
  apply s.closedBall_source
  simpa [Metric.mem_closedBall, dist_zero_right] using hv

/-- Normalization changes coordinates but not the actual open site image. -/
theorem normalizedSiteChart_coordinateBall {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (r : ℝ) :
    coordinateBall (normalizedSiteChart s) r = coordinateBall s.chart r := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨siteNormalizer s v, ?_, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right] using hv
  · rintro ⟨v, hv, rfl⟩
    refine ⟨siteNormalizer s v, ?_, ?_⟩
    · simpa [Metric.mem_ball, dist_zero_right] using hv
    · simp

theorem normalizedSiteChart_coordinateSphere {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (r : ℝ) :
    coordinateSphere (normalizedSiteChart s) r = coordinateSphere s.chart r := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨siteNormalizer s v, ?_, rfl⟩
    simpa [Metric.mem_sphere, dist_zero_right] using hv
  · rintro ⟨v, hv, rfl⟩
    refine ⟨siteNormalizer s v, ?_, ?_⟩
    · simpa [Metric.mem_sphere, dist_zero_right] using hv
    · simp

/-- The original positive-image count is retained despite positive normalized charts. -/
theorem normalizedSiteChart_original_positive_ncard {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    (positiveDoubleImages d.map ∩ coordinateBall (normalizedSiteChart s) s.radius).ncard =
      if y.val ∈ positiveDoubleImages d.map then 1 else 0 := by
  classical
  rw [normalizedSiteChart_coordinateBall]
  change (positiveDoubleImages d.map ∩ s.ambientOpen).ncard = _
  rw [s.local_positive_ncard]
  simp only [(s.orientation_sign 0 s.zero_mem).1]

/-- The original negative-image count is retained; the normalization never relabels the image. -/
theorem normalizedSiteChart_original_negative_ncard {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    (negativeDoubleImages d.map ∩ coordinateBall (normalizedSiteChart s) s.radius).ncard =
      if y.val ∈ negativeDoubleImages d.map then 1 else 0 := by
  classical
  rw [normalizedSiteChart_coordinateBall]
  change (negativeDoubleImages d.map ∩ s.ambientOpen).ncard = _
  rw [s.local_negative_ncard]
  simp only [(s.orientation_sign 0 s.zero_mem).2]

/-- The frozen total image count is unchanged when using the normalized actual sites. -/
theorem totalDoublePointCount_eq_sum_normalized_sites (d : ImmersedDisk K) :
    totalDoublePointCount d = ∑ y : ActualDoublePoint d,
      (doubleImages d.map ∩ coordinateBall
        (normalizedSiteChart (disjointDoublePointSites d y)) (disjointDoublePointSites d y).radius).ncard := by
  simp_rw [normalizedSiteChart_coordinateBall]
  exact totalDoublePointCount_eq_sum_sites d

/-- Positive counts still use the original frozen image predicate, not the now-positive chart sign. -/
theorem positiveDoublePointCount_eq_sum_normalized_sites (d : ImmersedDisk K) :
    positiveDoublePointCount d = ∑ y : ActualDoublePoint d,
      (positiveDoubleImages d.map ∩ coordinateBall
        (normalizedSiteChart (disjointDoublePointSites d y)) (disjointDoublePointSites d y).radius).ncard := by
  simp_rw [normalizedSiteChart_coordinateBall]
  exact positiveDoublePointCount_eq_sum_sites d

theorem negativeDoublePointCount_eq_sum_normalized_sites (d : ImmersedDisk K) :
    negativeDoublePointCount d = ∑ y : ActualDoublePoint d,
      (negativeDoubleImages d.map ∩ coordinateBall
        (normalizedSiteChart (disjointDoublePointSites d y)) (disjointDoublePointSites d y).radius).ncard := by
  simp_rw [normalizedSiteChart_coordinateBall]
  exact negativeDoublePointCount_eq_sum_sites d

end KnotHolonomy.Dots.Development.ImmersedCobordism

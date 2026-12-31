import KnotHolonomy.Dots.Development.ImmersedCobordism.CoordinateBall

/-! # Actual homeomorphic and smooth parametrization of the new ambient boundary sphere -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
abbrev UnitS3 := KnotHolonomy.Unknotting.SphereChart.S3
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Positive radial scaling between the actual round unit sphere and radius-r sphere. -/
def radiusSphereHomeomorph {r : ℝ} (hr : 0 < r) : UnitS3 ≃ₜ Metric.sphere (0 : E4) r where
  toFun s := ⟨r • (s : E4), by
    simp [norm_smul, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp s.property]⟩
  invFun s := ⟨r⁻¹ • (s : E4), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp s.property, inv_mul_cancel₀ hr.ne']⟩
  left_inv s := by
    apply Subtype.ext
    simp [smul_smul, hr.ne']
  right_inv s := by
    apply Subtype.ext
    simp [smul_smul, hr.ne']
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val : Continuous (fun s : UnitS3 => (s : E4))).const_smul r
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val : Continuous (fun s : Metric.sphere (0 : E4) r => (s : E4))).const_smul r⁻¹

/-- The new ambient boundary is homeomorphic to the actual standard unit S³.
This uses the actual local inverse and the proved radius inclusion, not a sphere certificate. -/
def coordinateSphereHomeomorph (e : OpenPartialHomeomorph E4 E4) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) : UnitS3 ≃ₜ coordinateSphere e r :=
  (radiusSphereHomeomorph hr).trans
    (e.homeomorphOfImageSubsetSource (Metric.sphere_subset_closedBall.trans hsub) rfl)

@[simp] theorem coordinateSphereHomeomorph_apply (e : OpenPartialHomeomorph E4 E4)
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) (s : UnitS3) :
    (coordinateSphereHomeomorph e hr hsub s : E4) = e (r • (s : E4)) := rfl

@[simp] theorem coordinateSphereHomeomorph_symm_apply (e : OpenPartialHomeomorph E4 E4)
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (y : coordinateSphere e r) :
    ((coordinateSphereHomeomorph e hr hsub).symm y : E4) = r⁻¹ • e.symm y := rfl

/-- The actual ambient realization of the boundary parametrization. -/
def coordinateSphereParameter (e : OpenPartialHomeomorph E4 E4) (r : ℝ) (s : UnitS3) : E4 :=
  e (r • (s : E4))

theorem coordinateSphereParameter_smooth (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (r : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (coordinateSphereParameter e r) := by
  have hs : ContDiff ℝ ∞ (fun v : E4 => r • v) := contDiff_id.const_smul r
  exact he.contMDiff.comp (hs.contMDiff.comp (contMDiff_coe_sphere (m := ∞)))

theorem coordinateSphereParameter_isEmbedding (e : OpenPartialHomeomorph E4 E4)
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) :
    Topology.IsEmbedding (coordinateSphereParameter e r) :=
  Topology.IsEmbedding.subtypeVal.comp (coordinateSphereHomeomorph e hr hsub).isEmbedding

/-- The standard unknot maps exactly to the actual disk's inner end. -/
theorem coordinateSphereParameter_unknot (d : ImmersedDisk K) {p : E2}
    (e : OpenPartialHomeomorph E4 E4)
    (hplane : ∀ u, e (sourcePlane u) = d.map (p + u)) (r : ℝ) (z : Circle) :
    coordinateSphereParameter e r (unknotRepresentative z) = innerEnd d p r z := by
  change e (r • ambientKnot unknotRepresentative z) = _
  rw [← sourcePlane_circlePoint, ← map_smul, hplane]
  rfl


/-- The parametrization's range is exactly the actual coordinate sphere. -/
theorem range_coordinateSphereParameter (e : OpenPartialHomeomorph E4 E4)
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) :
    range (coordinateSphereParameter e r) = coordinateSphere e r := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact (coordinateSphereHomeomorph e hr hsub s).property
  · intro hy
    refine ⟨(coordinateSphereHomeomorph e hr hsub).symm ⟨y, hy⟩, ?_⟩
    exact congrArg Subtype.val ((coordinateSphereHomeomorph e hr hsub).apply_symm_apply ⟨y, hy⟩)

/-- Inverse normalization extends smoothly to the whole actual open chart target. -/
theorem coordinateNormalization_smoothOn (e : OpenPartialHomeomorph E4 E4)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (r : ℝ) :
    ContDiffOn ℝ ∞ (fun y => r⁻¹ • e.symm y) e.target := hi.const_smul r⁻¹

/-- Exact inverse normalization on the whole parametrized ambient sphere. -/
theorem coordinateSphereParameter_normalizes (e : OpenPartialHomeomorph E4 E4)
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) (s : UnitS3) :
    r⁻¹ • e.symm (coordinateSphereParameter e r s) = (s : E4) := by
  have hs : r • (s : E4) ∈ e.source := by
    apply hsub
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp s.property]
  rw [coordinateSphereParameter, e.left_inv hs, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

end KnotHolonomy.Dots.Development.ImmersedCobordism

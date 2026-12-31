import KnotHolonomy.Geometry.RadialDiskReparametrization
import KnotHolonomy.Geometry.StandardDiskImmersion
import KnotHolonomy.Family.StandardUnknotDisk
import Mathlib.Topology.Order.Compact

/-!
# Actual positive radial disk filling

An actual smooth positive circle radius has a genuine compact minimum. The
literal norm-squared cutoff gives a globally smooth radial source map, with an
actual linear origin germ, positive actual Jacobian, proved bijectivity and a
proved smooth inverse. Its actual standard-disk image is the literal radius
region. No star-shapedness or desired lens filling is an input.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Geometry.PositiveRadialDiskFilling
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.CollaredCrossingAttachment
open KnotHolonomy.Geometry.RadialDiskReparametrization
open KnotHolonomy.Geometry.StandardDiskManifold
open KnotHolonomy.Geometry.StandardDiskAmbientSmooth
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- The requested explicit scalar norm-squared transition. -/
def eta (t : ℝ) : ℝ := Real.smoothTransition (2*(t-1/4))

theorem eta_smooth : ContDiff ℝ ∞ eta := by unfold eta; fun_prop

theorem eta_monotone : Monotone eta := by
  intro x y hxy
  exact Real.smoothTransition.monotone (by linarith)

theorem eta_mem_Icc (t : ℝ) : eta t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem eta_zero {t : ℝ} (ht : t≤1/4) : eta t=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem eta_one {t : ℝ} (ht : 3/4≤t) : eta t=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem eta_deriv_nonneg (t : ℝ) : 0≤deriv eta t := eta_monotone.deriv_nonneg

/-- The actual smooth ray cutoff, evaluated at the square of the source radius. -/
def radialCutoff (r : ℝ) : ℝ := eta (r^2)

theorem radialCutoff_smooth : ContDiff ℝ ∞ radialCutoff := eta_smooth.comp (contDiff_id.pow 2)

theorem radialCutoff_mem_Icc (t : ℝ) : radialCutoff t∈Icc (0:ℝ) 1 := eta_mem_Icc (t^2)

theorem radialCutoff_zero {t : ℝ} (ht0 : 0≤t) (ht : t≤1/2) : radialCutoff t=0 :=
  eta_zero (by nlinarith)

theorem radialCutoff_one {t : ℝ} (ht : 1≤t) : radialCutoff t=1 := eta_one (by nlinarith)

theorem radialCutoff_hasDerivAt (t : ℝ) :
    HasDerivAt radialCutoff (deriv eta (t^2)*(2*t)) t := by
  have hSquare : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    convert! (hasDerivAt_id t).pow 2 using 1; simp
  exact (eta_smooth.differentiable (by simp) (t^2)).hasDerivAt.comp t hSquare

theorem radialCutoff_deriv_nonneg (t : ℝ) (ht : 0≤t) : 0≤deriv radialCutoff t := by
  rw [(radialCutoff_hasDerivAt t).deriv]
  exact mul_nonneg (eta_deriv_nonneg _) (mul_nonneg (by norm_num) ht)

/-- The literal scalar weight; algebraically (1-cutoff)*a+cutoff*ρ(direction). -/
def radialWeight (ρ : Circle → ℝ) (a : ℝ) (p : E2) : ℝ :=
  a + (ρ (polarCircle p) - a) * radialCutoff ‖p‖

/-- The actual globally defined source map. -/
def radialMap (ρ : Circle → ℝ) (a : ℝ) (p : E2) : E2 := radialWeight ρ a p • p

theorem radialWeight_eq_literal (ρ : Circle → ℝ) (a : ℝ) (p : E2) :
    radialWeight ρ a p = (1 - radialCutoff ‖p‖) * a +
      radialCutoff ‖p‖ * ρ (polarCircle p) := by unfold radialWeight; ring

theorem radialWeight_near_origin (ρ : Circle → ℝ) (a : ℝ) {p : E2}
    (hp : ‖p‖ ≤ 1 / 2) : radialWeight ρ a p = a := by
  simp only [radialWeight, radialCutoff_zero (norm_nonneg p) hp, mul_zero, add_zero]

theorem radialMap_near_origin (ρ : Circle → ℝ) (a : ℝ) {p : E2}
    (hp : ‖p‖ ≤ 1 / 2) : radialMap ρ a p = a • p := by
  rw [radialMap, radialWeight_near_origin ρ a hp]

@[simp] theorem radialMap_zero (ρ : Circle → ℝ) (a : ℝ) : radialMap ρ a 0 = 0 :=
  smul_zero _

theorem radialWeight_lower_bound (ρ : Circle → ℝ) (a : ℝ)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) : a ≤ radialWeight ρ a p := by
  have h := mul_nonneg (sub_nonneg.mpr (hLower (polarCircle p)))
    (radialCutoff_mem_Icc ‖p‖).1
  dsimp [radialWeight]
  linarith

theorem radialWeight_pos (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) : 0 < radialWeight ρ a p :=
  ha.trans_le (radialWeight_lower_bound ρ a hLower p)

/-- Actual global C∞ weight, using actual open equality to a constant near zero. -/
theorem radialWeight_smooth (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) :
    ContDiff ℝ ∞ (radialWeight ρ a) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p = 0
  · subst p
    apply (contDiffAt_const (c := a)).congr_of_eventuallyEq
    have hu : {p : E2 | ‖p‖ < (1 / 2 : ℝ)} ∈ 𝓝 (0 : E2) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    filter_upwards [hu] with q hq
    exact radialWeight_near_origin ρ a hq.le
  · exact contDiffAt_const.add ((radius_contDiffAt ρ hρ hp).sub contDiffAt_const |>.mul
      (radialCutoff_smooth.contDiffAt.comp p (contDiffAt_norm ℝ hp)))

theorem radialMap_smooth (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) :
    ContDiff ℝ ∞ (radialMap ρ a) := (radialWeight_smooth ρ hρ a).smul contDiff_id

/-- The literal scalar image radius along a fixed actual circle direction. -/
def radialProfile (ρ : Circle → ℝ) (a : ℝ) (z : Circle) (t : ℝ) : ℝ :=
  t * (a + (ρ z - a) * radialCutoff t)

/-- The actual radial derivative coefficient of the radius profile. -/
def radialSlope (ρ : Circle → ℝ) (a : ℝ) (z : Circle) (t : ℝ) : ℝ :=
  a + (ρ z - a) * radialCutoff t + t * (ρ z - a) * deriv radialCutoff t

theorem radialProfile_smooth (ρ : Circle → ℝ) (a : ℝ) (z : Circle) :
    ContDiff ℝ ∞ (radialProfile ρ a z) :=
  contDiff_id.mul (contDiff_const.add (contDiff_const.mul radialCutoff_smooth))

theorem radialProfile_hasDerivAt (ρ : Circle → ℝ) (a : ℝ) (z : Circle) (t : ℝ) :
    HasDerivAt (radialProfile ρ a z) (radialSlope ρ a z t) t := by
  have hχ := (radialCutoff_smooth.differentiable (by simp) t).hasDerivAt
  convert! (hasDerivAt_id t).mul ((hasDerivAt_const t a).add (hχ.const_mul (ρ z - a))) using 1
  dsimp [radialSlope]
  ring

theorem radialSlope_lower_bound (ρ : Circle → ℝ) (a : ℝ)
    (hLower : ∀ z, a ≤ ρ z) (z : Circle) {t : ℝ} (ht : 0 ≤ t) :
    a ≤ radialSlope ρ a z t := by
  have hδ : 0 ≤ ρ z - a := sub_nonneg.mpr (hLower z)
  have h1 := mul_nonneg hδ (radialCutoff_mem_Icc t).1
  have h2 := mul_nonneg (mul_nonneg ht hδ) (radialCutoff_deriv_nonneg t ht)
  dsimp [radialSlope]
  linarith

theorem radialProfile_strictMonoOn (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (z : Circle) : StrictMonoOn (radialProfile ρ a z) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) (radialProfile_smooth ρ a z).continuous.continuousOn
  intro t ht
  rw [(radialProfile_hasDerivAt ρ a z t).deriv]
  exact ha.trans_le (radialSlope_lower_bound ρ a hLower z (interior_subset ht))

@[simp] theorem radialProfile_zero (ρ : Circle → ℝ) (a : ℝ) (z : Circle) :
    radialProfile ρ a z 0 = 0 := by simp only [radialProfile, zero_mul]

@[simp] theorem radialProfile_one (ρ : Circle → ℝ) (a : ℝ) (z : Circle) :
    radialProfile ρ a z 1 = ρ z := by
  simp only [radialProfile, radialCutoff_one (le_rfl : (1 : ℝ) ≤ 1),
    mul_one, one_mul]
  ring

theorem radialMap_radial (ρ : Circle → ℝ) (a : ℝ) (z : Circle) {t : ℝ} (ht : 0 ≤ t) :
    radialMap ρ a (t • circlePoint z) = radialProfile ρ a z t • circlePoint z := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp only [zero_smul, radialMap_zero, radialProfile_zero]
  · simp only [radialMap, radialWeight, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      circlePoint_norm, mul_one, polarCircle_radial ht, smul_smul, radialProfile]
    congr 1
    ring

/-- The actual required boundary identity on the actual circle. -/
theorem radialMap_boundary (ρ : Circle → ℝ) (a : ℝ) (z : Circle) :
    radialMap ρ a (circlePoint z) = ρ z • circlePoint z := by
  simpa only [one_smul, radialProfile_one] using radialMap_radial ρ a z (t := 1) (by norm_num)

theorem radialMap_norm (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) :
    ‖radialMap ρ a p‖ = radialProfile ρ a (polarCircle p) ‖p‖ := by
  simp only [radialMap, norm_smul, Real.norm_eq_abs]
  rw [abs_of_pos (radialWeight_pos ρ a ha hLower p)]
  dsimp [radialProfile, radialWeight]
  ring

theorem radialMap_polarCircle (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) {p : E2} (hp : p ≠ 0) :
    polarCircle (radialMap ρ a p) = polarCircle p :=
  polarCircle_smul_pos hp (radialWeight_pos ρ a ha hLower p)

theorem radialMap_eq_zero_iff (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) : radialMap ρ a p = 0 ↔ p = 0 := by
  rw [radialMap, smul_eq_zero]
  simp only [(radialWeight_pos ρ a ha hLower p).ne', false_or]

/-- Actual global injectivity, from preserved actual direction and strictly increasing radius. -/
theorem radialMap_injective (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) : Injective (radialMap ρ a) := by
  intro p q heq
  by_cases hp : p = 0
  · subst p
    exact ((radialMap_eq_zero_iff ρ a ha hLower q).mp (heq.symm.trans (radialMap_zero ρ a))).symm
  by_cases hq : q = 0
  · subst q
    exact (radialMap_eq_zero_iff ρ a ha hLower p).mp (heq.trans (radialMap_zero ρ a))
  have hdir : polarCircle p = polarCircle q := by
    simpa only [radialMap_polarCircle ρ a ha hLower hp,
      radialMap_polarCircle ρ a ha hLower hq] using congrArg polarCircle heq
  have hnorm : ‖p‖ = ‖q‖ := by
    apply (radialProfile_strictMonoOn ρ a ha hLower (polarCircle p)).injOn
      (norm_nonneg p) (norm_nonneg q)
    have hn := congrArg norm heq
    rw [radialMap_norm ρ a ha hLower, radialMap_norm ρ a ha hLower, ← hdir] at hn
    exact hn
  rw [← norm_smul_circlePoint_polarCircle hp, ← norm_smul_circlePoint_polarCircle hq,
    hnorm, hdir]

/-- Actual linear radial growth, used to prove onto instead of assuming an inverse. -/
theorem radialProfile_growth (ρ : Circle → ℝ) (a : ℝ) (hLower : ∀ z, a ≤ ρ z)
    (z : Circle) {t : ℝ} (ht : 0 ≤ t) : a * t ≤ radialProfile ρ a z t := by
  have hδχ := mul_nonneg (sub_nonneg.mpr (hLower z)) (radialCutoff_mem_Icc t).1
  dsimp [radialProfile]
  nlinarith

/-- Actual global onto, by the intermediate value theorem on every actual ray. -/
theorem radialMap_surjective (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) : Surjective (radialMap ρ a) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, (radialMap_zero ρ a).trans hy.symm⟩
  let z := polarCircle y
  let b : ℝ := ‖y‖ / a
  have hb : 0 ≤ b := div_nonneg (norm_nonneg y) ha.le
  have hGrowth : ‖y‖ ≤ radialProfile ρ a z b := by
    have h := radialProfile_growth ρ a hLower z hb
    have hab : a * b = ‖y‖ := by dsimp [b]; field_simp
    rwa [hab] at h
  have hTarget : ‖y‖ ∈ Icc (radialProfile ρ a z 0) (radialProfile ρ a z b) :=
    ⟨by simpa only [radialProfile_zero] using norm_nonneg y, hGrowth⟩
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hb
    (radialProfile_smooth ρ a z).continuous.continuousOn hTarget
  refine ⟨t • circlePoint z, ?_⟩
  rw [radialMap_radial ρ a z ht.1, hty]
  exact norm_smul_circlePoint_polarCircle hy

/-- Actual rank-one derivative of the globally smooth radial map. -/
theorem radialMap_hasFDerivAt (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (p : E2) :
    HasFDerivAt (radialMap ρ a)
      (radialWeight ρ a p • ContinuousLinearMap.id ℝ E2 +
        (fderiv ℝ (radialWeight ρ a) p).smulRight p) p :=
  ((radialWeight_smooth ρ hρ a).differentiable (by simp) p).hasFDerivAt.smul
    (hasFDerivAt_id p)

theorem radialMap_fderiv_apply (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (p v : E2) :
    fderiv ℝ (radialMap ρ a) p v = radialWeight ρ a p • v +
      fderiv ℝ (radialWeight ρ a) p v • p := by
  rw [(radialMap_hasFDerivAt ρ hρ a p).fderiv]
  rfl

/-- Differentiating an actual positive rescaling leaves the actual angular
radius constant; only the actual cutoff derivative contributes radially. -/
theorem radialWeight_fderiv_radial (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (p : E2) :
    fderiv ℝ (radialWeight ρ a) p p =
      ‖p‖ * (ρ (polarCircle p) - a) * deriv radialCutoff ‖p‖ := by
  by_cases hp : p = 0
  · subst p
    simp only [map_zero, norm_zero, zero_mul]
  have hcurve : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    convert! (hasDerivAt_id (1 : ℝ)).smul_const p using 1
    simp
  have hActual : HasDerivAt (fun t : ℝ => radialWeight ρ a (t • p))
      (fderiv ℝ (radialWeight ρ a) p p) 1 := by
    have hfd := ((radialWeight_smooth ρ hρ a).differentiable (by simp) p).hasFDerivAt
    convert! hfd.comp_hasDerivAt_of_eq 1 hcurve (by simp) using 1
  have hscale : HasDerivAt (fun t : ℝ => t * ‖p‖) ‖p‖ 1 := by
    convert! (hasDerivAt_id (1 : ℝ)).mul_const ‖p‖ using 1
    simp
  have hχ := (radialCutoff_smooth.differentiable (by simp) ‖p‖).hasDerivAt
  have hχcurve := hχ.comp_of_eq 1 hscale (by simp)
  have hModel : HasDerivAt (fun t : ℝ => a + (ρ (polarCircle p) - a) *
      radialCutoff (t * ‖p‖)) ((ρ (polarCircle p) - a) *
        (deriv radialCutoff ‖p‖ * ‖p‖)) 1 := by
    convert! (hasDerivAt_const 1 a).add (hχcurve.const_mul (ρ (polarCircle p) - a)) using 1
    simp
  have hEq : (fun t : ℝ => radialWeight ρ a (t • p)) =ᶠ[𝓝 (1 : ℝ)]
      (fun t : ℝ => a + (ρ (polarCircle p) - a) * radialCutoff (t * ‖p‖)) := by
    have htPos : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), 0 < t := isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi (0 : ℝ) from by norm_num)
    filter_upwards [htPos] with t ht
    simp only [radialWeight, polarCircle_smul_pos hp ht, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
  calc
    fderiv ℝ (radialWeight ρ a) p p = (ρ (polarCircle p) - a) *
      (deriv radialCutoff ‖p‖ * ‖p‖) := hActual.unique (hModel.congr_of_eventuallyEq hEq)
    _ = ‖p‖ * (ρ (polarCircle p) - a) * deriv radialCutoff ‖p‖ := by ring

theorem radialWeight_fderiv_radial_nonneg (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) : 0 ≤ fderiv ℝ (radialWeight ρ a) p p := by
  rw [radialWeight_fderiv_radial ρ hρ a]
  exact mul_nonneg (mul_nonneg (norm_nonneg p) (sub_nonneg.mpr (hLower _)))
    (radialCutoff_deriv_nonneg _ (norm_nonneg p))

/-- The actual radial eigenvalue agrees with the literal actual profile derivative. -/
theorem radialMap_radial_eigenvalue (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (p : E2) :
    radialWeight ρ a p + fderiv ℝ (radialWeight ρ a) p p =
      radialSlope ρ a (polarCircle p) ‖p‖ := by
  rw [radialWeight_fderiv_radial ρ hρ a]
  rfl

/-- The actual source differential is injective everywhere, including the origin. -/
theorem radialMap_fderiv_injective (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) : Injective (fderiv ℝ (radialMap ρ a) p) := by
  rw [(radialMap_hasFDerivAt ρ hρ a p).fderiv]
  apply scalar_id_add_smulRight_injective
  · exact (radialWeight_pos ρ a ha hLower p).ne'
  · exact (add_pos_of_pos_of_nonneg (radialWeight_pos ρ a ha hLower p)
      (radialWeight_fderiv_radial_nonneg ρ hρ a hLower p)).ne'

/-- The actual source Jacobian is strictly positive everywhere. -/
theorem radialMap_sourceJacobian_pos (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) : 0 < sourceJacobian (radialMap ρ a) p := by
  rw [show radialMap ρ a = (fun x => radialWeight ρ a x • x) from rfl,
    sourceJacobian_weighted_map _ _ ((radialWeight_smooth ρ hρ a).differentiable (by simp) p)]
  exact mul_pos (radialWeight_pos ρ a ha hLower p)
    (add_pos_of_pos_of_nonneg (radialWeight_pos ρ a ha hLower p)
      (radialWeight_fderiv_radial_nonneg ρ hρ a hLower p))

/-- The actual source derivative has an actual continuous inverse. -/
def radialDerivativeEquiv (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) : E2 ≃L[ℝ] E2 :=
  (LinearEquiv.ofBijective (fderiv ℝ (radialMap ρ a) p).toLinearMap
    ⟨radialMap_fderiv_injective ρ hρ a ha hLower p,
      LinearMap.injective_iff_surjective.mp (radialMap_fderiv_injective ρ hρ a ha hLower p)⟩).toContinuousLinearEquiv

@[simp] theorem radialDerivativeEquiv_coe (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) :
    (radialDerivativeEquiv ρ hρ a ha hLower p : E2 →L[ℝ] E2) =
      fderiv ℝ (radialMap ρ a) p := rfl

/-- The actual IFT makes the actual global radial map open. -/
theorem radialMap_isOpenMap (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) : IsOpenMap (radialMap ρ a) := by
  apply isOpenMap_iff_nhds_le.mpr
  intro p
  have hderiv : HasStrictFDerivAt (radialMap ρ a)
      (radialDerivativeEquiv ρ hρ a ha hLower p : E2 →L[ℝ] E2) p := by
    rw [radialDerivativeEquiv_coe]
    exact (radialMap_smooth ρ hρ a).hasStrictFDerivAt (by simp)
  exact hderiv.map_nhds_eq_of_equiv.ge

/-- Actual global homeomorphism, built from proved bijectivity and IFT openness. -/
def radialHomeomorph (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) : E2 ≃ₜ E2 :=
  (Equiv.ofBijective (radialMap ρ a)
    ⟨radialMap_injective ρ a ha hLower, radialMap_surjective ρ a ha hLower⟩).toHomeomorphOfContinuousOpen (radialMap_smooth ρ hρ a).continuous
      (radialMap_isOpenMap ρ hρ a ha hLower)

@[simp] theorem radialHomeomorph_apply (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) :
    radialHomeomorph ρ hρ a ha hLower p = radialMap ρ a p := rfl

/-- Smoothness of the actual inverse is proved from the actual invertible
source differential, using the inverse-function regularity theorem. -/
theorem radialHomeomorph_symm_smooth (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) :
    ContDiff ℝ ∞ ((radialHomeomorph ρ hρ a ha hLower).symm : E2 → E2) := by
  apply Homeomorph.contDiff_symm (f₀' := radialDerivativeEquiv ρ hρ a ha hLower)
  · intro p
    rw [radialDerivativeEquiv_coe]
    exact ((radialMap_smooth ρ hρ a).differentiable (by simp) p).hasFDerivAt
  · exact radialMap_smooth ρ hρ a

/-- Actual global C∞ diffeomorphism; its inverse and both inverse laws are proved. -/
def radialDiffeomorphWithLower (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) : E2 ≃ₘ[ℝ] E2 where
  toEquiv := (radialHomeomorph ρ hρ a ha hLower).toEquiv
  contMDiff_toFun := (radialMap_smooth ρ hρ a).contMDiff
  contMDiff_invFun := (radialHomeomorph_symm_smooth ρ hρ a ha hLower).contMDiff

@[simp] theorem radialDiffeomorphWithLower_apply (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) :
    radialDiffeomorphWithLower ρ hρ a ha hLower p = radialMap ρ a p := rfl
/-- Exact source/target domain membership for the actual global radial map. -/
theorem radialMap_mem_radiusDomain_iff (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) :
    radialMap ρ a p ∈ radiusDomain ρ ↔ p ∈ closedD2 := by
  by_cases hp : p = 0
  · subst p
    simp only [radialMap_zero, zero_mem_radiusDomain, closedD2,
      Metric.mem_closedBall, dist_self, zero_le_one]
  have hHp : radialMap ρ a p ≠ 0 := (radialMap_eq_zero_iff ρ a ha hLower p).not.mpr hp
  simp only [radiusDomain, mem_ofPred_eq, hHp, false_or,
    radialMap_polarCircle ρ a ha hLower hp, radialMap_norm ρ a ha hLower,
    closedD2, Metric.mem_closedBall, dist_zero_right]
  rw [← radialProfile_one ρ a (polarCircle p)]
  exact (radialProfile_strictMonoOn ρ a ha hLower (polarCircle p)).le_iff_le
    (norm_nonneg p) (show (1 : ℝ) ∈ Ici (0 : ℝ) from by norm_num)

/-- The actual closed disk image is exactly the actual star-shaped radius domain. -/
theorem radialMap_image_closedD2 (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) : radialMap ρ a '' closedD2 = radiusDomain ρ := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (radialMap_mem_radiusDomain_iff ρ a ha hLower p).mpr hp
  · intro hy
    obtain ⟨p, rfl⟩ := radialMap_surjective ρ a ha hLower y
    exact ⟨p, (radialMap_mem_radiusDomain_iff ρ a ha hLower p).mp hy, rfl⟩

/-- Quantitative actual radial growth of the global source map. -/
theorem radialMap_norm_lower_bound (ρ : Circle → ℝ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) : a * ‖p‖ ≤ ‖radialMap ρ a p‖ := by
  rw [radialMap_norm ρ a ha hLower]
  exact radialProfile_growth ρ a hLower (polarCircle p) (norm_nonneg p)

/-- Actual homeomorphism from the closed unit disk to the actual star-shaped
radius domain, obtained by restricting the proved global diffeomorphism. -/
def closedDiskHomeomorph (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) : closedD2 ≃ₜ radiusDomain ρ :=
  (radialHomeomorph ρ hρ a ha hLower).subtype
    (fun p => (radialMap_mem_radiusDomain_iff ρ a ha hLower p).symm)

@[simp] theorem closedDiskHomeomorph_apply (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : closedD2) :
    (closedDiskHomeomorph ρ hρ a ha hLower p : E2) = radialMap ρ a p := rfl

/-- Literal actual boundary parametrization of the restricted disk homeomorphism. -/
theorem closedDiskHomeomorph_boundary (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (z : Circle) :
    (closedDiskHomeomorph ρ hρ a ha hLower
      ⟨circlePoint z, circlePoint_mem_closedD2 z⟩ : E2) = ρ z • circlePoint z :=
  radialMap_boundary ρ a z
/-- Actual properness of the proved global radial homeomorphism. -/
theorem radialMap_isProperMap (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) : IsProperMap (radialMap ρ a) :=
  (radialHomeomorph ρ hρ a ha hLower).isProperMap


/-- The actual derivative has the requested norm-squared coefficient formula. -/
theorem radialSlope_eq_eta (R : Circle → ℝ) (a : ℝ) (z : Circle) (r : ℝ) :
    radialSlope R a z r = a+eta (r^2)*(R z-a)+2*r^2*deriv eta (r^2)*(R z-a) := by
  rw [radialSlope, (radialCutoff_hasDerivAt r).deriv]
  unfold radialCutoff
  ring

/-- The literal actual norm-squared map formula. -/
theorem radialMap_formula (R : Circle → ℝ) (a : ℝ) (p : E2) :
    radialMap R a p = (a+eta (‖p‖^2)*(R (polarCircle p)-a)) • p := by
  unfold radialMap radialWeight radialCutoff
  congr 1
  ring

/-- Actual compactness of the circle supplies an attained positive minimum. -/
theorem exists_positive_lower_radius (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    ∃ a : ℝ, 0<a ∧ (∀ z, a≤R z) ∧ ∃ z : Circle, R z=a := by
  obtain ⟨z, _, hz⟩ := (isCompact_univ : IsCompact (Set.univ : Set Circle)).exists_isMinOn
    Set.univ_nonempty hR.continuous.continuousOn
  exact ⟨R z, hPositive z, (fun w => hz (Set.mem_univ w)), z, rfl⟩

/-- A selected actual attained positive lower radius, not a supplied certificate. -/
def lowerRadius (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) : ℝ :=
  (exists_positive_lower_radius R hR hPositive).choose

theorem lowerRadius_pos (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    0<lowerRadius R hR hPositive := (exists_positive_lower_radius R hR hPositive).choose_spec.1

theorem lowerRadius_le (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (z : Circle) :
    lowerRadius R hR hPositive≤R z := (exists_positive_lower_radius R hR hPositive).choose_spec.2.1 z

theorem lowerRadius_attained (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    ∃ z : Circle, R z=lowerRadius R hR hPositive :=
  (exists_positive_lower_radius R hR hPositive).choose_spec.2.2

/-- The actual global diffeomorphism needs only actual smoothness and positivity of R. -/
def radialDiffeomorph (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) : E2≃ₘ[ℝ]E2 :=
  radialDiffeomorphWithLower R hR (lowerRadius R hR hPositive)
    (lowerRadius_pos R hR hPositive) (lowerRadius_le R hR hPositive)

@[simp] theorem radialDiffeomorph_apply (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (p : E2) :
    radialDiffeomorph R hR hPositive p=radialMap R (lowerRadius R hR hPositive) p := rfl

/-- An actual linear germ on a whole source neighborhood includes the origin. -/
theorem radialDiffeomorph_linear_germ (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z)
    {p : E2} (hp : ‖p‖≤1/2) :
    radialDiffeomorph R hR hPositive p=lowerRadius R hR hPositive • p :=
  radialMap_near_origin R (lowerRadius R hR hPositive) hp

/-- Literal boundary in the unchanged actual circle coordinates. -/
theorem radialDiffeomorph_boundary (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (z : Circle) :
    radialDiffeomorph R hR hPositive (circlePoint z)=R z • circlePoint z :=
  radialMap_boundary R (lowerRadius R hR hPositive) z

theorem radialDiffeomorph_sourceJacobian_pos (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (p : E2) :
    0<sourceJacobian (radialDiffeomorph R hR hPositive) p :=
  radialMap_sourceJacobian_pos R hR (lowerRadius R hR hPositive)
    (lowerRadius_pos R hR hPositive) (lowerRadius_le R hR hPositive) p

theorem radialDiffeomorph_fderiv_injective (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (p : E2) :
    Injective (fderiv ℝ (radialDiffeomorph R hR hPositive) p) :=
  radialMap_fderiv_injective R hR (lowerRadius R hR hPositive)
    (lowerRadius_pos R hR hPositive) (lowerRadius_le R hR hPositive) p

/-- Literal open ray-radius region, explicitly including the origin. -/
def openRadiusDomain (R : Circle → ℝ) : Set E2 := {p | p=0 ∨ ‖p‖<R (polarCircle p)}

/-- Actual closed ray region, without a supplied star-shapedness or filling property. -/
def closedRayDisk (R : Circle → ℝ) : Set E2 :=
  {0} ∪ {p | ∃ z : Circle, ∃ r : ℝ, 0<r ∧ r≤R z ∧ p=r • circlePoint z}

/-- Actual strict ray region, without replacing the direction-dependent radius by a ball. -/
def openRayDisk (R : Circle → ℝ) : Set E2 :=
  {0} ∪ {p | ∃ z : Circle, ∃ r : ℝ, 0<r ∧ r<R z ∧ p=r • circlePoint z}

theorem radiusDomain_eq_closedRayDisk (R : Circle → ℝ) : radiusDomain R=closedRayDisk R := by
  ext p
  constructor
  · rintro (hp | hp)
    · exact Or.inl hp
    · by_cases hp0 : p=0
      · exact Or.inl hp0
      · exact Or.inr ⟨polarCircle p, ‖p‖, norm_pos_iff.mpr hp0, hp,
          (norm_smul_circlePoint_polarCircle hp0).symm⟩
  · rintro (hp | ⟨z,r,hr0,hr,rfl⟩)
    · exact Or.inl hp
    · apply Or.inr
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, circlePoint_norm, mul_one,
        polarCircle_radial hr0 z]
      exact hr

theorem openRadiusDomain_eq_openRayDisk (R : Circle → ℝ) : openRadiusDomain R=openRayDisk R := by
  ext p
  constructor
  · rintro (hp | hp)
    · exact Or.inl hp
    · by_cases hp0 : p=0
      · exact Or.inl hp0
      · exact Or.inr ⟨polarCircle p, ‖p‖, norm_pos_iff.mpr hp0, hp,
          (norm_smul_circlePoint_polarCircle hp0).symm⟩
  · rintro (hp | ⟨z,r,hr0,hr,rfl⟩)
    · exact Or.inl hp
    · apply Or.inr
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, circlePoint_norm, mul_one,
        polarCircle_radial hr0 z]
      exact hr

theorem radialMap_mem_openRadiusDomain_iff (R : Circle → ℝ) (a : ℝ) (ha : 0<a)
    (hLower : ∀ z, a≤R z) (p : E2) :
    radialMap R a p∈openRadiusDomain R ↔ p∈interiorD2 := by
  by_cases hp : p=0
  · subst p
    simp only [radialMap_zero, openRadiusDomain, mem_ofPred_eq, true_or, interiorD2,
      Metric.mem_ball, dist_self, zero_lt_one]
  have hFp : radialMap R a p≠0 := (radialMap_eq_zero_iff R a ha hLower p).not.mpr hp
  simp only [openRadiusDomain, mem_ofPred_eq, hFp, false_or,
    radialMap_polarCircle R a ha hLower hp, radialMap_norm R a ha hLower,
    interiorD2, Metric.mem_ball, dist_zero_right]
  rw [← radialProfile_one R a (polarCircle p)]
  exact (radialProfile_strictMonoOn R a ha hLower (polarCircle p)).lt_iff_lt
    (norm_nonneg p) (by norm_num : (1:ℝ)∈Ici 0)

theorem radialDiffeomorph_image_closedD2 (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    radialDiffeomorph R hR hPositive '' closedD2=closedRayDisk R := by
  change radialMap R (lowerRadius R hR hPositive) '' closedD2=closedRayDisk R
  rw [radialMap_image_closedD2 R _ (lowerRadius_pos R hR hPositive) (lowerRadius_le R hR hPositive),
    radiusDomain_eq_closedRayDisk]

theorem radialDiffeomorph_image_interiorD2 (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    radialDiffeomorph R hR hPositive '' interiorD2=openRayDisk R := by
  rw [←openRadiusDomain_eq_openRayDisk]
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (radialMap_mem_openRadiusDomain_iff R _ (lowerRadius_pos R hR hPositive)
      (lowerRadius_le R hR hPositive) p).mpr hp
  · intro hy
    obtain ⟨p,rfl⟩ := (radialDiffeomorph R hR hPositive).surjective y
    exact ⟨p,(radialMap_mem_openRadiusDomain_iff R _ (lowerRadius_pos R hR hPositive)
      (lowerRadius_le R hR hPositive) p).mp hy,rfl⟩

theorem closedRayDisk_isCompact (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    IsCompact (closedRayDisk R) := by
  rw [←radialDiffeomorph_image_closedD2 R hR hPositive]
  exact (isCompact_closedBall (0:E2) 1).image (radialDiffeomorph R hR hPositive).continuous

theorem openRayDisk_isOpen (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    IsOpen (openRayDisk R) := by
  rw [←radialDiffeomorph_image_interiorD2 R hR hPositive]
  exact (radialMap_isOpenMap R hR (lowerRadius R hR hPositive)
    (lowerRadius_pos R hR hPositive) (lowerRadius_le R hR hPositive)) _ Metric.isOpen_ball

/-- Literal restriction of the actual source diffeomorphism to the fixed native disk. -/
def nativeDiskMap (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) : Disk→E2 :=
  fun p => radialDiffeomorph R hR hPositive p

theorem nativeDiskMap_boundary (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (z : Circle) :
    nativeDiskMap R hR hPositive (boundaryCircle z)=R z • circlePoint z :=
  radialDiffeomorph_boundary R hR hPositive z

theorem nativeDiskMap_isClosedEmbedding (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    IsClosedEmbedding (nativeDiskMap R hR hPositive) := by
  apply ((radialDiffeomorph R hR hPositive).continuous.comp continuous_subtype_val).isClosedEmbedding
  intro p q hpq
  exact Subtype.ext ((radialDiffeomorph R hR hPositive).injective hpq)

theorem nativeDiskMap_contMDiff (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ,E2) ∞ (nativeDiskMap R hR hPositive) :=
  (radialDiffeomorph R hR hPositive).contDiff.contMDiff.comp inclusion_contMDiff

theorem nativeDiskMap_mfderiv_injective (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (p : Disk) :
    Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ,E2) (nativeDiskMap R hR hPositive) p) := by
  let F := radialDiffeomorph R hR hPositive
  have hFM : Injective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) F (inclusion p)) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜:=ℝ) (F (inclusion p))).symm.injective.comp
      ((radialDiffeomorph_fderiv_injective R hR hPositive (inclusion p)).comp
        (NormedSpace.fromTangentSpace (𝕜:=ℝ) (inclusion p)).injective)
  change Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ,E2) (F ∘ inclusion) p)
  rw [mfderiv_comp p
    (F.contDiff.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((inclusion_contMDiff p).mdifferentiableAt (by simp))]
  exact hFM.comp (inclusion_mfderiv_injective p)

theorem nativeDiskMap_rank_two (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (p : Disk) :
    Module.finrank ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ,E2) (nativeDiskMap R hR hPositive) p).range=2 := by
  rw [LinearMap.finrank_range_of_inj (nativeDiskMap_mfderiv_injective R hR hPositive p)]
  exact tangent_dimension p

theorem nativeDiskMap_range (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    Set.range (nativeDiskMap R hR hPositive)=closedRayDisk R := by
  rw [←radialDiffeomorph_image_closedD2 R hR hPositive]
  ext y
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,p.property,hp⟩
  · rintro ⟨p,hp,hpy⟩
    exact ⟨⟨p,hp⟩,hpy⟩

/-- The actual linear first-plane lift supplies an ambient E4 map and all two-sided jets. -/
def ambientDiskMap (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (p : E2) : E4 :=
  KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap (radialDiffeomorph R hR hPositive p)

theorem ambientDiskMap_smooth (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    ContDiff ℝ ∞ (ambientDiskMap R hR hPositive) :=
  KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap_smooth.comp
    (radialDiffeomorph R hR hPositive).contDiff

theorem ambientDiskMap_injective (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    Injective (ambientDiskMap R hR hPositive) :=
  KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap_injective.comp
    (radialDiffeomorph R hR hPositive).injective

theorem ambientDiskMap_fderiv_injective (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (p : E2) :
    Injective (fderiv ℝ (ambientDiskMap R hR hPositive) p) := by
  rw [show ambientDiskMap R hR hPositive =
    KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap ∘ radialDiffeomorph R hR hPositive from rfl,
    fderiv_comp p
      (KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap_smooth.differentiable (by simp) _)
      ((radialDiffeomorph R hR hPositive).contDiff.differentiable (by simp) p)]
  exact (KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap_regular _).comp
    (radialDiffeomorph_fderiv_injective R hR hPositive p)

/-- Literal native disk filling in the actual first coordinate plane of E4. -/
def nativeAmbientDiskMap (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) : Disk→E4 :=
  restriction (ambientDiskMap R hR hPositive)

theorem nativeAmbientDiskMap_boundary (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (z : Circle) :
    nativeAmbientDiskMap R hR hPositive (boundaryCircle z)=
      R z • KnotHolonomy.Family.StandardUnknotDisk.standardDiskInclusion (circlePoint z) := by
  change KnotHolonomy.Family.StandardUnknotDisk.standardDiskInclusion
    (radialDiffeomorph R hR hPositive (circlePoint z)) = _
  rw [radialDiffeomorph_boundary, map_smul]

theorem nativeAmbientDiskMap_isSmoothEmbedding (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,E4) ∞ (nativeAmbientDiskMap R hR hPositive) :=
  StandardDiskImmersion.restriction_isSmoothEmbedding (ambientDiskMap R hR hPositive)
    Set.univ isOpen_univ (subset_univ _) (ambientDiskMap_smooth R hR hPositive).contDiffOn
    (fun p => ambientDiskMap_fderiv_injective R hR hPositive p)
    (fun _ _ _ _ h => ambientDiskMap_injective R hR hPositive h)


/-- The literal ordered first-plane coordinates of the actual ambient extension. -/
theorem ambientDiskMap_coordinates (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (p : E2) :
    ambientDiskMap R hR hPositive p =
      (radialDiffeomorph R hR hPositive p) 0 • EuclideanSpace.single 0 1 +
      (radialDiffeomorph R hR hPositive p) 1 • EuclideanSpace.single 1 1 :=
  KnotHolonomy.Family.StandardUnknotDisk.standardDiskInclusion_apply _

theorem nativeAmbientDiskMap_rank_two (R : Circle → ℝ)
    (hR : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ R) (hPositive : ∀ z, 0<R z) (p : Disk) :
    Module.finrank ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ,E4) (nativeAmbientDiskMap R hR hPositive) p).range=2 :=
  restriction_rank_two (ambientDiskMap R hR hPositive) Set.univ isOpen_univ (subset_univ _)
    (ambientDiskMap_smooth R hR hPositive).contDiffOn p
    (ambientDiskMap_fderiv_injective R hR hPositive p)

end KnotHolonomy.Geometry.PositiveRadialDiskFilling

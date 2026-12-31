import KnotHolonomy.Geometry.CollaredCrossingAttachment
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Convex.Star

/-! Actual smooth radial source reparametrization onto an actual star-shaped
radius domain. The cutoff is explicit and proved. The actual circle direction
is the frozen Euclidean polar helper; no global angle choice is used. -/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Geometry.RadialDiskReparametrization
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.CollaredCrossingAttachment
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- Explicit actual smooth monotone cutoff, zero near the origin and one before the boundary. -/
def radialCutoff (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)

theorem radialCutoff_smooth : ContDiff ℝ ∞ radialCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.sub contDiff_const)

theorem radialCutoff_monotone : Monotone radialCutoff := by
  intro x y hxy
  exact Real.smoothTransition.monotone (by linarith)

theorem radialCutoff_mem_Icc (t : ℝ) : radialCutoff t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem radialCutoff_zero {t : ℝ} (ht : t ≤ 1 / 4) : radialCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem radialCutoff_one {t : ℝ} (ht : 1 / 2 ≤ t) : radialCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem radialCutoff_deriv_nonneg (t : ℝ) : 0 ≤ deriv radialCutoff t :=
  radialCutoff_monotone.deriv_nonneg

/-- The literal scalar weight; algebraically (1-cutoff)*a+cutoff*ρ(direction). -/
def radialWeight (ρ : Circle → ℝ) (a : ℝ) (p : E2) : ℝ :=
  a + (ρ (polarCircle p) - a) * radialCutoff ‖p‖

/-- The actual globally defined source map. -/
def radialMap (ρ : Circle → ℝ) (a : ℝ) (p : E2) : E2 := radialWeight ρ a p • p

theorem radialWeight_eq_literal (ρ : Circle → ℝ) (a : ℝ) (p : E2) :
    radialWeight ρ a p = (1 - radialCutoff ‖p‖) * a +
      radialCutoff ‖p‖ * ρ (polarCircle p) := by unfold radialWeight; ring

theorem radialWeight_near_origin (ρ : Circle → ℝ) (a : ℝ) {p : E2}
    (hp : ‖p‖ ≤ 1 / 4) : radialWeight ρ a p = a := by
  simp only [radialWeight, radialCutoff_zero hp, mul_zero, add_zero]

theorem radialMap_near_origin (ρ : Circle → ℝ) (a : ℝ) {p : E2}
    (hp : ‖p‖ ≤ 1 / 4) : radialMap ρ a p = a • p := by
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

/-- Smoothness of the actual radius composition away from the Euclidean origin. -/
theorem radius_contDiffAt (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) {p : E2} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => ρ (polarCircle p)) p :=
  (hρ.contMDiffAt.comp p (polarCircle_contMDiffAt hp)).contDiffAt

/-- Actual global C∞ weight, using actual open equality to a constant near zero. -/
theorem radialWeight_smooth (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) :
    ContDiff ℝ ∞ (radialWeight ρ a) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p = 0
  · subst p
    apply (contDiffAt_const (c := a)).congr_of_eventuallyEq
    have hu : {p : E2 | ‖p‖ < (1 / 4 : ℝ)} ∈ 𝓝 (0 : E2) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    filter_upwards [hu] with q hq
    exact radialWeight_near_origin ρ a hq.le
  · exact contDiffAt_const.add ((radius_contDiffAt ρ hρ hp).sub contDiffAt_const |>.mul
      (radialCutoff_smooth.contDiffAt.comp p (contDiffAt_norm ℝ hp)))

theorem radialMap_smooth (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) :
    ContDiff ℝ ∞ (radialMap ρ a) := (radialWeight_smooth ρ hρ a).smul contDiff_id

/-- Polar direction is unchanged by every actual positive rescaling. -/
theorem polarCircle_smul_pos {p : E2} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    polarCircle (t • p) = polarCircle p := by
  conv_lhs => rw [← norm_smul_circlePoint_polarCircle hp, smul_smul]
  exact polarCircle_radial (mul_pos ht (norm_pos_iff.mpr hp)) _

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
  have h2 := mul_nonneg (mul_nonneg ht hδ) (radialCutoff_deriv_nonneg t)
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
  simp only [radialProfile, radialCutoff_one (by norm_num : (1 / 2 : ℝ) ≤ 1),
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
    (radialCutoff_deriv_nonneg _)

/-- The actual radial eigenvalue agrees with the literal actual profile derivative. -/
theorem radialMap_radial_eigenvalue (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (p : E2) :
    radialWeight ρ a p + fderiv ℝ (radialWeight ρ a) p p =
      radialSlope ρ a (polarCircle p) ‖p‖ := by
  rw [radialWeight_fderiv_radial ρ hρ a]
  rfl

/-- An actual positive scalar times identity plus a radial rank-one term is
injective when its actual radial eigenvalue is nonzero. -/
theorem scalar_id_add_smulRight_injective (s : ℝ) (l : E2 →L[ℝ] ℝ) (p : E2)
    (hs : s ≠ 0) (hr : s + l p ≠ 0) :
    Injective (s • ContinuousLinearMap.id ℝ E2 + l.smulRight p) := by
  let A : E2 →L[ℝ] E2 := s • ContinuousLinearMap.id ℝ E2 + l.smulRight p
  have hker : ∀ v : E2, A v = 0 → v = 0 := by
    intro v hv
    have hv' : s • v + l v • p = 0 := hv
    have hl : (s + l p) * l v = 0 := by
      calc
        (s + l p) * l v = l (s • v + l v • p) := by
          simp only [map_add, map_smul, smul_eq_mul]
          ring
        _ = l 0 := congrArg l hv'
        _ = 0 := map_zero l
    have hlv : l v = 0 := (mul_eq_zero.mp hl).resolve_left hr
    have hsv : s • v = 0 := by simpa only [hlv, zero_smul, add_zero] using hv'
    exact (smul_eq_zero.mp hsv).resolve_left hs
  intro x y hxy
  have hsub : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x - y) hsub)

/-- The actual source differential is injective everywhere, including the origin. -/
theorem radialMap_fderiv_injective (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) : Injective (fderiv ℝ (radialMap ρ a) p) := by
  rw [(radialMap_hasFDerivAt ρ hρ a p).fderiv]
  apply scalar_id_add_smulRight_injective
  · exact (radialWeight_pos ρ a ha hLower p).ne'
  · exact (add_pos_of_pos_of_nonneg (radialWeight_pos ρ a ha hLower p)
      (radialWeight_fderiv_radial_nonneg ρ hρ a hLower p)).ne'

/-- The actual oriented source Jacobian in the frozen ordered real/imaginary basis. -/
def sourceJacobian (g : E2 → E2) (p : E2) : ℝ :=
  Matrix.det (fun i j : Fin 2 => fderiv ℝ g p (basis2 j) i)

/-- Exact actual two-dimensional rank-one determinant calculation. -/
theorem sourceJacobian_weighted_map (w : E2 → ℝ) (p : E2)
    (hw : DifferentiableAt ℝ w p) :
    sourceJacobian (fun x => w x • x) p = w p * (w p + fderiv ℝ w p p) := by
  have hf : fderiv ℝ (fun x => w x • x) p =
      w p • ContinuousLinearMap.id ℝ E2 + (fderiv ℝ w p).smulRight p :=
    (hw.hasFDerivAt.smul (hasFDerivAt_id p)).fderiv
  have hl : fderiv ℝ w p p = p 0 * fderiv ℝ w p (basis2 0) +
      p 1 * fderiv ℝ w p (basis2 1) := by
    calc
      fderiv ℝ w p p = fderiv ℝ w p (p 0 • basis2 0 + p 1 • basis2 1) :=
        congrArg (fderiv ℝ w p) (DoublePointTransversality.source_eq_coordinates p)
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  simp only [sourceJacobian, Matrix.det_fin_two, hf, hl]
  simp [basis2]
  ring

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
def radialDiffeomorph (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) : E2 ≃ₘ[ℝ] E2 where
  toEquiv := (radialHomeomorph ρ hρ a ha hLower).toEquiv
  contMDiff_toFun := (radialMap_smooth ρ hρ a).contMDiff
  contMDiff_invFun := (radialHomeomorph_symm_smooth ρ hρ a ha hLower).contMDiff

@[simp] theorem radialDiffeomorph_apply (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) :
    radialDiffeomorph ρ hρ a ha hLower p = radialMap ρ a p := rfl
/-- The actual target radial domain, retaining its direction-dependent radius
and explicitly including the Euclidean origin. -/
def radiusDomain (ρ : Circle → ℝ) : Set E2 :=
  {p | p = 0 ∨ ‖p‖ ≤ ρ (polarCircle p)}

@[simp] theorem zero_mem_radiusDomain (ρ : Circle → ℝ) : (0 : E2) ∈ radiusDomain ρ :=
  Or.inl rfl

/-- The literal radius domain is actually star-convex, not replaced by a scalar ball. -/
theorem radiusDomain_starConvex (ρ : Circle → ℝ) : StarConvex ℝ (0 : E2) (radiusDomain ρ) := by
  rw [starConvex_zero_iff]
  intro p hp t ht0 ht1
  by_cases hp0 : p = 0
  · subst p
    simpa only [smul_zero] using zero_mem_radiusDomain ρ
  by_cases ht : t = 0
  · subst t
    simpa only [zero_smul] using zero_mem_radiusDomain ρ
  have htPos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
  have hpRadius : ‖p‖ ≤ ρ (polarCircle p) := hp.resolve_left hp0
  apply Or.inr
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos htPos, polarCircle_smul_pos hp0 htPos]
  have h := mul_nonneg (sub_nonneg.mpr ht1) (norm_nonneg p)
  nlinarith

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
end KnotHolonomy.Geometry.RadialDiskReparametrization
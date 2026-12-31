import KnotHolonomy.Geometry.NeatDiskNormAnnulus
import KnotHolonomy.Geometry.ImmersedDiskReparametrization

/-!
# Actual normalizing radial source diffeomorphism near a neat disk boundary

Two explicit monotone cutoffs extend the actual norm-level radius to a global
positive radial profile. Outside the true norm target interval the profile is
literally linear on actual open neighborhoods, so root-choice fallback
smoothness is never assumed. The actual variable profile agrees with the actual
norm coordinates on an open collar band. Collar modification is separate.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Geometry.NeatDiskNormalizingReparametrization
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.NeatDiskBoundaryCollar
open KnotHolonomy.Geometry.NeatDiskNormCoordinates
open KnotHolonomy.Geometry.NeatDiskNormAnnulus
open KnotHolonomy.Geometry.CollaredCrossingAttachment
open KnotHolonomy.Geometry.RadialDiskReparametrization

/-- Lower transition begins strictly inside the target interval. -/
def lowerStart (c : ℝ) : ℝ := (3 * c + 1) / 4
/-- Lower transition ends before boundary norm one. -/
def lowerEnd (c : ℝ) : ℝ := (c + 1) / 2
/-- Upper transition begins after boundary norm one. -/
def upperStart (d : ℝ) : ℝ := (d + 1) / 2
/-- Upper transition ends strictly before the target interval ends. -/
def upperEnd (d : ℝ) : ℝ := (3 * d + 1) / 4
/-- Explicit positive inner linear slope. -/
def innerSlope (a d : ℝ) : ℝ := a / (2 * d)
/-- Explicit positive outer linear slope. -/
def outerSlope (b c : ℝ) : ℝ := 2 * b / c
/-- Explicit actual monotone lower cutoff. -/
def lowerCutoff (c t : ℝ) : ℝ :=
  Real.smoothTransition ((t - lowerStart c) / (lowerEnd c - lowerStart c))
/-- Explicit actual monotone upper cutoff. -/
def upperCutoff (d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - upperStart d) / (upperEnd d - upperStart d))

private theorem thresholds {c d : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d) :
    0 < lowerStart c ∧ c < lowerStart c ∧ lowerStart c < lowerEnd c ∧
    lowerEnd c < 1 ∧ 1 < upperStart d ∧ upperStart d < upperEnd d ∧ upperEnd d < d := by
  unfold lowerStart lowerEnd upperStart upperEnd
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private theorem lowerCutoff_smooth (c : ℝ) : ContDiff ℝ ∞ (lowerCutoff c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
private theorem upperCutoff_smooth (d : ℝ) : ContDiff ℝ ∞ (upperCutoff d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
private theorem lowerCutoff_range (c t : ℝ) : lowerCutoff c t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
private theorem upperCutoff_range (d t : ℝ) : upperCutoff d t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
private theorem lowerCutoff_zero {c t : ℝ} (hc : c < 1) (ht : t ≤ lowerStart c) :
    lowerCutoff c t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by unfold lowerEnd lowerStart; linarith)
private theorem upperCutoff_zero {d t : ℝ} (hd : 1 < d) (ht : t ≤ upperStart d) :
    upperCutoff d t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by unfold upperEnd upperStart; linarith)
private theorem lowerCutoff_one {c t : ℝ} (hc : c < 1) (ht : lowerEnd c ≤ t) :
    lowerCutoff c t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by unfold lowerEnd lowerStart; linarith : 0 < lowerEnd c - lowerStart c)).mpr
  linarith
private theorem upperCutoff_one {d t : ℝ} (hd : 1 < d) (ht : upperEnd d ≤ t) :
    upperCutoff d t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by unfold upperEnd upperStart; linarith : 0 < upperEnd d - upperStart d)).mpr
  linarith
private theorem lowerCutoff_monotone {c : ℝ} (hc : c < 1) : Monotone (lowerCutoff c) := by
  intro x y hxy
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (sub_le_sub_right hxy _)
    (by unfold lowerEnd lowerStart; linarith)
private theorem upperCutoff_monotone {d : ℝ} (hd : 1 < d) : Monotone (upperCutoff d) := by
  intro x y hxy
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (sub_le_sub_right hxy _)
    (by unfold upperEnd upperStart; linarith)

private def radiusProfile (ρ : ℝ × Circle → ℝ) (a b c d : ℝ) (x : ℝ × Circle) : ℝ :=
  (1 - upperCutoff d x.1) *
    ((1 - lowerCutoff c x.1) * innerSlope a d * x.1 + lowerCutoff c x.1 * ρ x) +
      upperCutoff d x.1 * outerSlope b c * x.1

/-- The literal globally defined actual norm-normalizing radius profile. -/
def normalizingProfile (f : E2 → E4) (a b c d : ℝ) : ℝ × Circle → ℝ :=
  radiusProfile (normLevelRadius f a b) a b c d

private theorem radiusProfile_inner (ρ : ℝ × Circle → ℝ) (a b : ℝ) {c d : ℝ}
    (hc : c < 1) (hd : 1 < d) (x : ℝ × Circle) (hx : x.1 ≤ lowerStart c) :
    radiusProfile ρ a b c d x = innerSlope a d * x.1 := by
  have hcd : lowerStart c < upperStart d := by unfold lowerStart upperStart; linarith
  simp only [radiusProfile, lowerCutoff_zero hc hx, upperCutoff_zero hd (hx.trans hcd.le),
    sub_zero, one_mul, zero_mul, add_zero]
private theorem radiusProfile_outer (ρ : ℝ × Circle → ℝ) (a b c : ℝ) {d : ℝ}
    (hd : 1 < d) (x : ℝ × Circle) (hx : upperEnd d ≤ x.1) :
    radiusProfile ρ a b c d x = outerSlope b c * x.1 := by
  simp only [radiusProfile, upperCutoff_one hd hx, sub_self, zero_mul, one_mul, zero_add]
private theorem radiusProfile_collar (ρ : ℝ × Circle → ℝ) (a b : ℝ) {c d : ℝ}
    (hc : c < 1) (hd : 1 < d) (x : ℝ × Circle)
    (hxL : lowerEnd c ≤ x.1) (hxU : x.1 ≤ upperStart d) :
    radiusProfile ρ a b c d x = ρ x := by
  simp only [radiusProfile, lowerCutoff_one hc hxL, upperCutoff_zero hd hxU,
    sub_zero, sub_self, zero_mul, one_mul, zero_add, add_zero]

/-- Actual open equality to the inner linear profile excludes any root fallback
from the smoothness proof at every point before the lower transition. -/
theorem normalizingProfile_eventually_inner (f : E2 → E4) (a b : ℝ) {c d : ℝ}
    (hc : c < 1) (hd : 1 < d) (x : ℝ × Circle) (hx : x.1 < lowerStart c) :
    normalizingProfile f a b c d =ᶠ[𝓝 x] (fun y => innerSlope a d * y.1) := by
  have hOpen : {y : ℝ × Circle | y.1 < lowerStart c} ∈ 𝓝 x :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hx
  filter_upwards [hOpen] with y hy
  exact radiusProfile_inner _ a b hc hd y hy.le

/-- Actual open equality to the outer linear profile excludes root fallback
from the smoothness proof after the upper transition. -/
theorem normalizingProfile_eventually_outer (f : E2 → E4) (a b c : ℝ) {d : ℝ}
    (hd : 1 < d) (x : ℝ × Circle) (hx : upperEnd d < x.1) :
    normalizingProfile f a b c d =ᶠ[𝓝 x] (fun y => outerSlope b c * y.1) := by
  have hOpen : {y : ℝ × Circle | upperEnd d < y.1} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hx
  filter_upwards [hOpen] with y hy
  exact radiusProfile_outer _ a b c hd y hy.le

private theorem radiusProfile_contMDiff (ρ : ℝ × Circle → ℝ) (a b : ℝ) {c d : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hρ : ContMDiffOn cylinderModel 𝓘(ℝ, ℝ) ∞ ρ (Ioo c d ×ˢ (Set.univ : Set Circle))) :
    ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ (radiusProfile ρ a b c d) := by
  intro x
  by_cases hxL : x.1 < lowerStart c
  · apply (contMDiffAt_const.mul contMDiffAt_fst).congr_of_eventuallyEq
    have hOpen : {y : ℝ × Circle | y.1 < lowerStart c} ∈ 𝓝 x :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hxL
    filter_upwards [hOpen] with y hy
    exact radiusProfile_inner ρ a b hc1 hd1 y hy.le
  by_cases hxU : upperEnd d < x.1
  · apply (contMDiffAt_const.mul contMDiffAt_fst).congr_of_eventuallyEq
    have hOpen : {y : ℝ × Circle | upperEnd d < y.1} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hxU
    filter_upwards [hOpen] with y hy
    exact radiusProfile_outer ρ a b c hd1 y hy.le
  have ht := thresholds hc hc1 hd1
  have hx : x ∈ Ioo c d ×ˢ (Set.univ : Set Circle) :=
    ⟨⟨ht.2.1.trans_le (le_of_not_gt hxL), (le_of_not_gt hxU).trans_lt ht.2.2.2.2.2.2⟩, mem_univ _⟩
  have hρAt := hρ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hx)
  have hL : ContMDiffAt cylinderModel 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × Circle => lowerCutoff c y.1) x :=
    (lowerCutoff_smooth c).contMDiff.contMDiffAt.comp x contMDiffAt_fst
  have hU : ContMDiffAt cylinderModel 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × Circle => upperCutoff d y.1) x :=
    (upperCutoff_smooth d).contMDiff.contMDiffAt.comp x contMDiffAt_fst
  exact ((contMDiffAt_const.sub hU).mul
    (((contMDiffAt_const.sub hL).mul contMDiffAt_const |>.mul contMDiffAt_fst).add (hL.mul hρAt))).add
      (hU.mul contMDiffAt_const |>.mul contMDiffAt_fst)

/-- The actual normalizing profile is globally jointly C∞, including every
point outside the original norm interval, using actual open linear equality. -/
theorem normalizingProfile_contMDiff (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) :
    ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ (normalizingProfile f a b c d) :=
  radiusProfile_contMDiff _ a b hc hc1 hd1
    (normLevelRadius_contMDiffOn f hf ha hab hEnds hBound hMono)

private theorem innerSlope_pos {a d : ℝ} (ha : 0 < a) (hd : 1 < d) : 0 < innerSlope a d :=
  div_pos ha (mul_pos (by norm_num) (by linarith))
private theorem outerSlope_pos {b c : ℝ} (hb : 1 < b) (hc : 0 < c) : 0 < outerSlope b c :=
  div_pos (mul_pos (by norm_num) (by linarith)) hc
private theorem positive_mix {u v θ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < (1 - θ) * u + θ * v := by
  by_cases h1 : θ = 1
  · simpa only [h1, sub_self, zero_mul, one_mul, zero_add] using hv
  have hFirst : 0 < (1 - θ) * u := mul_pos (by exact sub_pos.mpr (lt_of_le_of_ne hθ.2 h1)) hu
  exact add_pos_of_pos_of_nonneg hFirst (mul_nonneg hθ.1 hv.le)

private theorem radiusProfile_level_smooth (ρ : ℝ × Circle → ℝ) (a b : ℝ) {c d : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hρ : ContMDiffOn cylinderModel 𝓘(ℝ, ℝ) ∞ ρ (Ioo c d ×ˢ (Set.univ : Set Circle)))
    (z : Circle) : ContDiff ℝ ∞ (fun t : ℝ => radiusProfile ρ a b c d (t, z)) :=
  ((radiusProfile_contMDiff ρ a b hc hc1 hd1 hρ).comp
    (contMDiff_id.prodMk contMDiff_const)).contDiff

private theorem radiusProfile_deriv_pos (ρ : ℝ × Circle → ℝ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hρ : ContMDiffOn cylinderModel 𝓘(ℝ, ℝ) ∞ ρ (Ioo c d ×ˢ (Set.univ : Set Circle)))
    (hBounds : ∀ t ∈ Ioo c d, ∀ z : Circle, ρ (t, z) ∈ Ioo a b)
    (hDeriv : ∀ t ∈ Ioo c d, ∀ z : Circle, 0 < deriv (fun u : ℝ => ρ (u, z)) t)
    (z : Circle) (r : ℝ) : 0 < deriv (fun t : ℝ => radiusProfile ρ a b c d (t, z)) r := by
  have ht := thresholds hc hc1 hd1
  have hα := innerSlope_pos ha hd1
  have hβ := outerSlope_pos hb hc
  have hR := (radiusProfile_level_smooth ρ a b hc hc1 hd1 hρ z).differentiable (by simp) r |>.hasDerivAt
  by_cases hrL : r < lowerStart c
  · have hEq : (fun t : ℝ => radiusProfile ρ a b c d (t, z)) =ᶠ[𝓝 r]
        (fun t : ℝ => innerSlope a d * t) := by
      filter_upwards [isOpen_Iio.mem_nhds hrL] with t htL
      exact radiusProfile_inner ρ a b hc1 hd1 (t, z) htL.le
    have hModel : HasDerivAt (fun t : ℝ => innerSlope a d * t) (innerSlope a d) r := by
      convert! (hasDerivAt_id r).const_mul (innerSlope a d) using 1; simp
    rw [hR.unique (hModel.congr_of_eventuallyEq hEq)]
    exact hα
  by_cases hrU : upperEnd d < r
  · have hEq : (fun t : ℝ => radiusProfile ρ a b c d (t, z)) =ᶠ[𝓝 r]
        (fun t : ℝ => outerSlope b c * t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hrU] with t htU
      exact radiusProfile_outer ρ a b c hd1 (t, z) htU.le
    have hModel : HasDerivAt (fun t : ℝ => outerSlope b c * t) (outerSlope b c) r := by
      convert! (hasDerivAt_id r).const_mul (outerSlope b c) using 1; simp
    rw [hR.unique (hModel.congr_of_eventuallyEq hEq)]
    exact hβ
  have hr : r ∈ Ioo c d :=
    ⟨ht.2.1.trans_le (le_of_not_gt hrL), (le_of_not_gt hrU).trans_lt ht.2.2.2.2.2.2⟩
  have hρAt := hρ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (r, z) ∈ Ioo c d ×ˢ (Set.univ : Set Circle) from ⟨hr, mem_univ _⟩))
  have hρD : HasDerivAt (fun t : ℝ => ρ (t, z)) (deriv (fun t : ℝ => ρ (t, z)) r) r :=
    (hρAt.comp r (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
      (by simp) |>.hasDerivAt
  have hρPos := hDeriv r hr z
  have hρBounds := hBounds r hr z
  by_cases hrMid : r ≤ lowerEnd c
  · have hL := (lowerCutoff_smooth c).differentiable (by simp) r |>.hasDerivAt
    have hDerivL : 0 ≤ deriv (lowerCutoff c) r := (lowerCutoff_monotone hc1).deriv_nonneg
    have hEq : (fun t : ℝ => radiusProfile ρ a b c d (t, z)) =ᶠ[𝓝 r]
        (fun t : ℝ => (1 - lowerCutoff c t) * innerSlope a d * t + lowerCutoff c t * ρ (t, z)) := by
      have hrLess : r < upperStart d := hrMid.trans_lt (ht.2.2.2.1.trans ht.2.2.2.2.1)
      filter_upwards [isOpen_Iio.mem_nhds hrLess] with t htU
      simp only [radiusProfile, upperCutoff_zero hd1 htU.le, sub_zero, one_mul, zero_mul, add_zero]
    have hModel : HasDerivAt
        (fun t : ℝ => (1 - lowerCutoff c t) * innerSlope a d * t + lowerCutoff c t * ρ (t, z))
        ((1 - lowerCutoff c r) * innerSlope a d +
          lowerCutoff c r * deriv (fun t : ℝ => ρ (t, z)) r +
          deriv (lowerCutoff c) r * (ρ (r, z) - innerSlope a d * r)) r := by
      convert! (((hasDerivAt_const r (1 : ℝ)).sub hL).mul_const (innerSlope a d) |>.mul
        (hasDerivAt_id r)).add (hL.mul hρD) using 1; simp; ring
    rw [hR.unique (hModel.congr_of_eventuallyEq hEq)]
    have hαd : innerSlope a d * d = a / 2 := by unfold innerSlope; field_simp
    have hSmall : innerSlope a d * r ≤ a / 2 := by
      rw [← hαd]
      exact mul_le_mul_of_nonneg_left hr.2.le hα.le
    have hLow : a < ρ (r, z) := hρBounds.1
    have hGap : 0 ≤ ρ (r, z) - innerSlope a d * r := by linarith
    exact add_pos_of_pos_of_nonneg (positive_mix hα hρPos (lowerCutoff_range c r))
      (mul_nonneg hDerivL hGap)
  · have hU := (upperCutoff_smooth d).differentiable (by simp) r |>.hasDerivAt
    have hDerivU : 0 ≤ deriv (upperCutoff d) r := (upperCutoff_monotone hd1).deriv_nonneg
    have hEq : (fun t : ℝ => radiusProfile ρ a b c d (t, z)) =ᶠ[𝓝 r]
        (fun t : ℝ => (1 - upperCutoff d t) * ρ (t, z) + upperCutoff d t * outerSlope b c * t) := by
      have hrLess : lowerEnd c < r := lt_of_not_ge hrMid
      filter_upwards [isOpen_Ioi.mem_nhds hrLess] with t htL
      simp only [radiusProfile, lowerCutoff_one hc1 htL.le, sub_self, zero_mul, one_mul, zero_add]
    have hModel : HasDerivAt
        (fun t : ℝ => (1 - upperCutoff d t) * ρ (t, z) + upperCutoff d t * outerSlope b c * t)
        ((1 - upperCutoff d r) * deriv (fun t : ℝ => ρ (t, z)) r +
          upperCutoff d r * outerSlope b c +
          deriv (upperCutoff d) r * (outerSlope b c * r - ρ (r, z))) r := by
      convert! (((hasDerivAt_const r (1 : ℝ)).sub hU).mul hρD).add
        (hU.mul_const (outerSlope b c) |>.mul (hasDerivAt_id r)) using 1; simp; ring
    rw [hR.unique (hModel.congr_of_eventuallyEq hEq)]
    have hβc : outerSlope b c * c = 2 * b := by unfold outerSlope; field_simp
    have hLarge : 2 * b ≤ outerSlope b c * r := by
      rw [← hβc]
      exact mul_le_mul_of_nonneg_left hr.1.le hβ.le
    have hHigh : ρ (r, z) < b := hρBounds.2
    have hGap : 0 ≤ outerSlope b c * r - ρ (r, z) := by linarith
    exact add_pos_of_pos_of_nonneg (positive_mix hρPos hβ (upperCutoff_range d r))
      (mul_nonneg hDerivU hGap)

/-- The actual global radius profile has strictly positive actual radial derivative. -/
theorem normalizingProfile_deriv_pos (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (z : Circle) (r : ℝ) :
    0 < deriv (fun t : ℝ => normalizingProfile f a b c d (t, z)) r :=
  radiusProfile_deriv_pos _ ha hb hc hc1 hd1
    (normLevelRadius_contMDiffOn f hf ha hab hEnds hBound hMono)
    (fun _t ht z => (normLevelRadius_spec_on_target f hf.continuous hab hEnds ht z).1)
    (fun _t ht z => normLevelRadius_deriv_level_pos f hf ha hab hEnds hBound hMono ht z) z r

private def profileWeight (R : ℝ × Circle → ℝ) (α : ℝ) (p : E2) : ℝ := by
  classical
  exact if p = 0 then α else R (‖p‖, polarCircle p) / ‖p‖
private def profileMap (R : ℝ × Circle → ℝ) (α : ℝ) (p : E2) : E2 := profileWeight R α p • p

private theorem profileWeight_radial (R : ℝ × Circle → ℝ) (α : ℝ) {r : ℝ}
    (hr : 0 < r) (z : Circle) : profileWeight R α (r • circlePoint z) = R (r, z) / r := by
  have hp : r • circlePoint z ≠ 0 := by
    apply norm_pos_iff.mp
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, circlePoint_norm, mul_one]
    exact hr
  simp only [profileWeight, ite_eq_right hp, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    circlePoint_norm, mul_one, polarCircle_radial hr]

private theorem profileWeight_near_origin (R : ℝ × Circle → ℝ) (α : ℝ) {δ : ℝ}
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r)
    (p : E2) (hp : ‖p‖ ≤ δ) : profileWeight R α p = α := by
  by_cases hp0 : p = 0
  · simp [profileWeight, hp0]
  · rw [profileWeight, ite_eq_right hp0, hNear ‖p‖ hp (polarCircle p)]
    exact mul_div_cancel_right₀ α (norm_ne_zero_iff.mpr hp0)

private theorem profileWeight_smooth (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) (α : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r) :
    ContDiff ℝ ∞ (profileWeight R α) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp0 : p = 0
  · subst p
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : E2)‖ < δ from by simpa only [norm_zero] using hδ)] with q hq
    exact profileWeight_near_origin R α hNear q hq.le
  · have hNorm : ContDiffAt ℝ ∞ (fun q : E2 => ‖q‖) p := contDiffAt_norm ℝ hp0
    have hArg := hNorm.contMDiffAt.prodMk (polarCircle_contMDiffAt hp0)
    have hProfile := (hR.contMDiffAt.comp p hArg).contDiffAt
    apply (hProfile.div hNorm (norm_ne_zero_iff.mpr hp0)).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hp0] with q hq
    exact ite_eq_right hq

private theorem profileMap_smooth (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) (α : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r) :
    ContDiff ℝ ∞ (profileMap R α) := (profileWeight_smooth R hR α hδ hNear).smul contDiff_id

private theorem profileWeight_pos (R : ℝ × Circle → ℝ) {α : ℝ} (hα : 0 < α)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z)) (p : E2) : 0 < profileWeight R α p := by
  by_cases hp0 : p = 0
  · simpa only [profileWeight, ite_eq_left hp0] using hα
  · rw [profileWeight, ite_eq_right hp0]
    exact div_pos (hPos ‖p‖ (norm_pos_iff.mpr hp0) _) (norm_pos_iff.mpr hp0)

private theorem profileMap_radial (R : ℝ × Circle → ℝ) (α : ℝ) {r : ℝ}
    (hr : 0 < r) (z : Circle) : profileMap R α (r • circlePoint z) = R (r, z) • circlePoint z := by
  rw [profileMap, profileWeight_radial R α hr z, smul_smul, div_mul_cancel₀ _ hr.ne']

private theorem profileMap_norm (R : ℝ × Circle → ℝ) {α : ℝ} (hα : 0 < α)
    (hZero : ∀ z : Circle, R (0, z) = 0)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z)) (p : E2) :
    ‖profileMap R α p‖ = R (‖p‖, polarCircle p) := by
  by_cases hp0 : p = 0
  · simp only [profileMap, hp0, smul_zero, norm_zero, hZero]
  · rw [profileMap, norm_smul, Real.norm_eq_abs, abs_of_pos (profileWeight_pos R hα hPos p)]
    rw [profileWeight, ite_eq_right hp0, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hp0)]

private theorem profileWeight_radial_eigenvalue (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) (α : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r)
    (p : E2) (hp0 : p ≠ 0) :
    profileWeight R α p + fderiv ℝ (profileWeight R α) p p =
      deriv (fun r : ℝ => R (r, polarCircle p)) ‖p‖ := by
  let r : ℝ := ‖p‖
  let z : Circle := polarCircle p
  have hr : 0 < r := norm_pos_iff.mpr hp0
  have hp : r • circlePoint z = p := norm_smul_circlePoint_polarCircle hp0
  have hLine : HasDerivAt (fun t : ℝ => t • circlePoint z) (circlePoint z) r := by
    convert! (hasDerivAt_id r).smul_const (circlePoint z) using 1; simp
  have hActual : HasDerivAt (fun t : ℝ => profileWeight R α (t • circlePoint z))
      (fderiv ℝ (profileWeight R α) p (circlePoint z)) r :=
    ((profileWeight_smooth R hR α hδ hNear).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq r hLine hp.symm
  have hScalar : ContDiff ℝ ∞ (fun t : ℝ => R (t, z)) :=
    (hR.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hModel : HasDerivAt (fun t : ℝ => R (t, z) / t)
      ((deriv (fun t : ℝ => R (t, z)) r * r - R (r, z)) / (r * r)) r := by
    convert! ((hScalar.differentiable (by simp) r).hasDerivAt).div (hasDerivAt_id r) hr.ne' using 1;
      simp [pow_two]
  have hEq : (fun t : ℝ => profileWeight R α (t • circlePoint z)) =ᶠ[𝓝 r]
      (fun t : ℝ => R (t, z) / t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    exact profileWeight_radial R α ht z
  have hCoefficient := hActual.unique (hModel.congr_of_eventuallyEq hEq)
  have hDerivative : fderiv ℝ (profileWeight R α) p p =
      r * ((deriv (fun t : ℝ => R (t, z)) r * r - R (r, z)) / (r * r)) := by
    calc
      fderiv ℝ (profileWeight R α) p p = fderiv ℝ (profileWeight R α) p (r • circlePoint z) := congrArg _ hp.symm
      _ = r * fderiv ℝ (profileWeight R α) p (circlePoint z) := by rw [map_smul, smul_eq_mul]
      _ = _ := by rw [hCoefficient]
  rw [hDerivative, profileWeight, ite_eq_right hp0]
  change R (r, z) / r + r * ((deriv (fun t : ℝ => R (t, z)) r * r - R (r, z)) / (r * r)) = _
  field_simp [hr.ne']
  ring

private theorem profileMap_fderiv_injective (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z))
    (hDeriv : ∀ r > 0, ∀ z : Circle, 0 < deriv (fun t : ℝ => R (t, z)) r)
    (p : E2) : Injective (fderiv ℝ (profileMap R α) p) := by
  have hDF : fderiv ℝ (profileMap R α) p =
      profileWeight R α p • ContinuousLinearMap.id ℝ E2 +
        (fderiv ℝ (profileWeight R α) p).smulRight p :=
    (((profileWeight_smooth R hR α hδ hNear).differentiable (by simp) p).hasFDerivAt.smul
      (hasFDerivAt_id p)).fderiv
  rw [hDF]
  apply scalar_id_add_smulRight_injective
  · exact (profileWeight_pos R hα hPos p).ne'
  · by_cases hp0 : p = 0
    · simpa [hp0, profileWeight] using hα.ne'
    · rw [profileWeight_radial_eigenvalue R hR α hδ hNear p hp0]
      exact (hDeriv ‖p‖ (norm_pos_iff.mpr hp0) _).ne'

private theorem profileMap_sourceJacobian_pos (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z))
    (hDeriv : ∀ r > 0, ∀ z : Circle, 0 < deriv (fun t : ℝ => R (t, z)) r)
    (p : E2) : 0 < sourceJacobian (profileMap R α) p := by
  rw [show profileMap R α = (fun x => profileWeight R α x • x) from rfl,
    sourceJacobian_weighted_map _ _ ((profileWeight_smooth R hR α hδ hNear).differentiable (by simp) p)]
  apply mul_pos (profileWeight_pos R hα hPos p)
  by_cases hp0 : p = 0
  · simpa [hp0, profileWeight] using hα
  · rw [profileWeight_radial_eigenvalue R hR α hδ hNear p hp0]
    exact hDeriv ‖p‖ (norm_pos_iff.mpr hp0) _

private theorem profileMap_eq_zero_iff (R : ℝ × Circle → ℝ) {α : ℝ} (hα : 0 < α)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z)) (p : E2) :
    profileMap R α p = 0 ↔ p = 0 := by
  simp only [profileMap, smul_eq_zero, (profileWeight_pos R hα hPos p).ne', false_or]

private theorem profileMap_polarCircle (R : ℝ × Circle → ℝ) {α : ℝ} (hα : 0 < α)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z)) {p : E2} (hp : p ≠ 0) :
    polarCircle (profileMap R α p) = polarCircle p :=
  polarCircle_smul_pos hp (profileWeight_pos R hα hPos p)

private theorem profileMap_injective (R : ℝ × Circle → ℝ) {α : ℝ} (hα : 0 < α)
    (hZero : ∀ z : Circle, R (0, z) = 0)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z))
    (hMono : ∀ z : Circle, StrictMono (fun r : ℝ => R (r, z))) :
    Injective (profileMap R α) := by
  intro p q hpq
  by_cases hp0 : p = 0
  · subst p
    have hq0 : profileMap R α q = 0 := by simpa only [profileMap, smul_zero] using hpq.symm
    exact ((profileMap_eq_zero_iff R hα hPos q).mp hq0).symm
  have hq0 : q ≠ 0 := by
    intro hq
    have hp : profileMap R α p = 0 := by simpa only [hq, profileMap, smul_zero] using hpq
    exact hp0 ((profileMap_eq_zero_iff R hα hPos p).mp hp)
  have hPolar : polarCircle p = polarCircle q := by
    simpa only [profileMap_polarCircle R hα hPos hp0, profileMap_polarCircle R hα hPos hq0]
      using congrArg polarCircle hpq
  have hNorm : R (‖p‖, polarCircle p) = R (‖q‖, polarCircle q) := by
    simpa only [profileMap_norm R hα hZero hPos] using congrArg norm hpq
  rw [← hPolar] at hNorm
  have hRadii := (hMono (polarCircle p)).injective hNorm
  calc
    p = ‖p‖ • circlePoint (polarCircle p) := (norm_smul_circlePoint_polarCircle hp0).symm
    _ = ‖q‖ • circlePoint (polarCircle q) := by rw [hRadii, hPolar]
    _ = q := norm_smul_circlePoint_polarCircle hq0

private theorem profileMap_surjective (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) (α : ℝ)
    (hZero : ∀ z : Circle, R (0, z) = 0) {β M : ℝ} (hβ : 0 < β) (hM : 0 < M)
    (hFar : ∀ r : ℝ, M ≤ r → ∀ z : Circle, R (r, z) = β * r) :
    Surjective (profileMap R α) := by
  intro y
  by_cases hy0 : y = 0
  · exact ⟨0, by simp only [profileMap, smul_zero, hy0]⟩
  let z : Circle := polarCircle y
  let T : ℝ := max M (‖y‖ / β)
  have hT : 0 < T := hM.trans_le (le_max_left _ _)
  have hRT : R (T, z) = β * T := hFar T (le_max_left _ _) z
  have hUpper : ‖y‖ ≤ R (T, z) := by
    rw [hRT]
    simpa only [T, mul_comm] using (div_le_iff₀ hβ).mp (le_max_right M (‖y‖ / β))
  have hCont : Continuous (fun r : ℝ => R (r, z)) :=
    (hR.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  have hRange : Icc (R (0, z)) (R (T, z)) ⊆ (fun r : ℝ => R (r, z)) '' Icc 0 T :=
    intermediate_value_Icc hT.le hCont.continuousOn
  obtain ⟨r, hr, hRoot⟩ := hRange ⟨by rw [hZero]; exact norm_nonneg y, hUpper⟩
  change R (r, z) = ‖y‖ at hRoot
  have hr0 : 0 < r := by
    rcases eq_or_lt_of_le hr.1 with heq | hpos
    · have hBad : ‖y‖ = 0 := by rw [← heq, hZero] at hRoot; exact hRoot.symm
      exact False.elim (hy0 (norm_eq_zero.mp hBad))
    · exact hpos
  refine ⟨r • circlePoint z, ?_⟩
  rw [profileMap_radial R α hr0 z, hRoot]
  exact norm_smul_circlePoint_polarCircle hy0

private def profileDerivativeEquiv (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z))
    (hDeriv : ∀ r > 0, ∀ z : Circle, 0 < deriv (fun t : ℝ => R (t, z)) r)
    (p : E2) : E2 ≃L[ℝ] E2 :=
  (LinearEquiv.ofBijective (fderiv ℝ (profileMap R α) p).toLinearMap
    ⟨profileMap_fderiv_injective R hR hα hδ hNear hPos hDeriv p,
      LinearMap.injective_iff_surjective.mp
        (profileMap_fderiv_injective R hR hα hδ hNear hPos hDeriv p)⟩).toContinuousLinearEquiv

private theorem profileMap_isOpenMap (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z))
    (hDeriv : ∀ r > 0, ∀ z : Circle, 0 < deriv (fun t : ℝ => R (t, z)) r) :
    IsOpenMap (profileMap R α) := by
  apply isOpenMap_iff_nhds_le.mpr
  intro p
  have hDF : HasStrictFDerivAt (profileMap R α)
      (profileDerivativeEquiv R hR hα hδ hNear hPos hDeriv p : E2 →L[ℝ] E2) p :=
    (profileMap_smooth R hR α hδ hNear).hasStrictFDerivAt (by simp)
  exact hDF.map_nhds_eq_of_equiv.ge

private def profileHomeomorph (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) {α δ β M : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hM : 0 < M)
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r)
    (hFar : ∀ r : ℝ, M ≤ r → ∀ z : Circle, R (r, z) = β * r)
    (hZero : ∀ z : Circle, R (0, z) = 0)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z))
    (hMono : ∀ z : Circle, StrictMono (fun r : ℝ => R (r, z)))
    (hDeriv : ∀ r > 0, ∀ z : Circle, 0 < deriv (fun t : ℝ => R (t, z)) r) : E2 ≃ₜ E2 :=
  (Equiv.ofBijective (profileMap R α)
    ⟨profileMap_injective R hα hZero hPos hMono,
      profileMap_surjective R hR α hZero hβ hM hFar⟩).toHomeomorphOfContinuousOpen
        (profileMap_smooth R hR α hδ hNear).continuous
        (profileMap_isOpenMap R hR hα hδ hNear hPos hDeriv)

private theorem profileHomeomorph_symm_smooth (R : ℝ × Circle → ℝ)
    (hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R) {α δ β M : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hM : 0 < M)
    (hNear : ∀ r : ℝ, r ≤ δ → ∀ z : Circle, R (r, z) = α * r)
    (hFar : ∀ r : ℝ, M ≤ r → ∀ z : Circle, R (r, z) = β * r)
    (hZero : ∀ z : Circle, R (0, z) = 0)
    (hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z))
    (hMono : ∀ z : Circle, StrictMono (fun r : ℝ => R (r, z)))
    (hDeriv : ∀ r > 0, ∀ z : Circle, 0 < deriv (fun t : ℝ => R (t, z)) r) :
    ContDiff ℝ ∞ ((profileHomeomorph R hR hα hδ hβ hM hNear hFar hZero hPos hMono hDeriv).symm : E2 → E2) := by
  apply Homeomorph.contDiff_symm (f₀' := profileDerivativeEquiv R hR hα hδ hNear hPos hDeriv)
  · intro p
    exact ((profileMap_smooth R hR α hδ hNear).differentiable (by simp) p).hasFDerivAt
  · exact profileMap_smooth R hR α hδ hNear

/-- The actual source weight, literally constant near zero and the actual
normalizing radius divided by source norm elsewhere. -/
def normalizingWeight (f : E2 → E4) (a b c d : ℝ) : E2 → ℝ :=
  profileWeight (normalizingProfile f a b c d) (innerSlope a d)
/-- The literal actual global source normalization map. -/
def normalizingMap (f : E2 → E4) (a b c d : ℝ) : E2 → E2 :=
  profileMap (normalizingProfile f a b c d) (innerSlope a d)

/-- The actual profile is exactly the actual norm inverse on the collar band. -/
theorem normalizingProfile_collar (f : E2 → E4) (a b : ℝ) {c d : ℝ}
    (hc1 : c < 1) (hd1 : 1 < d) (x : ℝ × Circle)
    (hxL : lowerEnd c ≤ x.1) (hxU : x.1 ≤ upperStart d) :
    normalizingProfile f a b c d x = normLevelRadius f a b x :=
  radiusProfile_collar _ a b hc1 hd1 x hxL hxU

/-- The globally defined actual profile is zero at the source origin. -/
theorem normalizingProfile_zero (f : E2 → E4) (a b : ℝ) {c d : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d) (z : Circle) :
    normalizingProfile f a b c d (0, z) = 0 := by
  change radiusProfile (normLevelRadius f a b) a b c d (0, z) = 0
  rw [radiusProfile_inner _ a b hc1 hd1 (0, z) (thresholds hc hc1 hd1).1.le, mul_zero]

/-- The actual profile increases strictly along every complete real radial line. -/
theorem normalizingProfile_strictMono (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (z : Circle) : StrictMono (fun t : ℝ => normalizingProfile f a b c d (t, z)) := by
  have hSmooth : ContDiff ℝ ∞ (fun t : ℝ => normalizingProfile f a b c d (t, z)) :=
    ((normalizingProfile_contMDiff f hf ha hab hc hc1 hd1 hEnds hBound hMono).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hStrict : StrictMonoOn (fun t : ℝ => normalizingProfile f a b c d (t, z)) Set.univ := by
    apply strictMonoOn_of_deriv_pos convex_univ hSmooth.continuous.continuousOn
    intro t _
    exact normalizingProfile_deriv_pos f hf ha hb hab hc hc1 hd1 hEnds hBound hMono z t
  intro x y hxy
  exact hStrict (mem_univ _) (mem_univ _) hxy

/-- The actual radius profile is positive at every positive source radius. -/
theorem normalizingProfile_pos (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    {r : ℝ} (hr : 0 < r) (z : Circle) : 0 < normalizingProfile f a b c d (r, z) := by
  have h := normalizingProfile_strictMono f hf ha hb hab hc hc1 hd1 hEnds hBound hMono z hr
  change normalizingProfile f a b c d (0, z) < normalizingProfile f a b c d (r, z) at h
  rwa [normalizingProfile_zero f a b hc hc1 hd1 z] at h

/-- Actual global CInfinity of the origin-safe source normalization map. -/
theorem normalizingMap_smooth (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) :
    ContDiff ℝ ∞ (normalizingMap f a b c d) :=
  profileMap_smooth _ (normalizingProfile_contMDiff f hf ha hab hc hc1 hd1 hEnds hBound hMono) _
    (thresholds hc hc1 hd1).1 (fun r hr z => radiusProfile_inner _ a b hc1 hd1 (r, z) hr)

/-- Strictly positive actual source determinant in the frozen ordered basis. -/
theorem normalizingMap_sourceJacobian_pos (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (p : E2) : 0 < sourceJacobian (normalizingMap f a b c d) p :=
  profileMap_sourceJacobian_pos _
    (normalizingProfile_contMDiff f hf ha hab hc hc1 hd1 hEnds hBound hMono)
    (innerSlope_pos ha hd1) (thresholds hc hc1 hd1).1
    (fun r hr z => radiusProfile_inner _ a b hc1 hd1 (r, z) hr)
    (fun _r hr z => normalizingProfile_pos f hf ha hb hab hc hc1 hd1 hEnds hBound hMono hr z)
    (fun r _hr z => normalizingProfile_deriv_pos f hf ha hb hab hc hc1 hd1 hEnds hBound hMono z r) p

/-- Genuine actual global source diffeomorphism, with a proved actual inverse. -/
def normalizingDiffeomorph (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) : E2 ≃ₘ[ℝ] E2 := by
  let R := normalizingProfile f a b c d
  have hR : ContMDiff cylinderModel 𝓘(ℝ, ℝ) ∞ R :=
    normalizingProfile_contMDiff f hf ha hab hc hc1 hd1 hEnds hBound hMono
  have hNear : ∀ r : ℝ, r ≤ lowerStart c → ∀ z : Circle, R (r, z) = innerSlope a d * r :=
    fun r hr z => radiusProfile_inner _ a b hc1 hd1 (r, z) hr
  have hFar : ∀ r : ℝ, upperEnd d ≤ r → ∀ z : Circle, R (r, z) = outerSlope b c * r :=
    fun r hr z => radiusProfile_outer _ a b c hd1 (r, z) hr
  have hZero : ∀ z : Circle, R (0, z) = 0 := normalizingProfile_zero f a b hc hc1 hd1
  have hPos : ∀ r > 0, ∀ z : Circle, 0 < R (r, z) :=
    fun _r hr z => normalizingProfile_pos f hf ha hb hab hc hc1 hd1 hEnds hBound hMono hr z
  have hStrict : ∀ z : Circle, StrictMono (fun r : ℝ => R (r, z)) :=
    normalizingProfile_strictMono f hf ha hb hab hc hc1 hd1 hEnds hBound hMono
  have hDeriv : ∀ r > 0, ∀ z : Circle, 0 < deriv (fun t : ℝ => R (t, z)) r :=
    fun r _hr z => normalizingProfile_deriv_pos f hf ha hb hab hc hc1 hd1 hEnds hBound hMono z r
  have ht := thresholds hc hc1 hd1
  have hM : 0 < upperEnd d := lt_trans (lt_trans (by norm_num : (0 : ℝ) < 1) ht.2.2.2.2.1) ht.2.2.2.2.2.1
  exact
    { toEquiv := (profileHomeomorph R hR (innerSlope_pos ha hd1) ht.1 (outerSlope_pos hb hc) hM
        hNear hFar hZero hPos hStrict hDeriv).toEquiv
      contMDiff_toFun := (profileMap_smooth R hR _ ht.1 hNear).contMDiff
      contMDiff_invFun := (profileHomeomorph_symm_smooth R hR (innerSlope_pos ha hd1) ht.1
        (outerSlope_pos hb hc) hM hNear hFar hZero hPos hStrict hDeriv).contMDiff }

/-- The genuine diffeomorphism has the literal actual map. -/
theorem normalizingDiffeomorph_apply (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (p : E2) :
    normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono p = normalizingMap f a b c d p := by
  rfl

/-- The genuine diffeomorphism has positive actual determinant, not a sign field. -/
theorem normalizingDiffeomorph_sourceJacobian_pos (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (p : E2) :
    0 < sourceJacobian (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono) p := by
  exact normalizingMap_sourceJacobian_pos f hf ha hb hab hc hc1 hd1 hEnds hBound hMono p

/-- Literal actual source-radius formula. -/
theorem normalizingMap_norm (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (p : E2) :
    ‖normalizingMap f a b c d p‖ = normalizingProfile f a b c d (‖p‖, polarCircle p) := by
  exact profileMap_norm _ (innerSlope_pos ha hd1) (normalizingProfile_zero f a b hc hc1 hd1)
    (fun _r hr z => normalizingProfile_pos f hf ha hb hab hc hc1 hd1 hEnds hBound hMono hr z) p

/-- Actual variable norm-radius equality on an entire open collar band. -/
theorem normalizingDiffeomorph_radial_collar (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    {r : ℝ} (hr : r ∈ Ioo (lowerEnd c) (upperStart d)) (z : Circle) :
    normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono (r • circlePoint z) = normLevelRadius f a b (r, z) • circlePoint z := by
  have ht := thresholds hc hc1 hd1
  have hr0 : 0 < r := ht.1.trans (ht.2.2.1.trans hr.1)
  rw [normalizingDiffeomorph_apply]
  rw [normalizingMap, profileMap_radial _ _ hr0 z]
  rw [normalizingProfile_collar f a b hc1 hd1 (r, z) hr.1.le hr.2.le]

/-- Boundary radius one is literally preserved. -/
theorem normalizingProfile_one (K : Representative) (f : E2 → E4) (_hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (_ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) (_hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (_hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (_hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (z : Circle) : normalizingProfile f a b c d (1, z) = 1 := by
  have ht := thresholds hc hc1 hd1
  rw [normalizingProfile_collar f a b hc1 hd1 (1, z) ht.2.2.2.1.le ht.2.2.2.2.1.le]
  exact normLevelRadius_one K f ha1 hb hBoundary hMono z

/-- The actual global map preserves exactly the closed disk predicate. -/
theorem normalizingMap_mem_closedD2_iff (K : Representative) (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (p : E2) : normalizingMap f a b c d p ∈ closedD2 ↔ p ∈ closedD2 := by
  simp only [closedD2, Metric.mem_closedBall, dist_zero_right]
  rw [normalizingMap_norm f hf ha hb hab hc hc1 hd1 hEnds hBound hMono]
  conv_lhs => rw [← normalizingProfile_one K f hf ha ha1 hb hab hc hc1 hd1 hBoundary hEnds hBound hMono (polarCircle p)]
  exact (normalizingProfile_strictMono f hf ha hb hab hc hc1 hd1 hEnds hBound hMono (polarCircle p)).le_iff_le

/-- Strict interior membership is exactly preserved, giving actual interior
coverage for double-point count transport. -/
theorem normalizingMap_mem_interiorD2_iff (K : Representative) (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (p : E2) : normalizingMap f a b c d p ∈ interiorD2 ↔ p ∈ interiorD2 := by
  simp only [interiorD2, Metric.mem_ball, dist_zero_right]
  rw [normalizingMap_norm f hf ha hb hab hc hc1 hd1 hEnds hBound hMono]
  conv_lhs => rw [← normalizingProfile_one K f hf ha ha1 hb hab hc hc1 hd1 hBoundary hEnds hBound hMono (polarCircle p)]
  exact (normalizingProfile_strictMono f hf ha hb hab hc hc1 hd1 hEnds hBound hMono (polarCircle p)).lt_iff_lt

/-- Literal actual closed-disk image equality, not merely source containment. -/
theorem normalizingDiffeomorph_image_closedD2 (K : Representative) (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) :
    (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono) '' closedD2 = closedD2 := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (normalizingMap_mem_closedD2_iff K f hf ha ha1 hb hab hc hc1 hd1 hBoundary hEnds hBound hMono p).mpr hp
  · intro hy
    obtain ⟨p, rfl⟩ := (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono).surjective y
    exact ⟨p, (normalizingMap_mem_closedD2_iff K f hf ha ha1 hb hab hc hc1 hd1 hBoundary hEnds hBound hMono p).mp hy, rfl⟩

/-- Literal actual open-disk image equality, including strict interior coverage. -/
theorem normalizingDiffeomorph_image_interiorD2 (K : Representative) (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) :
    (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono) '' interiorD2 = interiorD2 := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (normalizingMap_mem_interiorD2_iff K f hf ha ha1 hb hab hc hc1 hd1 hBoundary hEnds hBound hMono p).mpr hp
  · intro hy
    obtain ⟨p, rfl⟩ := (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono).surjective y
    exact ⟨p, (normalizingMap_mem_interiorD2_iff K f hf ha ha1 hb hab hc hc1 hd1 hBoundary hEnds hBound hMono p).mp hy, rfl⟩

/-- The source boundary points themselves are fixed, with no circle extension assumption. -/
theorem normalizingDiffeomorph_boundary (K : Representative) (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (z : Circle) : normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono (circlePoint z) = circlePoint z := by
  have ht := thresholds hc hc1 hd1
  have h := normalizingDiffeomorph_radial_collar f hf ha hb hab hc hc1 hd1 hEnds hBound hMono
    (show (1 : ℝ) ∈ Ioo (lowerEnd c) (upperStart d) from ⟨ht.2.2.2.1, ht.2.2.2.2.1⟩) z
  simpa only [one_smul, normLevelRadius_one K f ha1 hb hBoundary hMono z] using h

/-- The strict bound at the actual source radius a controls the whole
normalized inner disk, providing actual separation for the later angular gluing. -/
theorem normalizingDiffeomorph_core_image_norm_lt (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    {s C : ℝ} (hs : s ∈ Ioo (lowerEnd c) (upperStart d))
    (hCore : ∀ q : E2, ‖q‖ ≤ a → ‖f q‖ ≤ C) (hCs : C < s)
    (p : E2) (hp : ‖p‖ < s) : ‖f (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono p)‖ < s := by
  have ht := thresholds hc hc1 hd1
  have hsTarget : s ∈ Ioo c d :=
    ⟨(ht.2.1.trans ht.2.2.1).trans hs.1, hs.2.trans (ht.2.2.2.2.2.1.trans ht.2.2.2.2.2.2)⟩
  by_cases hp0 : p = 0
  · subst p
    change ‖f (profileMap (normalizingProfile f a b c d) (innerSlope a d) 0)‖ < s
    rw [profileMap, smul_zero]
    exact (hCore 0 (by simpa only [norm_zero] using ha.le)).trans_lt hCs
  have hPolar : polarCircle (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono p) = polarCircle p :=
    profileMap_polarCircle _ (innerSlope_pos ha hd1)
      (fun _r hr z => normalizingProfile_pos f hf ha hb hab hc hc1 hd1 hEnds hBound hMono hr z) hp0
  have hLess := normalizingProfile_strictMono f hf ha hb hab hc hc1 hd1 hEnds hBound hMono (polarCircle p) hp
  change normalizingProfile f a b c d (‖p‖, polarCircle p) <
    normalizingProfile f a b c d (s, polarCircle p) at hLess
  rw [normalizingProfile_collar f a b hc1 hd1 (s, polarCircle p) hs.1.le hs.2.le] at hLess
  have hSource : ‖normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono p‖ < normLevelRadius f a b (s, polarCircle (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono p)) := by
    rw [normalizingDiffeomorph_apply, normalizingMap_norm f hf ha hb hab hc hc1 hd1 hEnds hBound hMono]
    rw [← normalizingDiffeomorph_apply f hf ha hb hab hc hc1 hd1 hEnds hBound hMono p, hPolar]
    exact hLess
  exact image_norm_lt_level_of_source_radius_lt f hf.continuous ha hab hEnds hMono
    hCore hCs hsTarget (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono p) hSource

/-- Every old source in norm≤a has its actual inverse source strictly below the
chosen collar seam, so old coincidence sources are genuinely in the unchanged core. -/
theorem normalizingDiffeomorph_inverse_source_core (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : a ≤ b)
    (hc : 0 < c) (hc1 : c < 1) (hd1 : 1 < d)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    {s : ℝ} (hs : s ∈ Ioo (lowerEnd c) (upperStart d))
    (p : E2) (hp : ‖p‖ ≤ a) : ‖(normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono).symm p‖ < s := by
  have ht := thresholds hc hc1 hd1
  have hsTarget : s ∈ Ioo c d :=
    ⟨(ht.2.1.trans ht.2.2.1).trans hs.1, hs.2.trans (ht.2.2.2.2.2.1.trans ht.2.2.2.2.2.2)⟩
  let q : E2 := (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono).symm p
  have hImage : normalizingMap f a b c d q = p := (normalizingDiffeomorph f hf ha hb hab hc hc1 hd1 hEnds hBound hMono).apply_symm_apply p
  apply (normalizingProfile_strictMono f hf ha hb hab hc hc1 hd1 hEnds hBound hMono (polarCircle q)).lt_iff_lt.mp
  rw [normalizingProfile_collar f a b hc1 hd1 (s, polarCircle q) hs.1.le hs.2.le]
  have hSmall : normalizingProfile f a b c d (‖q‖, polarCircle q) ≤ a := by
    rw [← normalizingMap_norm f hf ha hb hab hc hc1 hd1 hEnds hBound hMono q, hImage]
    exact hp
  exact hSmall.trans_lt (normLevelRadius_spec_on_target f hf.continuous hab hEnds hsTarget (polarCircle q)).1.1

end KnotHolonomy.Geometry.NeatDiskNormalizingReparametrization










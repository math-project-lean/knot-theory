import KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointLocalization
import Mathlib.Basic.Real.Sign

/-!
# Actual shrinking-source radial separation at a normalized cusp

Uniform weighted first-coordinate estimates at the two fixed unit source
signs are converted into quadratic bounds for the actual centered movie.
These estimates separate a shrinking inner source window from a larger
shrinking exterior window. They do not replace far-source critical-fibre
isolation or construct a global Diagram attachment.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspRadialSeparation

open Reidemeister CuspBlowup

/-- The actual first coordinate relative to the cusp's moving center. -/
def centeredX (γ : ℝ × ℝ → Plane) (t s : ℝ) : ℝ := γ (t, s) 0 - γ (t, 0) 0

/-- The actual normalized centered plane point in the scale-delta frame. -/
def normalizedPoint (γ : ℝ × ℝ → Plane) (δ t s : ℝ) : Plane :=
  ![centeredX γ t s / δ^2, (γ (t, s) 1 - γ (t, 0) 1) / δ^3]

theorem abs_mul_realSign (s : ℝ) : |s| * Real.sign s = s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [abs_of_neg hs, Real.sign_of_neg hs]
    ring
  · simp
  · rw [abs_of_pos hs, Real.sign_of_pos hs]
    simp

/-- Exact actual radial re-expression. Only a pointwise sign is used;
no smoothness or continuity of the sign function is required. -/
theorem centeredX_weighted_identity {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (t s : ℝ) (hs : s ≠ 0) :
    centeredX γ t s = s^2 * weightedFamily γ (|s|, t/s^2, Real.sign s) 0 := by
  have ht : s^2 * (t/s^2) = t := by
    field_simp
  have h := weightedFamily_x_mul hγ |s| (t/s^2) (Real.sign s)
  rw [sq_abs, ht, abs_mul_realSign] at h
  exact h.symm

/-- The actual normalized centered point is precisely the existing weighted
family at every nonzero scale, even for source parameters outside the core. -/
theorem normalizedPoint_eq_weighted {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (δ t s : ℝ) (hδ : δ ≠ 0) :
    normalizedPoint γ δ t s = weightedFamily γ (δ, t/δ^2, s/δ) := by
  have ht : δ^2 * (t/δ^2) = t := by field_simp
  have hs : δ * (s/δ) = s := by field_simp
  have h := weightedFamily_division hγ δ (t/δ^2) (s/δ) hδ
  rw [ht, hs] at h
  exact h.symm

/-- Actual first-coordinate closeness at one fixed unit source sign, uniform
on the entire compact normalized event-time interval. -/
theorem exists_unit_first_coordinate_bound {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (ε : ℝ) (hε : ε^2 = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ τ, |τ| ≤ 1/4 →
      |weightedFamily γ (δ, τ, ε) 0 - 1| < 1/4 := by
  have hc : Continuous (fun q : ℝ × ℝ => |weightedFamily γ (q.1, q.2, ε) 0 - 1|) :=
    (((continuous_apply 0).comp ((weightedFamily_contDiff hγ.smooth).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).sub continuous_const).abs
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (-(1/4) : ℝ) (1/4),
      |weightedFamily γ (δ, τ, ε) 0 - 1| < 1/4 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro τ hτ
    apply hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    simp only [weightedFamily_zero hγ, Matrix.cons_val_zero, hε, sub_self, abs_zero]
    norm_num
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r, hr, fun δ hδ τ hτ => hball (by simpa using hδ) τ (abs_le.mp hτ)⟩

/-- Quantitative actual centered x estimates in a shrinking weighted cusp
window, derived from the two fixed unit signs and the exact quotient identity. -/
theorem exists_centered_quadratic_bounds {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s, 0 < |s| → |s| < r → ∀ t, |t| ≤ s^2/4 →
      (3/4)*s^2 ≤ centeredX γ t s ∧ centeredX γ t s ≤ (5/4)*s^2 := by
  obtain ⟨rp, hrp, hp⟩ := exists_unit_first_coordinate_bound hγ 1 (by norm_num)
  obtain ⟨rn, hrn, hn⟩ := exists_unit_first_coordinate_bound hγ (-1) (by norm_num)
  refine ⟨min rp rn, lt_min hrp hrn, ?_⟩
  intro s hs hsr t ht
  have hsne : s ≠ 0 := abs_pos.mp hs
  have hsq : 0 < s^2 := sq_pos_of_ne_zero hsne
  have hτ : |t/s^2| ≤ 1/4 := by
    rw [abs_div, abs_of_pos hsq]
    apply (div_le_iff₀ hsq).mpr
    linarith
  have hb : |weightedFamily γ (|s|, t/s^2, Real.sign s) 0 - 1| < 1/4 := by
    rcases Real.sign_apply_eq_of_ne_zero s hsne with hsign | hsign
    · rw [hsign]
      exact hn |s| (by simpa only [abs_abs] using hsr.trans_le (min_le_right _ _)) _ hτ
    · rw [hsign]
      exact hp |s| (by simpa only [abs_abs] using hsr.trans_le (min_le_left _ _)) _ hτ
  have hl : 3/4 ≤ weightedFamily γ (|s|, t/s^2, Real.sign s) 0 := by
    linarith [(abs_lt.mp hb).1]
  have hu : weightedFamily γ (|s|, t/s^2, Real.sign s) 0 ≤ 5/4 := by
    linarith [(abs_lt.mp hb).2]
  rw [centeredX_weighted_identity hγ t s hsne]
  constructor
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hl (sq_nonneg s)
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu (sq_nonneg s)

/-- The actual near-event exterior at source radius at least 30 delta has
centered x at least 675 delta². No neighboring-strand isolation is assumed. -/
theorem exists_outer_thirty_lower_bound {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → ∀ t, |t| ≤ δ^2/4 → ∀ s,
      30*δ ≤ |s| → |s| < r → 675*δ^2 ≤ centeredX γ t s := by
  obtain ⟨r, hr, hb⟩ := exists_centered_quadratic_bounds hγ
  refine ⟨r, hr, ?_⟩
  intro δ hδ t ht s hs hsr
  have hsp : 0 < |s| := by linarith
  have hsq : (30*δ)^2 ≤ s^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (by linarith : 0 ≤ 30*δ) (abs_nonneg s)).mpr hs
  have htime : |t| ≤ s^2/4 := by nlinarith [sq_nonneg δ]
  have hx := (hb s hsp hsr t htime).1
  nlinarith

/-- At source radius at least 10 delta the actual normalized centered x is
at least 75, well beyond the literal model disk's first-coordinate range. -/
theorem exists_outer_ten_normalized_lower_bound {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → ∀ t, |t| ≤ δ^2/4 → ∀ s,
      10*δ ≤ |s| → |s| < r → 75 ≤ normalizedPoint γ δ t s 0 := by
  obtain ⟨r, hr, hb⟩ := exists_centered_quadratic_bounds hγ
  refine ⟨r, hr, ?_⟩
  intro δ hδ t ht s hs hsr
  have hsp : 0 < |s| := by linarith
  have hsq : (10*δ)^2 ≤ s^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (by linarith : 0 ≤ 10*δ) (abs_nonneg s)).mpr hs
  have htime : |t| ≤ s^2/4 := by nlinarith [sq_nonneg δ]
  have hx := (hb s hsp hsr t htime).1
  change 75 ≤ centeredX γ t s / δ^2
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  nlinarith

theorem not_mem_modelDisk_of_first_gt_five {p : Plane} (hp : 5 < p 0) : p ∉ modelDisk := by
  intro hmem
  change p 0^2 + p 1^2 < 25 at hmem
  have hsq : 25 < p 0^2 := by nlinarith [sq_nonneg (p 0 - 5)]
  nlinarith [sq_nonneg (p 1)]

/-- Actual no-entry into the fixed normalized RI disk on the near-event
source annulus 10 delta ≤ |s| < r. Far-source isolation remains separate. -/
theorem exists_outer_ten_disk_exclusion {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → ∀ t, |t| ≤ δ^2/4 → ∀ s,
      10*δ ≤ |s| → |s| < r → normalizedPoint γ δ t s ∉ modelDisk := by
  obtain ⟨r, hr, hb⟩ := exists_outer_ten_normalized_lower_bound hγ
  exact ⟨r, hr, fun δ hδ t ht s hs hsr =>
    not_mem_modelDisk_of_first_gt_five (by linarith [hb δ hδ t ht s hs hsr])⟩

/-- General actual outer-source estimate for any fixed multiple at least one
of the blow-up scale. Its radius comes from the proved quadratic estimate. -/
theorem exists_outer_scaled_lower_bound {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (m : ℝ) (hm : 1 ≤ m) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → ∀ t, |t| ≤ δ^2/4 → ∀ s,
      m*δ ≤ |s| → |s| < r → (3/4)*m^2*δ^2 ≤ centeredX γ t s := by
  obtain ⟨r, hr, hb⟩ := exists_centered_quadratic_bounds hγ
  refine ⟨r, hr, ?_⟩
  intro δ hδ t ht s hs hsr
  have hmδ : δ ≤ m*δ := by nlinarith
  have hδs : δ ≤ |s| := hmδ.trans hs
  have hsp : 0 < |s| := hδ.trans_le hδs
  have hδsq : δ^2 ≤ s^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hδ.le (abs_nonneg s)).mpr hδs
  have hsq : (m*δ)^2 ≤ s^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (by nlinarith : 0 ≤ m*δ) (abs_nonneg s)).mpr hs
  have htime : |t| ≤ s^2/4 := by nlinarith
  have hx := (hb s hsp hsr t htime).1
  nlinarith

/-- The actual exterior at source radius at least 20 delta lies beyond
centered x=300 delta², matching the physical correction support at 15 delta. -/
theorem exists_outer_twenty_lower_bound {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → ∀ t, |t| ≤ δ^2/4 → ∀ s,
      20*δ ≤ |s| → |s| < r → 300*δ^2 ≤ centeredX γ t s := by
  obtain ⟨r, hr, hb⟩ := exists_outer_scaled_lower_bound hγ 20 (by norm_num)
  refine ⟨r, hr, ?_⟩
  intro δ hδ t ht s hs hsr
  have hx := hb δ hδ t ht s hs hsr
  nlinarith

/-- A coordinate margin at scale zero gives a uniform actual first-coordinate
bound for BOTH original-to-localized and annular homotopies. Only their proved
scale-zero first coordinates u² are used, on an explicit compact window. -/
theorem exists_inner_first_coordinate_bound_on_window {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (U B : ℝ) (hU : 0 ≤ U) (hB : U^2 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      ∀ τ, |τ| ≤ 1/4 → ∀ u, |u| ≤ U →
        CuspEndpointLocalization.homotopy γ (δ, l, τ, u) 0 < B ∧
        CuspTimeLocalization.interpolation γ (δ, l, τ, u) 0 < B := by
  have hJ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => CuspEndpointLocalization.homotopy γ q 0) :=
    (continuous_apply 0).comp (CuspEndpointLocalization.homotopy_contDiff hγ.smooth).continuous
  have hH : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => CuspTimeLocalization.interpolation γ q 0) :=
    (continuous_apply 0).comp (CuspTimeLocalization.interpolation_contDiff hγ.smooth).continuous
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-(1/4) : ℝ) (1/4) ×ˢ Icc (-U) U),
        CuspEndpointLocalization.homotopy γ (δ, z) 0 < B ∧
        CuspTimeLocalization.interpolation γ (δ, z) 0 < B := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    rintro ⟨l, τ, u⟩ hmem
    have hu : |u| ≤ U := abs_le.mpr hmem.2.2
    have hsq : u^2 ≤ U^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg u) hU).mpr hu
    have hJ0 : CuspEndpointLocalization.homotopy γ (0, l, τ, u) 0 < B := by
      rw [CuspEndpointLocalization.homotopy_zero hγ]
      exact hsq.trans_lt hB
    have hH0 : CuspTimeLocalization.interpolation γ (0, l, τ, u) 0 < B := by
      rw [CuspTimeLocalization.interpolation_zero hγ]
      exact hsq.trans_lt hB
    filter_upwards [hJ.continuousAt.preimage_mem_nhds (Iio_mem_nhds hJ0),
      hH.continuousAt.preimage_mem_nhds (Iio_mem_nhds hH0)] with q hqJ hqH
    exact ⟨hqJ, hqH⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r, hr, fun δ hδ l hl τ hτ u hu =>
    hball (by simpa using hδ) (l, τ, u) ⟨hl, abs_le.mp hτ, abs_le.mp hu⟩⟩

/-- Actual inner correction support |u|≤15 has first coordinate strictly
below 250 uniformly throughout both homotopies and normalized endpoint times. -/
theorem exists_inner_fifteen_first_bound {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      ∀ τ, |τ| ≤ 1/4 → ∀ u, |u| ≤ 15 →
        CuspEndpointLocalization.homotopy γ (δ, l, τ, u) 0 < 250 ∧
        CuspTimeLocalization.interpolation γ (δ, l, τ, u) 0 < 250 :=
  exists_inner_first_coordinate_bound_on_window hγ 15 250 (by norm_num) (by norm_num)

/-- The larger |u|≤20 window has the optional first-coordinate bound 500. -/
theorem exists_inner_twenty_first_bound {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      ∀ τ, |τ| ≤ 1/4 → ∀ u, |u| ≤ 20 →
        CuspEndpointLocalization.homotopy γ (δ, l, τ, u) 0 < 500 ∧
        CuspTimeLocalization.interpolation γ (δ, l, τ, u) 0 < 500 :=
  exists_inner_first_coordinate_bound_on_window hγ 20 500 (by norm_num) (by norm_num)

/-- Reconstruct an actual scaled plane point in one common moving-center
frame. Mixed-collision comparisons use this SAME frame for both source regions. -/
def physicalPoint (γ : ℝ × ℝ → Plane) (δ t : ℝ) (p : Plane) : Plane :=
  ![γ (t, 0) 0 + δ^2*p 0, γ (t, 0) 1 + δ^3*p 1]

/-- A proved first-coordinate gap excludes an actual collision in the common
physical frame. No geometry of the second coordinate is required. -/
theorem physicalPoint_ne_of_xgap {γ : ℝ × ℝ → Plane} {δ t s : ℝ} {p : Plane}
    (hδ : 0 < δ) (hp : p 0 < 250) (hs : 300*δ^2 ≤ centeredX γ t s) :
    physicalPoint γ δ t p ≠ γ (t, s) := by
  intro heq
  have hx : γ (t, 0) 0 + δ^2*p 0 = γ (t, s) 0 := congrFun heq 0
  have hc : centeredX γ t s = δ^2*p 0 := by dsimp [centeredX]; linarith
  have hm := mul_lt_mul_of_pos_left hp (sq_pos_of_pos hδ)
  rw [hc] at hs
  nlinarith [sq_pos_of_pos hδ]

/-- Actual shrinking 15-delta / 20-delta source separation for both endpoint
homotopies, uniformly in lambda and normalized time. The source bound |s|<r
is essential; far-source critical-fibre isolation is still needed separately. -/
theorem exists_inner_fifteen_outer_twenty_separation {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → δ < r → ∀ t, |t| ≤ δ^2/4 →
      ∀ l ∈ Icc (0 : ℝ) 1, ∀ τ, |τ| ≤ 1/4 → ∀ u, |u| ≤ 15 → ∀ s,
        20*δ ≤ |s| → |s| < r →
          physicalPoint γ δ t (CuspEndpointLocalization.homotopy γ (δ, l, τ, u)) ≠ γ (t, s) ∧
          physicalPoint γ δ t (CuspTimeLocalization.interpolation γ (δ, l, τ, u)) ≠ γ (t, s) := by
  obtain ⟨ro, hro, ho⟩ := exists_outer_twenty_lower_bound hγ
  obtain ⟨ri, hri, hi⟩ := exists_inner_fifteen_first_bound hγ
  refine ⟨min ro ri, lt_min hro hri, ?_⟩
  intro δ hδ hδr t ht l hl τ hτ u hu s hs hsr
  have hinner := hi δ (by simpa only [abs_of_pos hδ] using hδr.trans_le (min_le_right _ _))
    l hl τ hτ u hu
  have houter := ho δ hδ t ht s hs (hsr.trans_le (min_le_left _ _))
  exact ⟨physicalPoint_ne_of_xgap hδ hinner.1 houter,
    physicalPoint_ne_of_xgap hδ hinner.2 houter⟩

/-- Time-zero exterior version, suited to the annular stage whose outer
critical curve is exactly frozen. The comparisons remain actual plane points. -/
theorem exists_inner_fifteen_outer_twenty_separation_zero {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → δ < r →
      ∀ l ∈ Icc (0 : ℝ) 1, ∀ τ, |τ| ≤ 1/4 → ∀ u, |u| ≤ 15 → ∀ s,
        20*δ ≤ |s| → |s| < r →
          physicalPoint γ δ 0 (CuspEndpointLocalization.homotopy γ (δ, l, τ, u)) ≠ γ (0, s) ∧
          physicalPoint γ δ 0 (CuspTimeLocalization.interpolation γ (δ, l, τ, u)) ≠ γ (0, s) := by
  obtain ⟨r, hr, hb⟩ := exists_inner_fifteen_outer_twenty_separation hγ
  exact ⟨r, hr, fun δ hδ hδr => hb δ hδ hδr 0 (by norm_num; positivity)⟩

/-- Uniform actual first-coordinate closeness to u² for both modifications,
with an arbitrary positive error margin on a fixed compact source window. -/
theorem exists_inner_first_coordinate_error {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (U e : ℝ) (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      ∀ τ, |τ| ≤ 1/4 → ∀ u, |u| ≤ U →
        |CuspEndpointLocalization.homotopy γ (δ, l, τ, u) 0 - u^2| < e ∧
        |CuspTimeLocalization.interpolation γ (δ, l, τ, u) 0 - u^2| < e := by
  have hJ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
      |CuspEndpointLocalization.homotopy γ q 0 - q.2.2.2^2|) :=
    (((continuous_apply 0).comp (CuspEndpointLocalization.homotopy_contDiff hγ.smooth).continuous).sub
      (continuous_snd.snd.snd.pow 2)).abs
  have hH : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
      |CuspTimeLocalization.interpolation γ q 0 - q.2.2.2^2|) :=
    (((continuous_apply 0).comp (CuspTimeLocalization.interpolation_contDiff hγ.smooth).continuous).sub
      (continuous_snd.snd.snd.pow 2)).abs
  have hn : ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-(1/4) : ℝ) (1/4) ×ˢ Icc (-U) U),
        |CuspEndpointLocalization.homotopy γ (δ, z) 0 - z.2.2^2| < e ∧
        |CuspTimeLocalization.interpolation γ (δ, z) 0 - z.2.2^2| < e := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    rintro ⟨l, τ, u⟩ hmem
    have hJ0 : |CuspEndpointLocalization.homotopy γ (0, l, τ, u) 0 - u^2| < e := by
      simp only [CuspEndpointLocalization.homotopy_zero hγ, CuspEndpointLocalization.model,
        Matrix.cons_val_zero, sub_self, abs_zero]
      exact he
    have hH0 : |CuspTimeLocalization.interpolation γ (0, l, τ, u) 0 - u^2| < e := by
      simp only [CuspTimeLocalization.interpolation_zero hγ, riTemplate,
        Matrix.cons_val_zero, sub_self, abs_zero]
      exact he
    filter_upwards [hJ.continuousAt.preimage_mem_nhds (Iio_mem_nhds hJ0),
      hH.continuousAt.preimage_mem_nhds (Iio_mem_nhds hH0)] with q hqJ hqH
    exact ⟨hqJ, hqH⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨r, hr, fun δ hδ l hl τ hτ u hu =>
    hball (by simpa using hδ) (l, τ, u) ⟨hl, abs_le.mp hτ, abs_le.mp hu⟩⟩

/-- The MODIFIED source annulus 10≤|u|≤20 also avoids the fixed model disk,
not only the raw actual exterior. This supplies the transition-zone part of
near-cusp no-other-strands for either original-to-localized or annular stages. -/
theorem exists_modified_annulus_disk_exclusion {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      ∀ τ, |τ| ≤ 1/4 → ∀ u, 10 ≤ |u| → |u| ≤ 20 →
        CuspEndpointLocalization.homotopy γ (δ, l, τ, u) ∉ modelDisk ∧
        CuspTimeLocalization.interpolation γ (δ, l, τ, u) ∉ modelDisk := by
  obtain ⟨r, hr, hb⟩ := exists_inner_first_coordinate_error hγ 20 25 (by norm_num)
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl τ hτ u hu10 hu20
  have hx := hb δ hδ l hl τ hτ u hu20
  have hsq : 100 ≤ u^2 := by
    have hh := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 10) (abs_nonneg u)).mpr hu10
    simpa only [sq_abs, show (10 : ℝ)^2 = 100 by norm_num] using hh
  exact ⟨not_mem_modelDisk_of_first_gt_five (by linarith [(abs_lt.mp hx.1).1]),
    not_mem_modelDisk_of_first_gt_five (by linarith [(abs_lt.mp hx.2).1])⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspRadialSeparation




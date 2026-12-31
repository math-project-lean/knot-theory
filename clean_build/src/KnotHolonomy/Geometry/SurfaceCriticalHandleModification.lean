import KnotHolonomy.Geometry.SurfaceNativeBandProduct
import KnotHolonomy.Geometry.StandardDiskManifold
import KnotHolonomy.Family.KnotBoundaryTorus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Actual single-critical surface modification

The surface carrier and native half-plane atlas remain unchanged. The construction
uses one actual signed Morse chart and arbitrarily small compactly supported
modifications. No genus, handle-decomposition, atlas or flow certificate is input.
This module does not assert the later global sublevel surgery diffeomorphism.
-/
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Geometry.SurfaceCriticalHandleModification
open SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularLevelFlow SurfaceRegularLevelAtlas

local instance circle_finrank_fact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  Complex.finrank_real_complex_fact

/-- Odd smooth slope with exact constant tails. -/
def transitionSlope (η t : ℝ) : ℝ :=
  2 * Real.smoothTransition ((t + η) / (2 * η)) - 1

/-- A genuine primitive of the smooth transition slope. -/
def smoothAbs (η t : ℝ) : ℝ :=
  η + ∫ s in η..t, transitionSlope η s

/-- Exact-flat smooth maximum, preserving both unsmoothed tails. -/
def smoothMax (η x y : ℝ) : ℝ :=
  (x + y + smoothAbs η (x - y)) / 2

private theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h₀ := (Real.smoothTransition.pos_denom x).ne'
  have h₁ : expNegInvGlue (1 - x) + expNegInvGlue x ≠ 0 := by
    simpa only [add_comm] using h₀
  have he : 1 - (1 - x) = x := by ring
  simp only [Real.smoothTransition, he]
  field_simp [h₀, h₁]
  ring

@[fun_prop] theorem transitionSlope_contDiff (η : ℝ) :
    ContDiff ℝ ∞ (transitionSlope η) := by
  unfold transitionSlope
  fun_prop

theorem transitionSlope_bounds (η t : ℝ) :
    -1 ≤ transitionSlope η t ∧ transitionSlope η t ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg ((t + η) / (2 * η))
  have h₁ := Real.smoothTransition.le_one ((t + η) / (2 * η))
  dsimp only [transitionSlope]
  constructor <;> linarith

private theorem transitionSlope_odd (η : ℝ) (hη : 0 < η) (t : ℝ) :
    transitionSlope η (-t) = -transitionSlope η t := by
  have he : (-t + η) / (2 * η) = 1 - (t + η) / (2 * η) := by
    field_simp [hη.ne']
    ring
  simp only [transitionSlope, he, smoothTransition_one_sub]
  ring

private theorem transitionSlope_zero (η : ℝ) (hη : 0 < η) :
    transitionSlope η 0 = 0 := by
  have h := transitionSlope_odd η hη 0
  simp only [neg_zero] at h
  linarith

private theorem transitionSlope_monotone (η : ℝ) (hη : 0 < η) :
    Monotone (transitionSlope η) := by
  intro x y hxy
  have he : (x + η) / (2 * η) ≤ (y + η) / (2 * η) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h := Real.smoothTransition.monotone he
  dsimp only [transitionSlope]
  linarith

private theorem transitionSlope_nonneg (η : ℝ) (hη : 0 < η)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ transitionSlope η t := by
  have h := transitionSlope_monotone η hη ht
  rwa [transitionSlope_zero η hη] at h

private theorem transitionSlope_one (η : ℝ) (hη : 0 < η)
    {t : ℝ} (ht : η ≤ t) : transitionSlope η t = 1 := by
  have he : 1 ≤ (t + η) / (2 * η) :=
    (le_div_iff₀ (by positivity : 0 < 2 * η)).mpr (by linarith)
  simp only [transitionSlope, Real.smoothTransition.one_of_one_le he]
  norm_num

theorem smoothAbs_hasDerivAt (η t : ℝ) :
    HasDerivAt (smoothAbs η) (transitionSlope η t) t := by
  have hc := (transitionSlope_contDiff η).continuous
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable η t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert (hasDerivAt_const t η).add hi using 1 <;> first | rfl | simp

@[fun_prop] theorem smoothAbs_contDiff (η : ℝ) :
    ContDiff ℝ ∞ (smoothAbs η) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (smoothAbs_hasDerivAt η t).differentiableAt, ?_⟩
  have he : deriv (smoothAbs η) = transitionSlope η :=
    funext fun t => (smoothAbs_hasDerivAt η t).deriv
  rw [he]
  exact transitionSlope_contDiff η

@[fun_prop] theorem smoothMax_contDiff (η : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => smoothMax η z.1 z.2) := by
  exact ((contDiff_fst.add contDiff_snd).add
    ((smoothAbs_contDiff η).comp (contDiff_fst.sub contDiff_snd))).div_const 2

private theorem slope_integral_symmetric (η : ℝ) (hη : 0 < η) :
    (∫ s in (-η)..η, transitionSlope η s) = 0 := by
  have he : (fun s : ℝ => transitionSlope η (-s)) =
      fun s => -transitionSlope η s :=
    funext (transitionSlope_odd η hη)
  have hi := intervalIntegral.integral_comp_neg
    (f := transitionSlope η) (a := -η) (b := η)
  rw [he, intervalIntegral.integral_neg] at hi
  simp only [neg_neg] at hi
  linarith

theorem smoothAbs_even (η : ℝ) (hη : 0 < η) (t : ℝ) :
    smoothAbs η (-t) = smoothAbs η t := by
  have he : (fun s : ℝ => transitionSlope η (-s)) =
      fun s => -transitionSlope η s :=
    funext (transitionSlope_odd η hη)
  have hc := (transitionSlope_contDiff η).continuous
  have hi := intervalIntegral.integral_comp_neg
    (f := transitionSlope η) (a := η) (b := -t)
  rw [he, intervalIntegral.integral_neg] at hi
  simp only [neg_neg] at hi
  have hsym := intervalIntegral.integral_symm
    (f := transitionSlope η) (μ := volume) (-η) t
  have hj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-η) η) (hc.intervalIntegrable η t)
  rw [slope_integral_symmetric η hη, zero_add] at hj
  dsimp only [smoothAbs]
  linarith

private theorem smoothAbs_right_tail (η : ℝ) (hη : 0 < η)
    {t : ℝ} (ht : η ≤ t) : smoothAbs η t = t := by
  have he : (∫ s in η..t, transitionSlope η s) = ∫ _ in η..t, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc η t := by simpa only [uIcc_of_le ht] using hs
    exact transitionSlope_one η hη hs'.1
  rw [smoothAbs, he, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  ring

theorem smoothAbs_eq_abs (η : ℝ) (hη : 0 < η) {t : ℝ}
    (ht : η ≤ |t|) : smoothAbs η t = |t| := by
  by_cases h₀ : 0 ≤ t
  · rw [abs_of_nonneg h₀] at ht ⊢
    exact smoothAbs_right_tail η hη ht
  · have hn : 0 ≤ -t := le_of_lt (neg_pos.mpr (lt_of_not_ge h₀))
    have habs : |t| = -t := abs_of_neg (lt_of_not_ge h₀)
    rw [habs] at ht ⊢
    rw [← smoothAbs_even η hη t]
    exact smoothAbs_right_tail η hη ht

private theorem smoothAbs_bounds_nonneg (η : ℝ) (hη : 0 < η)
    {t : ℝ} (ht : 0 ≤ t) : t ≤ smoothAbs η t ∧ smoothAbs η t ≤ t + η := by
  by_cases hηt : η ≤ t
  · rw [smoothAbs_right_tail η hη hηt]
    constructor <;> linarith
  · have htη : t ≤ η := le_of_lt (lt_of_not_ge hηt)
    have hc := (transitionSlope_contDiff η).continuous
    have hl : 0 ≤ ∫ s in t..η, transitionSlope η s :=
      intervalIntegral.integral_nonneg htη
        (fun s hs => transitionSlope_nonneg η hη (ht.trans hs.1))
    have hu := intervalIntegral.integral_mono_on (μ := volume) htη
      (hc.intervalIntegrable t η) (continuous_const.intervalIntegrable t η)
      (fun s _ => (transitionSlope_bounds η s).2)
    have hs := intervalIntegral.integral_symm (f := transitionSlope η) (μ := volume) t η
    rw [intervalIntegral.integral_const] at hu
    simp only [smul_eq_mul, mul_one] at hu
    dsimp only [smoothAbs]
    constructor <;> linarith

theorem smoothAbs_bounds (η : ℝ) (hη : 0 < η) (t : ℝ) :
    |t| ≤ smoothAbs η t ∧ smoothAbs η t ≤ |t| + η := by
  by_cases ht : 0 ≤ t
  · simpa only [abs_of_nonneg ht] using smoothAbs_bounds_nonneg η hη ht
  · have hn : 0 ≤ -t := le_of_lt (neg_pos.mpr (lt_of_not_ge ht))
    have h := smoothAbs_bounds_nonneg η hη hn
    simpa only [smoothAbs_even η hη t, abs_of_neg (lt_of_not_ge ht)] using h


theorem smoothMax_bounds (η : ℝ) (hη : 0 < η) (x y : ℝ) :
    max x y ≤ smoothMax η x y ∧ smoothMax η x y ≤ max x y + η / 2 := by
  have h := smoothAbs_bounds η hη (x - y)
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy]
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    dsimp only [smoothMax]
    constructor <;> linarith
  · rw [max_eq_left hyx]
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h
    dsimp only [smoothMax]
    constructor <;> linarith

theorem smoothMax_eq_max (η : ℝ) (hη : 0 < η) (x y : ℝ)
    (ht : η ≤ |x - y|) : smoothMax η x y = max x y := by
  rw [smoothMax, smoothAbs_eq_abs η hη ht]
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring

theorem smoothMax_hasDerivAt_left (η x y : ℝ) :
    HasDerivAt (fun s => smoothMax η s y)
      ((1 + transitionSlope η (x - y)) / 2) x := by
  have hi := hasDerivAt_id x
  have h₁ := (smoothAbs_hasDerivAt η (x - y)).comp x (hi.sub_const y)
  convert ((hi.add_const y).add h₁).div_const 2 using 1 <;>
    simp [smoothMax, Function.comp_def]

theorem smoothMax_hasDerivAt_right (η x y : ℝ) :
    HasDerivAt (fun s => smoothMax η x s)
      ((1 - transitionSlope η (x - y)) / 2) y := by
  have hi := hasDerivAt_id y
  have h₀ := (hasDerivAt_const y x).sub hi
  have h₁ := (smoothAbs_hasDerivAt η (x - y)).comp y h₀
  convert ((hasDerivAt_const y x).add hi).add h₁ |>.div_const 2 using 1 <;>
    simp [smoothMax, Function.comp_def, sub_eq_add_neg]

theorem smoothMax_contract (η : ℝ) (hη : 0 < η) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => smoothMax η z.1 z.2) ∧
    (∀ x y : ℝ, max x y ≤ smoothMax η x y ∧
      smoothMax η x y ≤ max x y + η / 2) ∧
    (∀ x y : ℝ, η ≤ |x - y| → smoothMax η x y = max x y) ∧
    (∀ x y : ℝ, HasDerivAt (fun s => smoothMax η s y)
      ((1 + (2 * Real.smoothTransition ((x - y + η) / (2 * η)) - 1)) / 2) x) ∧
    (∀ x y : ℝ, HasDerivAt (fun s => smoothMax η x s)
      ((1 - (2 * Real.smoothTransition ((x - y + η) / (2 * η)) - 1)) / 2) y) :=
  ⟨smoothMax_contDiff η, smoothMax_bounds η hη, smoothMax_eq_max η hη,
    smoothMax_hasDerivAt_left η, smoothMax_hasDerivAt_right η⟩

/-- Exact-plateau compact cutoff. -/
def χ (s : ℝ) : ℝ := 1 - Real.smoothTransition (s - 1)
/-- Square height of the rounded saddle boundary. -/
def B (ε u : ℝ) : ℝ := smoothMax (ε / 4) (u ^ 2 - ε) ε
/-- Actual saddle height increment before vertical localization. -/
def μ (ε w : ℝ) : ℝ := smoothMax (ε / 4) (w - ε) ε - (w - ε)

@[fun_prop] theorem χ_contDiff : ContDiff ℝ ∞ χ := by
  unfold χ
  fun_prop

@[fun_prop] theorem B_contDiff (ε : ℝ) : ContDiff ℝ ∞ (B ε) := by
  change ContDiff ℝ ∞ ((fun z : ℝ × ℝ => smoothMax (ε / 4) z.1 z.2) ∘
    fun u : ℝ => (u ^ 2 - ε, ε))
  apply (smoothMax_contDiff (ε / 4)).comp
  fun_prop

@[fun_prop] theorem μ_contDiff (ε : ℝ) : ContDiff ℝ ∞ (μ ε) := by
  change ContDiff ℝ ∞ (fun w : ℝ =>
    ((fun z : ℝ × ℝ => smoothMax (ε / 4) z.1 z.2) ∘
      fun u : ℝ => (u - ε, ε)) w - (w - ε))
  apply ContDiff.sub
  · apply (smoothMax_contDiff (ε / 4)).comp
    fun_prop
  · fun_prop

theorem χ_bounds (s : ℝ) : 0 ≤ χ s ∧ χ s ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg (s - 1)
  have h₁ := Real.smoothTransition.le_one (s - 1)
  dsimp only [χ]
  constructor <;> linarith

theorem χ_one {s : ℝ} (hs : s ≤ 1) : χ s = 1 := by
  simp [χ, Real.smoothTransition.zero_of_nonpos (by linarith : s - 1 ≤ 0)]

theorem χ_zero {s : ℝ} (hs : 2 ≤ s) : χ s = 0 := by
  simp [χ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - 1)]

theorem μ_lower_tail (ε : ℝ) (hε : 0 < ε) {w : ℝ}
    (hw : w ≤ 7 * ε / 4) : μ ε w = 2 * ε - w := by
  have hη : 0 < ε / 4 := by positivity
  have hgap : ε / 4 ≤ |(w - ε) - ε| := by
    rw [abs_of_nonpos (by linarith : (w - ε) - ε ≤ 0)]
    linarith
  rw [μ, smoothMax_eq_max (ε / 4) hη (w - ε) ε hgap,
    max_eq_right (by linarith : w - ε ≤ ε)]
  ring

theorem μ_upper_tail (ε : ℝ) (hε : 0 < ε) {w : ℝ}
    (hw : 9 * ε / 4 ≤ w) : μ ε w = 0 := by
  have hη : 0 < ε / 4 := by positivity
  have hgap : ε / 4 ≤ |(w - ε) - ε| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ (w - ε) - ε)]
    linarith
  rw [μ, smoothMax_eq_max (ε / 4) hη (w - ε) ε hgap,
    max_eq_left (by linarith : ε ≤ w - ε)]
  ring

theorem μ_hasDerivAt (ε w : ℝ) :
    HasDerivAt (μ ε)
      (((1 + transitionSlope (ε / 4) ((w - ε) - ε)) / 2) - 1) w := by
  have hi := (hasDerivAt_id w).sub_const ε
  have h := (smoothMax_hasDerivAt_left (ε / 4) (w - ε) ε).comp w hi
  convert h.sub hi using 1 <;> first | rfl | simp

theorem μ_deriv_bounds (ε w : ℝ) : -1 ≤ deriv (μ ε) w ∧ deriv (μ ε) w ≤ 0 := by
  rw [(μ_hasDerivAt ε w).deriv]
  have h := transitionSlope_bounds (ε / 4) ((w - ε) - ε)
  constructor <;> linarith

private theorem μ_antitone (ε : ℝ) : Antitone (μ ε) :=
  antitone_of_deriv_nonpos (fun w => (μ_hasDerivAt ε w).differentiableAt)
    (fun w => (μ_deriv_bounds ε w).2)

theorem μ_bounds (ε : ℝ) (hε : 0 < ε) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ μ ε w ∧ μ ε w ≤ 2 * ε := by
  have hMax := (smoothMax_bounds (ε / 4) (by positivity) (w - ε) ε).1
  have hLeft := le_max_left (w - ε) ε
  have hAnti := μ_antitone ε hw
  rw [μ_lower_tail ε hε (by positivity : (0 : ℝ) ≤ 7 * ε / 4)] at hAnti
  constructor
  · dsimp only [μ]
    linarith
  · simpa only [sub_zero] using hAnti

theorem B_eq_add (ε u : ℝ) : B ε u = u ^ 2 - ε + μ ε (u ^ 2) := by
  dsimp only [B, μ]
  ring

theorem B_bounds (ε : ℝ) (hε : 0 < ε) (u : ℝ) :
    ε ≤ B ε u ∧ (u ^ 2 + ε) / 3 ≤ B ε u ∧ B ε u ≤ u ^ 2 + ε := by
  have hMax := (smoothMax_bounds (ε / 4) (by positivity) (u ^ 2 - ε) ε).1
  have h₀ := le_max_left (u ^ 2 - ε) ε
  have h₁ := le_max_right (u ^ 2 - ε) ε
  have hμ := μ_bounds ε hε (sq_nonneg u)
  have he := B_eq_add ε u
  have hB₀ : u ^ 2 - ε ≤ B ε u := h₀.trans hMax
  have hB₁ : ε ≤ B ε u := h₁.trans hMax
  refine ⟨hB₁, ?_, ?_⟩ <;> nlinarith


/-- Genuine open ordinary-real time buffer. -/
def timeOpen : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-1 / 4 : ℝ) (5 / 4), isOpen_Ioo⟩
abbrev Time := timeOpen

/-- Moving saddle square height on the entire open time buffer. -/
def Bt (ε t u : ℝ) : ℝ := (1 - t) * (u ^ 2 + ε) + t * B ε u

theorem time_bounds (t : Time) : -1 / 4 < (t : ℝ) ∧ (t : ℝ) < 5 / 4 := t.property

theorem Bt_bounds (ε : ℝ) (hε : 0 < ε) (t : Time) (u : ℝ) :
    ε / 2 ≤ Bt ε t u ∧
    (u ^ 2 + ε) / 6 ≤ Bt ε t u ∧
    Bt ε t u ≤ 2 * (u ^ 2 + ε) := by
  have hB := B_bounds ε hε u
  have ht := time_bounds t
  have hs := sq_nonneg u
  by_cases h₀ : 0 ≤ (t : ℝ)
  · dsimp only [Bt]
    constructor
    · by_cases h₁ : (t : ℝ) ≤ 1
      · nlinarith
      · have hμ := μ_bounds ε hε hs
        have he := B_eq_add ε u
        nlinarith
    · constructor <;> nlinarith
  · dsimp only [Bt]
    constructor
    · nlinarith
    · constructor <;> nlinarith

theorem Bt_ratio_bounds (ε : ℝ) (hε : 0 < ε) (t : Time) (u : ℝ) :
    1 / 6 ≤ Bt ε t u / (u ^ 2 + ε) ∧
    Bt ε t u / (u ^ 2 + ε) ≤ 2 := by
  have hp : 0 < u ^ 2 + ε := by positivity
  have hB := Bt_bounds ε hε t u
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith
  · apply (div_le_iff₀ hp).mpr
    exact hB.2.2

def Q (idx : Fin 3) (z : Plane) : ℝ :=
  if idx.val = 0 then z 0 ^ 2 + z 1 ^ 2
  else if idx.val = 1 then -(z 0 ^ 2) + z 1 ^ 2
  else -(z 0 ^ 2) - z 1 ^ 2

def modelBump (idx : Fin 3) (ε r : ℝ) (z : Plane) : ℝ :=
  if idx.val = 1 then μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε))
  else 3 * ε * χ (‖z‖ ^ 2 / r ^ 2)

def L (idx : Fin 3) (ε : ℝ) (t : Time) (z : Plane) : Plane :=
  if idx.val = 0 then Real.sqrt (1 + (t : ℝ)) • z
  else if idx.val = 1 then pairPlaneEquiv
    (z 0, z 1 * Real.sqrt (Bt ε t (z 0) / (z 0 ^ 2 + ε)))
  else z

def Linv (idx : Fin 3) (ε : ℝ) (t : Time) (z : Plane) : Plane :=
  if idx.val = 0 then (Real.sqrt (1 + (t : ℝ)))⁻¹ • z
  else if idx.val = 1 then pairPlaneEquiv
    (z 0, z 1 * Real.sqrt ((z 0 ^ 2 + ε) / Bt ε t (z 0)))
  else z


section OriginalChartExtension
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

abbrev Scalar := C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯

/-- Total inverse used only on the actual intrinsic interior. The default value
is not claimed smooth at or outside the original boundary. -/
private def toInterior (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (q : S) : SurfaceInterior S := by
  classical
  exact if hq : q ∈ boundaryModel.interior S then ⟨q,hq⟩ else ψ.symm 0

omit [IsManifold boundaryModel ∞ S] in
private theorem toInterior_val (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    {q : S} (hq : q ∈ boundaryModel.interior S) : (toInterior ψ q : S) = q := by
  simp only [toInterior, dite_eq_left hq]

omit [IsManifold boundaryModel ∞ S] in
private theorem toInterior_subtype (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (q : SurfaceInterior S) : toInterior ψ (q : S) = q := by
  apply Subtype.ext
  exact toInterior_val ψ q.property

/-- The genuine local inverse of the interior inclusion is native smooth only
at original interior points, using the existing preferred-coordinate identity. -/
private theorem toInterior_contMDiffAt
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    {q : S} (hq : q ∈ boundaryModel.interior S) :
    ContMDiffAt boundaryModel ordinaryModel ∞ (toInterior ψ) q := by
  let p : SurfaceInterior S := ⟨q,hq⟩
  have hp : toInterior ψ q = p := by
    apply Subtype.ext
    exact toInterior_val ψ hq
  have hVal : (fun x : S => (toInterior ψ x : S)) =ᶠ[𝓝 q] id := by
    filter_upwards [(boundaryModel.isOpen_interior
      (by norm_num : (∞ : ℕ∞ω) ≠ 0)).mem_nhds hq] with x hx
    exact toInterior_val ψ hx
  have hc : ContinuousAt (toInterior ψ) q := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact continuousAt_id.congr_of_eventuallyEq hVal
  have hpE : p ∈ (interiorChart p).source := mem_chart_source Plane p
  have he :
      (fun y : Plane => extChartAt ordinaryModel p
        (toInterior ψ ((extChartAt boundaryModel q).symm y))) =ᶠ[
          𝓝 (interiorChart p p)] id := by
    filter_upwards [(interiorChart p).open_target.mem_nhds
      ((interiorChart p).map_source hpE)] with y hy
    have hOld : (extChartAt boundaryModel q).symm y ∈ boundaryModel.interior S := by
      rw [← interiorChart_symm_val p hy]
      exact ((interiorChart p).symm y).property
    have hInv : toInterior ψ ((extChartAt boundaryModel q).symm y) =
        (interiorChart p).symm y := by
      apply Subtype.ext
      rw [toInterior_val ψ hOld]
      exact (interiorChart_symm_val p hy).symm
    rw [hInv]
    change interiorChart p ((interiorChart p).symm y) = y
    exact (interiorChart p).right_inv hy
  have hD : ContDiffAt ℝ ∞
      (fun y : Plane => extChartAt ordinaryModel p
        (toInterior ψ ((extChartAt boundaryModel q).symm y))) (interiorChart p p) :=
    contDiffAt_id.congr_of_eventuallyEq he
  apply contMDiffAt_iff.mpr
  refine ⟨hc,?_⟩
  simpa only [hp, p, ordinaryModel, extChartAt, interior_chartAt,
    interiorChart_apply, Function.comp_def, mfld_simps] using hD.contDiffWithinAt

/-- Exact original open chart carrier. -/
def Uψ (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) : Set S :=
  (Subtype.val : SurfaceInterior S → S) '' ψ.source

/-- Image notation always retains the actual target guard. -/
def imageψ (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (E : Set Plane) : Set S :=
  (fun z : Plane => (ψ.symm z : S)) '' (ψ.target ∩ E)


private def chartScalarRaw
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (m : Plane → ℝ) (q : S) : ℝ := by
  classical
  exact if q ∈ Uψ ψ then m (ψ (toInterior ψ q)) else 0

omit [IsManifold boundaryModel ∞ S] in
private theorem chartScalarRaw_value
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (m : Plane → ℝ)
    {q : SurfaceInterior S} (hq : q ∈ ψ.source) :
    chartScalarRaw ψ m (q : S) = m (ψ q) := by
  have hU : (q : S) ∈ Uψ ψ := ⟨q,hq,rfl⟩
  simp only [chartScalarRaw, ite_eq_left hU, toInterior_subtype]

omit [IsManifold boundaryModel ∞ S] in
private theorem chartScalarRaw_outside
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (m : Plane → ℝ)
    {q : S} (hq : q ∉ Uψ ψ) : chartScalarRaw ψ m q = 0 := by
  simp only [chartScalarRaw, ite_eq_right hq]

/-- A genuine compact chart-supported scalar extends smoothly to the original
surface with compact intrinsic-interior support and actual zero boundary germs. -/
theorem exists_original_chart_supported_scalar [T2Space S]
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (hU : IsOpen (Uψ ψ))
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (_hψI : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target)
    (hLift : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun z : Plane => (ψ.symm z : S)) ψ.target)
    (m : Plane → ℝ) (hm : ContDiff ℝ ∞ m)
    (hK : IsCompact (tsupport m)) (hKT : tsupport m ⊆ ψ.target) :
    ∃ M : Scalar,
      (∀ q ∈ ψ.source, M (q : S) = m (ψ q)) ∧
      (∀ q ∉ Uψ ψ, M q = 0) ∧
      IsCompact (tsupport (M : S → ℝ)) ∧
      tsupport (M : S → ℝ) ⊆ imageψ ψ (tsupport m) ∧
      (∀ q : S, boundaryModel.IsBoundaryPoint q →
        (M : S → ℝ) =ᶠ[𝓝 q] (fun _ => 0)) := by
  classical
  let K : Set S := imageψ ψ (tsupport m)
  have hTarget : ψ.target ∩ tsupport m = tsupport m := inter_eq_right.mpr hKT
  have hKC : IsCompact K := by
    dsimp only [K,imageψ]
    rw [hTarget]
    exact hK.image_of_continuousOn (hLift.continuousOn.mono hKT)
  have hKU : K ⊆ Uψ ψ := by
    rintro q ⟨z,hz,rfl⟩
    exact ⟨ψ.symm z,ψ.map_target hz.1,rfl⟩
  have hOutside : ∀ q ∉ K, chartScalarRaw ψ m q = 0 := by
    intro q hq
    by_cases hqU : q ∈ Uψ ψ
    · obtain ⟨p,hp,rfl⟩ := hqU
      rw [chartScalarRaw_value ψ m hp]
      by_contra hm₀
      apply hq
      refine ⟨ψ p,⟨ψ.map_source hp,subset_tsupport m hm₀⟩,?_⟩
      exact congrArg (Subtype.val : SurfaceInterior S → S) (ψ.left_inv hp)
    · exact chartScalarRaw_outside ψ m hqU
  have hSupport : Function.support (chartScalarRaw ψ m) ⊆ K := by
    intro q hq
    by_contra hqK
    exact hq (hOutside q hqK)
  have hTS : tsupport (chartScalarRaw ψ m) ⊆ K :=
    closure_minimal hSupport hKC.isClosed
  have hZero : ∀ q ∉ K,
      chartScalarRaw ψ m =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
    intro q hq
    filter_upwards [hKC.isClosed.isOpen_compl.mem_nhds hq] with x hx
    exact hOutside x hx
  have hNative : ContMDiff boundaryModel 𝓘(ℝ) ∞ (chartScalarRaw ψ m) := by
    intro q
    by_cases hqK : q ∈ K
    · obtain ⟨p,hp,rfl⟩ := hKU hqK
      have hψAt := hψ.contMDiffAt (ψ.open_source.mem_nhds hp)
      have hInside : ContMDiffAt ordinaryModel 𝓘(ℝ) ∞
          (fun x : SurfaceInterior S => m (ψ x)) p :=
        hm.contMDiff.contMDiffAt.comp p hψAt
      have hInside' : ContMDiffAt ordinaryModel 𝓘(ℝ) ∞
          (fun x : SurfaceInterior S => m (ψ x)) (toInterior ψ (p : S)) := by
        simpa only [toInterior_subtype] using hInside
      have hOriginal := hInside'.comp (p : S) (toInterior_contMDiffAt ψ p.property)
      have hEq : chartScalarRaw ψ m =ᶠ[𝓝 (p : S)]
          (fun x : S => m (ψ (toInterior ψ x))) := by
        filter_upwards [hU.mem_nhds (show (p : S) ∈ Uψ ψ from ⟨p,hp,rfl⟩)] with x hx
        simp only [chartScalarRaw, ite_eq_left hx]
      exact hOriginal.congr_of_eventuallyEq hEq
    · exact contMDiffAt_const.congr_of_eventuallyEq (hZero q hqK)
  let M : Scalar := ⟨chartScalarRaw ψ m,hNative⟩
  refine ⟨M,?_,?_,?_,hTS,?_⟩
  · intro q hq
    exact chartScalarRaw_value ψ m hq
  · intro q hq
    exact chartScalarRaw_outside ψ m hq
  · exact hKC.of_isClosed_subset (isClosed_tsupport _) hTS
  · intro q hq
    apply hZero
    intro hqK
    obtain ⟨p,hp,he⟩ := hKU hqK
    have hI : q ∈ boundaryModel.interior S := he ▸ p.property
    exact ((boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint q).mp hI) hq

end OriginalChartExtension


private theorem pairPlane_zero (p : ℝ × ℝ) : pairPlaneEquiv p 0 = p.1 := by
  have h := pairPlaneEquiv.symm_apply_apply p
  change (pairPlaneEquiv p 0,pairPlaneEquiv p 1) = p at h
  exact congrArg Prod.fst h

private theorem pairPlane_one (p : ℝ × ℝ) : pairPlaneEquiv p 1 = p.2 := by
  have h := pairPlaneEquiv.symm_apply_apply p
  change (pairPlaneEquiv p 0,pairPlaneEquiv p 1) = p at h
  exact congrArg Prod.snd h

private theorem timePlane_time :
    ContMDiff (𝓘(ℝ).prod ordinaryModel) 𝓘(ℝ) ∞
      (fun z : Time × Plane => (z.1 : ℝ)) :=
  (contMDiff_subtype_val (U := timeOpen)).comp contMDiff_fst

private theorem timePlane_coord (i : Fin 2) :
    ContMDiff (𝓘(ℝ).prod ordinaryModel) 𝓘(ℝ) ∞
      (fun z : Time × Plane => z.2 i) :=
  (coordinateCovector i).contMDiff.comp contMDiff_snd

private theorem timePlane_sqrt {g : Time × Plane → ℝ}
    (hg : ContMDiff (𝓘(ℝ).prod ordinaryModel) 𝓘(ℝ) ∞ g)
    (hn : ∀ z, g z ≠ 0) :
    ContMDiff (𝓘(ℝ).prod ordinaryModel) 𝓘(ℝ) ∞
      (fun z => Real.sqrt (g z)) := by
  intro z
  exact (Real.contDiffAt_sqrt (hn z)).contMDiffAt.comp z (hg z)

private theorem Bt_joint_contMDiff (ε : ℝ) :
    ContMDiff (𝓘(ℝ).prod ordinaryModel) 𝓘(ℝ) ∞
      (fun z : Time × Plane => Bt ε (z.1 : ℝ) (z.2 0)) := by
  have hB := (B_contDiff ε).contMDiff.comp (timePlane_coord 0)
  exact ((contMDiff_const.sub timePlane_time).mul
    ((timePlane_coord 0).pow 2 |>.add contMDiff_const)).add (timePlane_time.mul hB)

private theorem positive_time (t : Time) : 0 < 1 + (t : ℝ) := by
  have h := time_bounds t
  linarith

private theorem positive_Bt (ε : ℝ) (hε : 0 < ε) (t : Time) (u : ℝ) :
    0 < Bt ε t u := by
  have h := (Bt_bounds ε hε t u).1
  linarith

private theorem L_joint_contMDiff (idx : Fin 3) (ε : ℝ) (hε : 0 < ε) :
    ContMDiff (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × Plane => L idx ε z.1 z.2) := by
  have h₀ := timePlane_sqrt (contMDiff_const.add timePlane_time)
    (fun z => (positive_time z.1).ne')
  have hA : ContMDiff (𝓘(ℝ).prod ordinaryModel) 𝓘(ℝ) ∞
      (fun z : Time × Plane => z.2 0 ^ 2 + ε) :=
    (timePlane_coord 0).pow 2 |>.add contMDiff_const
  have hRatio := (Bt_joint_contMDiff ε).div₀ hA
    (fun z => ne_of_gt (by positivity : 0 < z.2 0 ^ 2 + ε))
  have h₁ := timePlane_sqrt hRatio (fun z => ne_of_gt
    (div_pos (positive_Bt ε hε z.1 (z.2 0)) (by positivity)))
  have hPair := (timePlane_coord 0).prodMk_space ((timePlane_coord 1).mul h₁)
  fin_cases idx
  · convert h₀.smul (contMDiff_snd : ContMDiff (𝓘(ℝ).prod ordinaryModel)
      ordinaryModel ∞ (fun z : Time × Plane => z.2)) using 1
    rfl
  · convert pairPlaneEquiv.contDiff.contMDiff.comp hPair using 1
    rfl
  · simpa [L] using
      (contMDiff_snd : ContMDiff (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
        (fun z : Time × Plane => z.2))

private theorem Linv_joint_contMDiff (idx : Fin 3) (ε : ℝ) (hε : 0 < ε) :
    ContMDiff (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × Plane => Linv idx ε z.1 z.2) := by
  have h₀ := timePlane_sqrt (contMDiff_const.add timePlane_time)
    (fun z => (positive_time z.1).ne')
  have h₀Inv := h₀.inv₀ (fun z => (Real.sqrt_pos.mpr (positive_time z.1)).ne')
  have hA : ContMDiff (𝓘(ℝ).prod ordinaryModel) 𝓘(ℝ) ∞
      (fun z : Time × Plane => z.2 0 ^ 2 + ε) :=
    (timePlane_coord 0).pow 2 |>.add contMDiff_const
  have hRatio := hA.div₀ (Bt_joint_contMDiff ε)
    (fun z => (positive_Bt ε hε z.1 (z.2 0)).ne')
  have h₁ := timePlane_sqrt hRatio (fun z => ne_of_gt
    (div_pos (by positivity) (positive_Bt ε hε z.1 (z.2 0))))
  have hPair := (timePlane_coord 0).prodMk_space ((timePlane_coord 1).mul h₁)
  fin_cases idx
  · convert h₀Inv.smul (contMDiff_snd : ContMDiff (𝓘(ℝ).prod ordinaryModel)
      ordinaryModel ∞ (fun z : Time × Plane => z.2)) using 1
    rfl
  · convert pairPlaneEquiv.contDiff.contMDiff.comp hPair using 1
    rfl
  · simpa [Linv] using
      (contMDiff_snd : ContMDiff (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
        (fun z : Time × Plane => z.2))

private theorem sqrt_reciprocal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (le_of_lt (div_pos ha hb))]
  have he : a / b * (b / a) = 1 := by field_simp
  rw [he,Real.sqrt_one]

private theorem model_left_inverse (idx : Fin 3) (ε : ℝ) (hε : 0 < ε) (t : Time) :
    Function.LeftInverse (Linv idx ε t) (L idx ε t) := by
  intro z
  have ht := (Real.sqrt_pos.mpr (positive_time t)).ne'
  have hA : 0 < z 0 ^ 2 + ε := by positivity
  have hB := positive_Bt ε hε t (z 0)
  have hS := sqrt_reciprocal (Bt ε t (z 0)) (z 0 ^ 2 + ε) hB hA
  fin_cases idx
  · simp only [L,Linv,ite_true,smul_smul,inv_mul_cancel₀ ht,one_smul]
  · ext i
    fin_cases i <;>
      simp [L,Linv,pairPlane_zero,pairPlane_one,mul_assoc,hS]
  · simp [L,Linv]

private theorem model_right_inverse (idx : Fin 3) (ε : ℝ) (hε : 0 < ε) (t : Time) :
    Function.RightInverse (Linv idx ε t) (L idx ε t) := by
  intro z
  have ht := (Real.sqrt_pos.mpr (positive_time t)).ne'
  have hA : 0 < z 0 ^ 2 + ε := by positivity
  have hB := positive_Bt ε hε t (z 0)
  have hS := sqrt_reciprocal (z 0 ^ 2 + ε) (Bt ε t (z 0)) hA hB
  fin_cases idx
  · simp only [L,Linv,ite_true,smul_smul,mul_inv_cancel₀ ht,one_smul]
  · ext i
    fin_cases i <;>
      simp [L,Linv,pairPlane_zero,pairPlane_one,mul_assoc,hS]
  · simp [L,Linv]


private theorem plane_norm_sq (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]

private theorem model_norm_bounds (idx : Fin 3) (ε : ℝ) (hε : 0 < ε)
    (t : Time) (z : Plane) : ‖L idx ε t z‖ ≤ 2 * ‖z‖ ∧ ‖Linv idx ε t z‖ ≤ 3 * ‖z‖ := by
  have ht := time_bounds t
  have htP := positive_time t
  have hsP := Real.sqrt_pos.mpr htP
  have hsSq := Real.sq_sqrt (le_of_lt htP)
  have hRatP : 0 < Bt ε t (z 0) / (z 0 ^ 2 + ε) :=
    div_pos (positive_Bt ε hε t (z 0)) (by positivity)
  have hInvRatP : 0 < (z 0 ^ 2 + ε) / Bt ε t (z 0) :=
    div_pos (by positivity) (positive_Bt ε hε t (z 0))
  have hRatio := Bt_ratio_bounds ε hε t (z 0)
  have hInvRatio : (z 0 ^ 2 + ε) / Bt ε t (z 0) ≤ 6 := by
    apply (div_le_iff₀ (positive_Bt ε hε t (z 0))).mpr
    have hB := (Bt_bounds ε hε t (z 0)).2.1
    linarith
  fin_cases idx
  · have hα : Real.sqrt (1 + (t : ℝ)) ≤ 2 := by nlinarith
    have hInvα : (Real.sqrt (1 + (t : ℝ)))⁻¹ ≤ 3 := by
      have hd : 1 / Real.sqrt (1 + (t : ℝ)) ≤ 3 := by
        apply (div_le_iff₀ hsP).mpr
        nlinarith
      simpa only [one_div] using hd
    constructor
    · simp only [L,ite_true,norm_smul,Real.norm_eq_abs,abs_of_nonneg hsP.le]
      exact mul_le_mul_of_nonneg_right hα (norm_nonneg z)
    · simp only [Linv,ite_true,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hsP.le)]
      exact mul_le_mul_of_nonneg_right hInvα (norm_nonneg z)
  · change ‖L (1 : Fin 3) ε t z‖ ≤ 2 * ‖z‖ ∧ ‖Linv (1 : Fin 3) ε t z‖ ≤ 3 * ‖z‖
    have hF : ‖L 1 ε t z‖ ^ 2 =
        z 0 ^ 2 + z 1 ^ 2 * (Bt ε t (z 0) / (z 0 ^ 2 + ε)) := by
      rw [plane_norm_sq]
      simp only [L,Fin.val_one,one_ne_zero,ite_false,ite_true,pairPlane_zero,pairPlane_one]
      rw [mul_pow,Real.sq_sqrt hRatP.le]
    have hI : ‖Linv 1 ε t z‖ ^ 2 =
        z 0 ^ 2 + z 1 ^ 2 * ((z 0 ^ 2 + ε) / Bt ε t (z 0)) := by
      rw [plane_norm_sq]
      simp only [Linv,Fin.val_one,one_ne_zero,ite_false,ite_true,pairPlane_zero,pairPlane_one]
      rw [mul_pow,Real.sq_sqrt hInvRatP.le]
    have hF₁ := mul_le_mul_of_nonneg_left hRatio.2 (sq_nonneg (z 1))
    have hI₁ := mul_le_mul_of_nonneg_left hInvRatio (sq_nonneg (z 1))
    have hz := plane_norm_sq z
    constructor
    · nlinarith [norm_nonneg (L 1 ε t z),norm_nonneg z,sq_nonneg (z 0)]
    · nlinarith [norm_nonneg (Linv 1 ε t z),norm_nonneg z,sq_nonneg (z 0)]
  · change ‖L (2 : Fin 3) ε t z‖ ≤ 2 * ‖z‖ ∧ ‖Linv (2 : Fin 3) ε t z‖ ≤ 3 * ‖z‖
    have hL : L (2 : Fin 3) ε t z = z := by simp [L]
    have hI : Linv (2 : Fin 3) ε t z = z := by simp [Linv]
    rw [hL,hI]
    constructor <;> linarith [norm_nonneg z]

/-- Actual positive-denominator coordinate maps are jointly native smooth,
mutual inverses on the whole plane, with genuine Euclidean norm guards. -/
theorem model_match_contract (idx : Fin 3) (ε : ℝ) (hε : 0 < ε) :
    ContMDiff (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × Plane => L idx ε z.1 z.2) ∧
    ContMDiff (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × Plane => Linv idx ε z.1 z.2) ∧
    (∀ t : Time, Function.LeftInverse (Linv idx ε t) (L idx ε t) ∧
      Function.RightInverse (Linv idx ε t) (L idx ε t)) ∧
    (∀ (t : Time) (z : Plane), ‖L idx ε t z‖ ≤ 2 * ‖z‖ ∧
      ‖Linv idx ε t z‖ ≤ 3 * ‖z‖) :=
  ⟨L_joint_contMDiff idx ε hε, Linv_joint_contMDiff idx ε hε,
    fun t => ⟨model_left_inverse idx ε hε t,model_right_inverse idx ε hε t⟩,
    model_norm_bounds idx ε hε⟩

/-! ## One fixed signed chart and arbitrarily small actual parameters -/

private def planeSwap : Plane ≃L[ℝ] Plane :=
  pairPlaneEquiv.symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans pairPlaneEquiv)

private theorem planeSwap_zero (z : Plane) : planeSwap z 0 = z 1 := by
  change pairPlaneEquiv (pairPlaneEquiv.symm z).swap 0 = z 1
  rw [pairPlane_zero]
  rfl

private theorem planeSwap_one (z : Plane) : planeSwap z 1 = z 0 := by
  change pairPlaneEquiv (pairPlaneEquiv.symm z).swap 1 = z 0
  rw [pairPlane_one]
  rfl

private theorem exists_sorted_signed_coordinates (s : Fin 2 → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 1) :
    ∃ (idx : Fin 3) (e : Plane ≃L[ℝ] Plane),
      ∀ z : Plane, (∑ i : Fin 2, s i * (z i) ^ 2) = Q idx (e z) := by
  rcases hs 0 with h₀ | h₀ <;> rcases hs 1 with h₁ | h₁
  · refine ⟨2, ContinuousLinearEquiv.refl ℝ Plane, ?_⟩
    intro z
    simp [Fin.sum_univ_two, Q, h₀, h₁]
    ring
  · refine ⟨1, ContinuousLinearEquiv.refl ℝ Plane, ?_⟩
    intro z
    simp [Fin.sum_univ_two, Q, h₀, h₁]
  · refine ⟨1, planeSwap, ?_⟩
    intro z
    simp only [Fin.sum_univ_two, h₀, h₁, one_mul, neg_one_mul,
      Q, Fin.val_one, one_ne_zero, ite_false, ite_true, planeSwap_zero, planeSwap_one]
    ring
  · refine ⟨0, ContinuousLinearEquiv.refl ℝ Plane, ?_⟩
    intro z
    simp [Fin.sum_univ_two, Q, h₀, h₁]

section SingleCritical
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]

/-- The same original Morse chart is selected before any upper bound for ε.
Its smoothness is restricted to the actual open source and target. -/
def SignedChartCore (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ) : Prop :=
  p ∈ ψ.source ∧ ψ p = 0 ∧ IsOpen (Uψ ψ) ∧
  ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
  ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
  ContMDiffOn ordinaryModel boundaryModel ∞
    (fun z : Plane => (ψ.symm z : S)) ψ.target ∧
  (∀ q ∈ ψ.source, f (q : S) = f (p : S) + Q idx (ψ q)) ∧
  0 < r ∧ Metric.closedBall 0 (4 * r) ⊆ ψ.target

/-- All small-parameter and critical-window guards are generated conclusions. -/
def SignedChart (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ) : Prop :=
  SignedChartCore f p idx ψ r ∧
  0 < ε ∧ 128 * ε < r ^ 2 ∧ f (p : S) + 4 * ε < 1 ∧
  (∀ q ∈ criticalLocus f,
    f q ∈ Icc (f (p : S) - 4 * ε) (f (p : S) + 4 * ε) → q = (p : S)) ∧
  (∀ s : ℝ, |deriv (fun w : ℝ => 3 * ε * χ (w / r ^ 2)) s| < 1 / 2)

omit [T2Space S] in
/-- A genuine chart factory: no signed chart or positive target radius is input. -/
theorem exists_signed_chart_core (f : Scalar (S := S)) (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p) :
    ∃ (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ),
      SignedChartCore f p idx ψ r := by
  obtain ⟨s, θ, hs, hpθ, hθp, hUθ, _, hθF, hθI, hθLift, hθeq⟩ :=
    SurfaceMorseCharts.exists_surface_morse_chart_within f p hp univ (univ_mem)
  obtain ⟨idx, e, he⟩ := exists_sorted_signed_coordinates s hs
  let ψ := θ.transHomeomorph e.toHomeomorph
  have hpψ : p ∈ ψ.source := hpθ
  have hψp : ψ p = 0 := by
    change e (θ p) = 0
    rw [hθp, map_zero]
  have hψF : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source :=
    e.contDiff.contMDiff.comp_contMDiffOn hθF
  have hψI : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target :=
    hθI.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)
  have hψLift : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun z : Plane => (ψ.symm z : S)) ψ.target :=
    hθLift.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)
  have hZero : (0 : Plane) ∈ ψ.target := hψp ▸ ψ.map_source hpψ
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hZero)
  let r := ρ / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have hClosed : Metric.closedBall (0 : Plane) (4 * r) ⊆ ψ.target := by
    intro z hz
    apply hBall
    rw [Metric.mem_ball, dist_zero_right]
    have hz' : ‖z‖ ≤ 4 * r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    dsimp [r] at hz'
    linarith
  refine ⟨idx, ψ, r, hpψ, hψp, hUθ, hψF, hψI, hψLift, ?_, hr, hClosed⟩
  intro q hq
  rw [hθeq q hq, he]
  rfl

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
private theorem exists_critical_value_window (f : Scalar (S := S)) (p : SurfaceInterior S)
    (hp : IsCritical f (p : S)) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) :
    ∃ d : ℝ, 0 < d ∧ ∀ q ∈ criticalLocus f,
      f q ∈ Icc (f (p : S) - d) (f (p : S) + d) → q = (p : S) := by
  let A : Set ℝ := f '' criticalLocus f \ {f (p : S)}
  have hA : A.Finite := (hFinite.image f).sdiff
  have hcA : f (p : S) ∉ A := by simp [A]
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp (hA.isClosed.isOpen_compl.mem_nhds hcA)
  refine ⟨ρ / 2, by positivity, ?_⟩
  intro q hq hqV
  have hfq : f q = f (p : S) := by
    by_contra hNe
    have hqA : f q ∈ A := ⟨⟨q, hq, rfl⟩, by simpa using hNe⟩
    have hqBall : f q ∈ Metric.ball (f (p : S)) ρ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hqV.1, hqV.2]
    exact (hBall hqBall) hqA
  exact hValues hq hp hfq

end SingleCritical

private theorem χ_deriv_zero_low {s : ℝ} (hs : s < 1) : deriv χ s = 0 := by
  have he : χ =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with x hx
    exact χ_one hx.le
  rw [he.deriv_eq]
  simp

private theorem χ_deriv_zero_high {s : ℝ} (hs : 2 < s) : deriv χ s = 0 := by
  have he : χ =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    exact χ_zero hx.le
  rw [he.deriv_eq]
  simp

private theorem exists_uniform_χ_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |deriv χ s| ≤ C := by
  have hC : Continuous (fun s : ℝ => |deriv χ s|) :=
    (χ_contDiff.continuous_deriv (by simp)).abs
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc : IsCompact (Icc (1 : ℝ) 2)).bddAbove_image hC.continuousOn
  refine ⟨max C₀ 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro s
  by_cases hs : s ∈ Icc (1 : ℝ) 2
  · exact (hC₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  · have hs' : s < 1 ∨ 2 < s := by
      simpa only [mem_Icc, not_and_or, not_le] using hs
    rcases hs' with hs' | hs'
    · rw [χ_deriv_zero_low hs', abs_zero]
      exact le_trans (by norm_num) (le_max_right _ _)
    · rw [χ_deriv_zero_high hs', abs_zero]
      exact le_trans (by norm_num) (le_max_right _ _)

private theorem radial_hasDerivAt (ε r w : ℝ) :
    HasDerivAt (fun x : ℝ => 3 * ε * χ (x / r ^ 2))
      (3 * ε * (deriv χ (w / r ^ 2) / r ^ 2)) w := by
  have hχ := (χ_contDiff.differentiable (by simp) (w / r ^ 2)).hasDerivAt
  convert (hχ.comp w ((hasDerivAt_id w).div_const (r ^ 2))).const_mul (3 * ε) using 1 <;>
    simp [div_eq_mul_inv]

section SingleCritical
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]

omit [T2Space S] in
/-- For the already selected actual ψ and r, every positive upper bound admits
the same-chart modification scale, with an actual original critical window. -/
theorem exists_signed_chart_scale (f : Scalar (S := S)) (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p) (hc : f (p : S) < 1)
    (hFinite : (criticalLocus f).Finite) (hValues : InjOn f (criticalLocus f))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (εUpper : ℝ) (hUpper : 0 < εUpper) :
    ∃ ε : ℝ, ε < εUpper ∧ SignedChart f p idx ψ ε r := by
  have hpC := ((nondegenerateInteriorCriticalPoint_iff f.contMDiff p).mp hp).1
  obtain ⟨d, hd, hdWin⟩ := exists_critical_value_window f p hpC hFinite hValues
  obtain ⟨C, hC, hCbound⟩ := exists_uniform_χ_deriv_bound
  have hr : 0 < r := hCore.2.2.2.2.2.2.2.1
  have hr₂ : 0 < r ^ 2 := sq_pos_of_pos hr
  let E := min εUpper (min (r ^ 2 / 128)
    (min ((1 - f (p : S)) / 4) (min (d / 4) (r ^ 2 / (6 * C)))))
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨ε, hε, hεE⟩ := exists_between hE
  have hεUpper : ε < εUpper := hεE.trans_le (min_le_left _ _)
  have hεRest : ε < min (r ^ 2 / 128)
      (min ((1 - f (p : S)) / 4) (min (d / 4) (r ^ 2 / (6 * C)))) :=
    hεE.trans_le (min_le_right _ _)
  have hεr : 128 * ε < r ^ 2 := by
    have hx := hεRest.trans_le (min_le_left _ _)
    linarith
  have hεRest₂ := hεRest.trans_le (min_le_right _ _)
  have hεc : f (p : S) + 4 * ε < 1 := by
    have hx := hεRest₂.trans_le (min_le_left _ _)
    linarith
  have hεRest₃ := hεRest₂.trans_le (min_le_right _ _)
  have hεd : 4 * ε < d := by
    have hx := hεRest₃.trans_le (min_le_left _ _)
    linarith
  have hεC : 6 * C * ε < r ^ 2 := by
    have hx := hεRest₃.trans_le (min_le_right _ _)
    have hx' := (lt_div_iff₀ (by positivity : 0 < 6 * C)).mp hx
    nlinarith
  refine ⟨ε, hεUpper, hCore, hε, hεr, hεc, ?_, ?_⟩
  · intro q hq hqV
    exact hdWin q hq ⟨by linarith [hqV.1], by linarith [hqV.2]⟩
  · intro w
    rw [(radial_hasDerivAt ε r w).deriv, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 3 * ε), abs_of_pos hr₂]
    apply lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hCbound _) hr₂.le)
        (by positivity : 0 ≤ 3 * ε))
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hr₂).mpr
    nlinarith

end SingleCritical

private theorem modelBump_contDiff (idx : Fin 3) (ε r : ℝ) :
    ContDiff ℝ ∞ (modelBump idx ε r) := by
  have hNorm : ContDiff ℝ ∞ (fun z : Plane => ‖z‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have hRad : ContDiff ℝ ∞ (fun z : Plane => 3 * ε * χ (‖z‖ ^ 2 / r ^ 2)) :=
    contDiff_const.mul (χ_contDiff.comp (hNorm.div_const (r ^ 2)))
  have hSaddle : ContDiff ℝ ∞ (fun z : Plane =>
      μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε))) := by
    exact ((μ_contDiff ε).comp (by fun_prop)).mul
      (χ_contDiff.comp (by fun_prop))
  fin_cases idx
  · change ContDiff ℝ ∞ (fun z : Plane => 3 * ε * χ (‖z‖ ^ 2 / r ^ 2))
    exact hRad
  · change ContDiff ℝ ∞ (fun z : Plane => μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)))
    exact hSaddle
  · change ContDiff ℝ ∞ (fun z : Plane => 3 * ε * χ (‖z‖ ^ 2 / r ^ 2))
    exact hRad

private theorem modelBump_bounds (idx : Fin 3) (ε r : ℝ) (hε : 0 < ε) (z : Plane) :
    0 ≤ modelBump idx ε r z ∧ modelBump idx ε r z ≤ 3 * ε := by
  have hRad := χ_bounds (‖z‖ ^ 2 / r ^ 2)
  have hRadBound : 0 ≤ 3 * ε * χ (‖z‖ ^ 2 / r ^ 2) ∧
      3 * ε * χ (‖z‖ ^ 2 / r ^ 2) ≤ 3 * ε := by
    constructor
    · exact mul_nonneg (by positivity) hRad.1
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hRad.2 (by positivity : 0 ≤ 3 * ε)
  by_cases hi : idx.val = 1
  · simp only [modelBump, hi, ite_true]
    have hμ := μ_bounds ε hε (sq_nonneg (z 0))
    have hχ := χ_bounds (z 1 ^ 2 / (9 * ε))
    constructor
    · exact mul_nonneg hμ.1 hχ.1
    · have hProd := mul_le_mul_of_nonneg_left hχ.2 hμ.1
      nlinarith
  · simpa only [modelBump, hi, ite_false] using hRadBound

private theorem modelBump_zero_outside (idx : Fin 3) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (hSmall : 128 * ε < r ^ 2)
    {z : Plane} (hz : 2 * r < ‖z‖) : modelBump idx ε r z = 0 := by
  have hr₂ : 0 < r ^ 2 := sq_pos_of_pos hr
  have hz₂ : 4 * r ^ 2 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  by_cases hi : idx.val = 1
  · simp only [modelBump, hi, ite_true]
    by_cases hU : 9 * ε / 4 ≤ z 0 ^ 2
    · rw [μ_upper_tail ε hε hU, zero_mul]
    · have hV : 18 * ε ≤ z 1 ^ 2 := by
        have hN := plane_norm_sq z
        nlinarith
      have hRatio : 2 ≤ z 1 ^ 2 / (9 * ε) := by
        apply (le_div_iff₀ (by positivity : 0 < 9 * ε)).mpr
        linarith
      rw [χ_zero hRatio, mul_zero]
  · simp only [modelBump, hi, ite_false]
    have hRatio : 2 ≤ ‖z‖ ^ 2 / r ^ 2 := by
      apply (le_div_iff₀ hr₂).mpr
      linarith
    rw [χ_zero hRatio, mul_zero]

private theorem modelBump_tsupport_subset (idx : Fin 3) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (hSmall : 128 * ε < r ^ 2) :
    tsupport (modelBump idx ε r) ⊆ Metric.closedBall 0 (2 * r) := by
  apply closure_minimal ?_ Metric.isClosed_closedBall
  intro z hz
  by_contra hOut
  have hN : 2 * r < ‖z‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hOut
  exact hz (modelBump_zero_outside idx ε r hε hr hSmall hN)

section SingleCritical
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]

/-- The actual model bump generates a compactly supported native scalar on
the unchanged original surface; the actual chart target guards are retained. -/
theorem exists_chart_model_modification (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hε : 0 < ε)
    (hSmall : 128 * ε < r ^ 2) :
    ∃ M : Scalar (S := S),
      IsCompact (tsupport (M : S → ℝ)) ∧
      tsupport (M : S → ℝ) ⊆ imageψ ψ (Metric.closedBall 0 (2 * r)) ∧
      (∀ q : S, 0 ≤ M q ∧ M q ≤ 3 * ε) ∧
      (∀ q ∈ ψ.source, M (q : S) = modelBump idx ε r (ψ q)) ∧
      (∀ q ∉ Uψ ψ, M q = 0) ∧
      (∀ q : S, boundaryModel.IsBoundaryPoint q →
        (M : S → ℝ) =ᶠ[𝓝 q] (fun _ => 0)) ∧
      ContMDiff (𝓘(ℝ).prod boundaryModel) 𝓘(ℝ) ∞
        (fun z : ℝ × S => f z.2 - z.1 * M z.2) := by
  rcases hCore with ⟨_, _, hU, hψ, hψI, hLift, _, hr, hBall⟩
  have hSupp := modelBump_tsupport_subset idx ε r hε hr hSmall
  have hK : IsCompact (tsupport (modelBump idx ε r)) :=
    (isCompact_closedBall (0 : Plane) (2 * r)).of_isClosed_subset isClosed_closure hSupp
  have hKT : tsupport (modelBump idx ε r) ⊆ ψ.target := by
    intro z hz
    apply hBall
    have hz' : ‖z‖ ≤ 2 * r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hSupp hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (show ‖z‖ ≤ 4 * r by linarith)
  obtain ⟨M, hEq, hZero, hCompact, hSupport, hBoundary⟩ :=
    exists_original_chart_supported_scalar ψ hU hψ hψI hLift
      (modelBump idx ε r) (modelBump_contDiff idx ε r) hK hKT
  refine ⟨M, hCompact, ?_, ?_, hEq, hZero, hBoundary, ?_⟩
  · rintro q hq
    obtain ⟨z, ⟨hzT, hzSupp⟩, rfl⟩ := hSupport hq
    exact ⟨z, ⟨hzT, hSupp hzSupp⟩, rfl⟩
  · intro q
    by_cases hq : q ∈ Uψ ψ
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [hEq x hx]
      exact modelBump_bounds idx ε r hε (ψ x)
    · rw [hZero q hq]
      constructor <;> positivity
  · exact (f.contMDiff.comp contMDiff_snd).sub
      (contMDiff_fst.mul (M.contMDiff.comp contMDiff_snd))

end SingleCritical

private theorem time_mul_model_bounds (ε : ℝ) (hε : 0 < ε) (t : Time)
    {m : ℝ} (hm : 0 ≤ m ∧ m ≤ 3 * ε) :
    -(3 * ε / 4) ≤ (t : ℝ) * m ∧ (t : ℝ) * m ≤ 15 * ε / 4 := by
  have ht := time_bounds t
  by_cases hT : 0 ≤ (t : ℝ)
  · have hP : 0 ≤ (t : ℝ) * m := mul_nonneg hT hm.1
    have hU := mul_le_mul_of_nonneg_left hm.2 hT
    constructor <;> nlinarith
  · have hT' : (t : ℝ) ≤ 0 := le_of_lt (lt_of_not_ge hT)
    have hN : (t : ℝ) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hT' hm.1
    have hL := mul_le_mul_of_nonpos_left hm.2 hT'
    constructor <;> nlinarith

private theorem birth_model_level (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hSmall : 128 * ε < r ^ 2) (t : Time) {z : Plane}
    (hLevel : Q 0 z - (t : ℝ) * modelBump 0 ε r z = ε - 2 * ε * (t : ℝ)) :
    ‖z‖ ^ 2 < r ^ 2 ∧ ‖z‖ ^ 2 = ε * (1 + (t : ℝ)) ∧ 0 < ‖z‖ ^ 2 := by
  have ht := time_bounds t
  have hM := modelBump_bounds 0 ε r hε z
  have htM := time_mul_model_bounds ε hε t hM
  have hQ : Q 0 z = ‖z‖ ^ 2 := by rw [plane_norm_sq]; simp [Q]
  rw [hQ] at hLevel
  have hN : ‖z‖ ^ 2 < r ^ 2 := by nlinarith
  have hRatio : ‖z‖ ^ 2 / r ^ 2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hr)).mpr
    exact hN.le
  have hBump : modelBump 0 ε r z = 3 * ε := by
    simp only [modelBump, Fin.val_zero, zero_ne_one, ite_false, χ_one hRatio, mul_one]
  rw [hBump] at hLevel
  refine ⟨hN, by nlinarith, ?_⟩
  nlinarith

private theorem cap_model_level_empty (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hSmall : 128 * ε < r ^ 2) (t : Time) (z : Plane) :
    Q 2 z - (t : ℝ) * modelBump 2 ε r z ≠ ε - 2 * ε * (t : ℝ) := by
  intro hLevel
  have ht := time_bounds t
  have hM := modelBump_bounds 2 ε r hε z
  have htM := time_mul_model_bounds ε hε t hM
  have hQ : Q 2 z = -(‖z‖ ^ 2) := by rw [plane_norm_sq]; simp [Q]; ring
  rw [hQ] at hLevel
  have hN : ‖z‖ ^ 2 < r ^ 2 := by nlinarith
  have hRatio : ‖z‖ ^ 2 / r ^ 2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hr)).mpr
    exact hN.le
  have hBump : modelBump 2 ε r z = 3 * ε := by
    simp [modelBump, χ_one hRatio]
  rw [hBump] at hLevel
  nlinarith [sq_nonneg ‖z‖]

private theorem saddle_model_level (ε r : ℝ) (hε : 0 < ε) (t : Time) {z : Plane}
    (hLevel : Q 1 z - (t : ℝ) * modelBump 1 ε r z = ε - 2 * ε * (t : ℝ)) :
    z 1 ^ 2 = Bt ε t (z 0) ∧ 0 < z 1 ^ 2 ∧
      (μ ε (z 0 ^ 2) = 0 ∨ z 1 ^ 2 < 9 * ε) := by
  have ht := time_bounds t
  have hμ := μ_bounds ε hε (sq_nonneg (z 0))
  have hχ := χ_bounds (z 1 ^ 2 / (9 * ε))
  have hProd : 0 ≤ μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) ∧
      μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) ≤ 2 * ε := by
    refine ⟨mul_nonneg hμ.1 hχ.1, ?_⟩
    have hP := mul_le_mul_of_nonneg_left hχ.2 hμ.1
    nlinarith
  change -(z 0 ^ 2) + z 1 ^ 2 -
    (t : ℝ) * (μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε))) =
      ε - 2 * ε * (t : ℝ) at hLevel
  have hCut : μ ε (z 0 ^ 2) = 0 ∨ z 1 ^ 2 < 9 * ε := by
    by_cases hZero : μ ε (z 0 ^ 2) = 0
    · exact Or.inl hZero
    · right
      have hU : z 0 ^ 2 < 9 * ε / 4 := by
        by_contra hU
        exact hZero (μ_upper_tail ε hε (le_of_not_gt hU))
      have hCoeff : 0 ≤ 2 * ε - μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) ∧
          2 * ε - μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) ≤ 2 * ε := by
        constructor <;> linarith
      have hTCoeff : -(ε / 2) ≤ (t : ℝ) *
          (2 * ε - μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε))) := by
        by_cases hT : 0 ≤ (t : ℝ)
        · have hP := mul_nonneg hT hCoeff.1
          linarith
        · have hL := mul_le_mul_of_nonpos_left hCoeff.2
            (le_of_lt (lt_of_not_ge hT))
          nlinarith
      nlinarith
  have hMC : μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) = μ ε (z 0 ^ 2) := by
    rcases hCut with hZero | hV
    · rw [hZero, zero_mul]
    · have hRatio : z 1 ^ 2 / (9 * ε) ≤ 1 := by
        apply (div_le_one (by positivity : 0 < 9 * ε)).mpr
        exact hV.le
      rw [χ_one hRatio, mul_one]
  have hBt : z 1 ^ 2 = Bt ε t (z 0) := by
    rw [hMC] at hLevel
    rw [Bt, B_eq_add]
    nlinarith
  refine ⟨hBt, ?_, hCut⟩
  rw [hBt]
  exact positive_Bt ε hε t (z 0)

private def modelScalar (idx : Fin 3) (ε r t : ℝ) (z : Plane) : ℝ :=
  Q idx z - t * modelBump idx ε r z

private theorem Q_contDiff (idx : Fin 3) : ContDiff ℝ ∞ (Q idx) := by
  fin_cases idx
  · change ContDiff ℝ ∞ (fun z : Plane => z 0 ^ 2 + z 1 ^ 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : Plane => -(z 0 ^ 2) + z 1 ^ 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : Plane => -(z 0 ^ 2) - z 1 ^ 2)
    fun_prop

private theorem modelScalar_contDiff (idx : Fin 3) (ε r t : ℝ) :
    ContDiff ℝ ∞ (modelScalar idx ε r t) :=
  (Q_contDiff idx).sub (contDiff_const.mul (modelBump_contDiff idx ε r))

private theorem deriv_curve_zero_of_fderiv_zero {F : Plane → ℝ}
    (hF : ContDiff ℝ ∞ F) {z : Plane} (hZero : fderiv ℝ F z = 0)
    (d : ℝ → Plane) (hd : ContDiff ℝ ∞ d) (x : ℝ) (hBase : d x = z) :
    deriv (fun s : ℝ => F (d s)) x = 0 := by
  have hFD : HasFDerivAt F (0 : Plane →L[ℝ] ℝ) (d x) := by
    simpa only [hBase, hZero] using (hF.differentiable (by simp) z).hasFDerivAt
  have hComp := hFD.comp x (hd.differentiable (by simp) x).hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.zero_comp, zero_apply] using
    hComp.hasDerivAt.deriv

private theorem plane_smul_norm_sq (x : ℝ) (z : Plane) :
    ‖x • z‖ ^ 2 = x ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem birth_model_fderiv_ne_zero (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hSmall : 128 * ε < r ^ 2) (t : Time) {z : Plane}
    (hLevel : modelScalar 0 ε r t z = ε - 2 * ε * (t : ℝ)) :
    fderiv ℝ (modelScalar 0 ε r t) z ≠ 0 := by
  intro hZero
  obtain ⟨hRadius, _, hNZ⟩ := birth_model_level ε r hε hr hSmall t hLevel
  have hRatio : ‖z‖ ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr hRadius
  have hRad : HasDerivAt (fun w : ℝ => 3 * ε * χ (w / r ^ 2)) 0 (‖z‖ ^ 2) := by
    convert radial_hasDerivAt ε r (‖z‖ ^ 2) using 1
    rw [χ_deriv_zero_low hRatio]
    ring
  have hN : HasDerivAt (fun x : ℝ => x ^ 2 * ‖z‖ ^ 2) (2 * ‖z‖ ^ 2) 1 := by
    convert ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (‖z‖ ^ 2) using 1 <;> norm_num
  have hRG := hRad.comp_of_eq 1 hN (by simp)
  have hDer : HasDerivAt (fun x : ℝ => modelScalar 0 ε r t (x • z))
      (2 * ‖z‖ ^ 2) 1 := by
    convert hN.sub (hRG.const_mul (t : ℝ)) using 1
    · funext x
      have hQ : Q 0 (x • z) = ‖x • z‖ ^ 2 := by rw [plane_norm_sq]; simp [Q]
      simp only [modelScalar, hQ, modelBump, Fin.val_zero, zero_ne_one, ite_false,
        plane_smul_norm_sq, Function.comp_def]
      rfl
    · simp
  have hCurve : ContDiff ℝ ∞ (fun x : ℝ => x • z) := contDiff_id.smul contDiff_const
  have hDZero := deriv_curve_zero_of_fderiv_zero (modelScalar_contDiff 0 ε r t)
    hZero (fun x : ℝ => x • z) hCurve 1 (by simp)
  rw [hDer.deriv] at hDZero
  nlinarith

private theorem saddle_model_fderiv_ne_zero (ε r : ℝ) (hε : 0 < ε)
    (t : Time) {z : Plane}
    (hLevel : modelScalar 1 ε r t z = ε - 2 * ε * (t : ℝ)) :
    fderiv ℝ (modelScalar 1 ε r t) z ≠ 0 := by
  intro hZero
  obtain ⟨_, hVPos, hCut⟩ := saddle_model_level ε r hε t hLevel
  have hProdZero : μ ε (z 0 ^ 2) * deriv χ (z 1 ^ 2 / (9 * ε)) = 0 := by
    rcases hCut with hμ | hV
    · rw [hμ, zero_mul]
    · have hRatio : z 1 ^ 2 / (9 * ε) < 1 :=
        (div_lt_one (by positivity : 0 < 9 * ε)).mpr hV
      rw [χ_deriv_zero_low hRatio, mul_zero]
  have hSq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z 1) (z 1) := by
    convert (hasDerivAt_id (z 1)).pow 2 using 1 <;> first | rfl | simp
  have hχ := (χ_contDiff.differentiable (by simp) (z 1 ^ 2 / (9 * ε))).hasDerivAt
  have hχSq := hχ.comp (z 1) (hSq.div_const (9 * ε))
  have hDer : HasDerivAt
      (fun x : ℝ => modelScalar 1 ε r t (pairPlaneEquiv (z 0, x))) (2 * z 1) (z 1) := by
    convert (hSq.const_add (-(z 0 ^ 2))).sub
      ((hχSq.const_mul (μ ε (z 0 ^ 2))).const_mul (t : ℝ)) using 1
    · funext x
      simp [modelScalar, Q, modelBump, pairPlane_zero, pairPlane_one]
    · change 2 * z 1 = 2 * z 1 - (t : ℝ) *
        (μ ε (z 0 ^ 2) * (deriv χ (z 1 ^ 2 / (9 * ε)) * (2 * z 1 / (9 * ε))))
      calc
        2 * z 1 = 2 * z 1 - (t : ℝ) *
            ((μ ε (z 0 ^ 2) * deriv χ (z 1 ^ 2 / (9 * ε))) * (2 * z 1 / (9 * ε))) := by
          rw [hProdZero]
          ring
        _ = 2 * z 1 - (t : ℝ) *
            (μ ε (z 0 ^ 2) * (deriv χ (z 1 ^ 2 / (9 * ε)) * (2 * z 1 / (9 * ε)))) := by ring
  have hCurve : ContDiff ℝ ∞ (fun x : ℝ => pairPlaneEquiv (z 0, x)) :=
    pairPlaneEquiv.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hBase : pairPlaneEquiv (z 0, z 1) = z := pairPlaneEquiv.apply_symm_apply z
  have hDZero := deriv_curve_zero_of_fderiv_zero (modelScalar_contDiff 1 ε r t)
    hZero (fun x : ℝ => pairPlaneEquiv (z 0, x)) hCurve (z 1) hBase
  rw [hDer.deriv] at hDZero
  nlinarith

/-- Every actual moving model boundary is spatially regular on the entire
open time buffer. The cap case has no local moving boundary at all. -/
theorem moving_model_fderiv_ne_zero (idx : Fin 3) (ε r : ℝ) (hε : 0 < ε)
    (hr : 0 < r) (hSmall : 128 * ε < r ^ 2) (t : Time) (z : Plane)
    (hLevel : Q idx z - (t : ℝ) * modelBump idx ε r z = ε - 2 * ε * (t : ℝ)) :
    fderiv ℝ (fun w : Plane => Q idx w - (t : ℝ) * modelBump idx ε r w) z ≠ 0 := by
  fin_cases idx
  · exact birth_model_fderiv_ne_zero ε r hε hr hSmall t hLevel
  · exact saddle_model_fderiv_ne_zero ε r hε t hLevel
  · exact (cap_model_level_empty ε r hε hr hSmall t z hLevel).elim

private theorem ordinary_scalar_fderiv_zero {F : Plane → ℝ} {z : Plane}
    (hZero : mfderiv ordinaryModel 𝓘(ℝ) F z = 0) : fderiv ℝ F z = 0 := by
  change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) F z = 0 at hZero
  rw [mfderiv_eq_fderiv] at hZero
  ext v
  apply ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm).injective
  have hV := congrArg
    (fun A => A ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) hZero
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, zero_apply, map_zero] using hV

section SingleCritical
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]

omit [T2Space S] in
/-- Spatial regularity holds on the entire ORIGINAL moving level, including
outside the compact chart support. Only the actual inverse chart differential
is used: no global smoothness of the total raw coordinate function is assumed. -/
theorem chart_model_moving_regular (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (hSupp : tsupport (M : S → ℝ) ⊆ imageψ ψ (Metric.closedBall 0 (2 * r)))
    (hEq : ∀ q ∈ ψ.source, M (q : S) = modelBump idx ε r (ψ q)) :
    ∀ (t : Time) (q : S), f q - (t : ℝ) * M q =
      f (p : S) + ε - 2 * ε * (t : ℝ) →
        ¬IsCritical (fun x : S => f x - (t : ℝ) * M x) q := by
  rcases hSigned with ⟨hCore, hε, hSmall, _, hWindow, _⟩
  rcases hCore with ⟨hpS, _, _, _, _, hLift, hFeq, hr, _⟩
  have hSuppU : tsupport (M : S → ℝ) ⊆ Uψ ψ := by
    rintro q hq
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hSupp hq
    exact ⟨ψ.symm z, ψ.map_target hz, rfl⟩
  intro t q hLevel hCrit
  let g : S → ℝ := fun x => f x - (t : ℝ) * M x
  have hg : ContMDiff boundaryModel 𝓘(ℝ) ∞ g :=
    f.contMDiff.sub (contMDiff_const.mul M.contMDiff)
  by_cases hqU : q ∈ Uψ ψ
  · obtain ⟨x, hx, rfl⟩ := hqU
    let z : Plane := ψ x
    have hz : z ∈ ψ.target := ψ.map_source hx
    have hInv : (ψ.symm z : S) = (x : S) := by rw [ψ.left_inv hx]
    have hLiftAt := hLift.contMDiffAt (ψ.open_target.mem_nhds hz)
    have hComp : mfderiv ordinaryModel 𝓘(ℝ)
        (fun y : Plane => g (ψ.symm y : S)) z = 0 := by
      change mfderiv ordinaryModel 𝓘(ℝ)
        (g ∘ fun y : Plane => (ψ.symm y : S)) z = 0
      rw [mfderiv_comp z
        (hg.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
        (hLiftAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))]
      change mfderiv boundaryModel 𝓘(ℝ) g (ψ.symm z : S) ∘L _ = 0
      rw [hInv]
      change mfderiv boundaryModel 𝓘(ℝ) g (x : S) = 0 at hCrit
      rw [hCrit, ContinuousLinearMap.zero_comp]
    have hCompZero := ordinary_scalar_fderiv_zero hComp
    have he : (fun y : Plane => g (ψ.symm y : S)) =ᶠ[𝓝 z]
        (fun y : Plane => f (p : S) + modelScalar idx ε r t y) := by
      filter_upwards [ψ.open_target.mem_nhds hz] with y hy
      dsimp only [g, modelScalar]
      rw [hFeq (ψ.symm y) (ψ.map_target hy),
        hEq (ψ.symm y) (ψ.map_target hy), ψ.right_inv hy]
      ring
    rw [he.fderiv_eq, fderiv_const_add] at hCompZero
    have hModelLevel : Q idx z - (t : ℝ) * modelBump idx ε r z =
        ε - 2 * ε * (t : ℝ) := by
      rw [hFeq x hx, hEq x hx] at hLevel
      dsimp only [z]
      linarith
    exact moving_model_fderiv_ne_zero idx ε r hε hr hSmall t z hModelLevel hCompZero
  · have hOutside : q ∉ tsupport (M : S → ℝ) := fun hq => hqU (hSuppU hq)
    have hZero : (M : S → ℝ) =ᶠ[𝓝 q] (fun _ => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp hOutside
    have hGerm : g =ᶠ[𝓝 q] (f : S → ℝ) := by
      filter_upwards [hZero] with x hx
      simp only [g, hx, mul_zero, sub_zero]
    have hFcrit : q ∈ criticalLocus f := (isCritical_congr_germ hGerm).mp hCrit
    have hValue : f q = f (p : S) + ε - 2 * ε * (t : ℝ) := by
      have hMq : M q = 0 := hZero.eq_of_nhds
      simpa only [hMq, mul_zero, sub_zero] using hLevel
    have ht := time_bounds t
    have hWin : f q ∈ Icc (f (p : S) - 4 * ε) (f (p : S) + 4 * ε) := by
      constructor <;> nlinarith
    have hqp := hWindow q hFcrit hWin
    subst q
    exact hqU ⟨p, hpS, rfl⟩

end SingleCritical

private def modelHomeomorph (idx : Fin 3) (ε : ℝ) (hε : 0 < ε) (t : Time) : Plane ≃ₜ Plane where
  toFun := L idx ε t
  invFun := Linv idx ε t
  left_inv := (model_match_contract idx ε hε).2.2.1 t |>.1
  right_inv := (model_match_contract idx ε hε).2.2.1 t |>.2
  continuous_toFun := (model_match_contract idx ε hε).1.continuous.comp
    (continuous_const.prodMk continuous_id)
  continuous_invFun := (model_match_contract idx ε hε).2.1.continuous.comp
    (continuous_const.prodMk continuous_id)

private theorem L_at_zero (idx : Fin 3) (ε : ℝ) (hε : 0 < ε) (t : Time)
    (ht : (t : ℝ) = 0) (z : Plane) : L idx ε t z = z := by
  fin_cases idx
  · simp [L, ht]
  · have hDen : z 0 ^ 2 + ε ≠ 0 := ne_of_gt (by positivity)
    change pairPlaneEquiv
      (z 0, z 1 * Real.sqrt (Bt ε t (z 0) / (z 0 ^ 2 + ε))) = z
    simp only [Bt, ht, sub_zero, one_mul, zero_mul, add_zero, div_self hDen,
      Real.sqrt_one, mul_one]
    exact pairPlaneEquiv.apply_symm_apply z
  · simp [L]

section SingleCritical
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]

/-- The actual local matching source; it is an open chart restriction. -/
def port (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ) : Set (SurfaceInterior S) :=
  ψ.source ∩ ψ ⁻¹' Metric.ball 0 (r / 4)

private theorem port_open (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ) :
    IsOpen (port ψ r) := ψ.isOpen_inter_preimage Metric.isOpen_ball

private def localPhi (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hε : 0 < ε) (t : Time) :
    OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S) :=
  ((ψ.transHomeomorph (modelHomeomorph idx ε hε t)).trans ψ.symm).restrOpen
    (port ψ r) (port_open ψ r)

private theorem localPhi_apply (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hε : 0 < ε) (t : Time) (q : SurfaceInterior S) :
    localPhi idx ψ ε r hε t q = ψ.symm (L idx ε t (ψ q)) := rfl

private theorem localPhi_symm_apply (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hε : 0 < ε) (t : Time) (q : SurfaceInterior S) :
    (localPhi idx ψ ε r hε t).symm q = ψ.symm (Linv idx ε t (ψ q)) := rfl

private theorem ball_chart_target
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) {r : ℝ} (hr : 0 < r)
    (hBall : Metric.closedBall 0 (4 * r) ⊆ ψ.target) {z : Plane}
    (hz : z ∈ Metric.ball 0 (r / 4)) : z ∈ ψ.target := by
  apply hBall
  have hN : ‖z‖ < r / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (show ‖z‖ ≤ 4 * r by linarith)

private theorem L_ball_chart_target (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hBall : Metric.closedBall 0 (4 * r) ⊆ ψ.target)
    (t : Time) {z : Plane} (hz : z ∈ Metric.ball 0 (r / 4)) :
    L idx ε t z ∈ ψ.target := by
  have hB := ((model_match_contract idx ε hε).2.2.2 t z).1
  have hN : ‖z‖ < r / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  apply hBall
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (show ‖L idx ε t z‖ ≤ 4 * r by linarith)

private theorem localPhi_source (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hBall : Metric.closedBall 0 (4 * r) ⊆ ψ.target)
    (t : Time) : (localPhi idx ψ ε r hε t).source = port ψ r := by
  change (ψ.source ∩ {q | L idx ε t (ψ q) ∈ ψ.target}) ∩ port ψ r = port ψ r
  apply inter_eq_right.mpr
  intro q hq
  exact ⟨hq.1, L_ball_chart_target idx ψ hε hr hBall t hq.2⟩

private theorem localPhi_target (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hBall : Metric.closedBall 0 (4 * r) ⊆ ψ.target)
    (t : Time) :
    (localPhi idx ψ ε r hε t).target = ψ.symm '' (L idx ε t '' Metric.ball 0 (r / 4)) := by
  rw [← (localPhi idx ψ ε r hε t).image_source_eq_target,
    localPhi_source idx ψ hε hr hBall t]
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨L idx ε t (ψ x), ⟨ψ x, hx.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzT := ball_chart_target ψ hr hBall hz
    have hx : ψ.symm z ∈ port ψ r :=
      ⟨ψ.map_target hzT, by simpa only [mem_preimage, ψ.right_inv hzT] using hz⟩
    refine ⟨ψ.symm z, hx, ?_⟩
    rw [localPhi_apply, ψ.right_inv hzT]

private theorem localPhi_target_condition (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hBall : Metric.closedBall 0 (4 * r) ⊆ ψ.target)
    (t : Time) (q : SurfaceInterior S) :
    q ∈ (localPhi idx ψ ε r hε t).target ↔
      q ∈ ψ.source ∧ Linv idx ε t (ψ q) ∈ Metric.ball 0 (r / 4) := by
  rw [localPhi_target idx ψ hε hr hBall t]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzL := L_ball_chart_target idx ψ hε hr hBall t hz
    refine ⟨ψ.map_target hzL, ?_⟩
    rw [ψ.right_inv hzL, (model_match_contract idx ε hε).2.2.1 t |>.1 z]
    exact hz
  · rintro ⟨hq, hz⟩
    refine ⟨ψ q, ⟨Linv idx ε t (ψ q), hz,
      (model_match_contract idx ε hε).2.2.1 t |>.2 (ψ q)⟩, ψ.left_inv hq⟩

variable [IsManifold boundaryModel ∞ S]

set_option maxHeartbeats 6000000 in
/-- The selected chart generates actual local maps. Both inverse directions
are smooth on the WHOLE actual variable target, not just its center germ. -/
theorem exists_chart_local_model_maps (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hε : 0 < ε) :
    ∃ Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S),
      (∀ t : Time, (Φ t).source = port ψ r ∧
        (Φ t).target = ψ.symm '' (L idx ε t '' Metric.ball 0 (r / 4)) ∧
        ContMDiffOn ordinaryModel ordinaryModel ∞ (Φ t) (Φ t).source ∧
        ContMDiffOn ordinaryModel ordinaryModel ∞ (Φ t).symm (Φ t).target) ∧
      (∀ (t : Time) (q : SurfaceInterior S), q ∈ port ψ r →
        ψ (Φ t q) = L idx ε t (ψ q)) ∧
      (∀ (t : Time) (q : SurfaceInterior S), (t : ℝ) = 0 → q ∈ port ψ r → Φ t q = q) ∧
      ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
        (fun z : Time × SurfaceInterior S => Φ z.1 z.2) (univ ×ˢ port ψ r) ∧
      IsOpen {z : Time × SurfaceInterior S | z.2 ∈ (Φ z.1).target} ∧
      ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
        (fun z : Time × SurfaceInterior S => (Φ z.1).symm z.2)
        {z : Time × SurfaceInterior S | z.2 ∈ (Φ z.1).target} := by
  rcases hCore with ⟨_, _, _, hψ, hψI, _, _, hr, hBall⟩
  let Φ := localPhi idx ψ ε r hε
  let V : Set (Time × SurfaceInterior S) := univ ×ˢ ψ.source
  let D : Set (Time × SurfaceInterior S) := {z | z.2 ∈ (Φ z.1).target}
  have hDCond : ∀ z : Time × SurfaceInterior S,
      z ∈ D ↔ z.2 ∈ ψ.source ∧ Linv idx ε z.1 (ψ z.2) ∈ Metric.ball 0 (r / 4) :=
    fun z => localPhi_target_condition idx ψ hε hr hBall z.1 z.2
  have hCoordV : ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × SurfaceInterior S => ψ z.2) V :=
    hψ.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)
  have hInverseCoordV : ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × SurfaceInterior S => Linv idx ε z.1 (ψ z.2)) V :=
    (model_match_contract idx ε hε).2.1.comp_contMDiffOn
      (contMDiff_fst.contMDiffOn.prodMk hCoordV)
  have hDOpen : IsOpen D := by
    have hO : IsOpen (V ∩ (fun z : Time × SurfaceInterior S =>
        Linv idx ε z.1 (ψ z.2)) ⁻¹' Metric.ball 0 (r / 4)) :=
      hInverseCoordV.continuousOn.isOpen_inter_preimage
        (isOpen_univ.prod ψ.open_source) Metric.isOpen_ball
    have he : D = V ∩ (fun z : Time × SurfaceInterior S =>
        Linv idx ε z.1 (ψ z.2)) ⁻¹' Metric.ball 0 (r / 4) := by
      ext z
      simp only [hDCond, V, mem_inter_iff, mem_prod, mem_univ, true_and, mem_preimage]
    rw [he]
    exact hO
  have hInverseJointRaw : ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × SurfaceInterior S => ψ.symm (Linv idx ε z.1 (ψ z.2))) D :=
    hψI.comp (hInverseCoordV.mono (fun z hz => ⟨mem_univ _, (hDCond z).mp hz |>.1⟩))
      (fun z hz => ball_chart_target ψ hr hBall ((hDCond z).mp hz |>.2))
  have hInverseJoint : ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × SurfaceInterior S => (Φ z.1).symm z.2) D :=
    hInverseJointRaw.congr (fun z _ => localPhi_symm_apply idx ψ ε r hε z.1 z.2)
  have hForwardCoord : ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × SurfaceInterior S => L idx ε z.1 (ψ z.2)) (univ ×ˢ port ψ r) :=
    (model_match_contract idx ε hε).1.comp_contMDiffOn
      (contMDiff_fst.contMDiffOn.prodMk
        (hCoordV.mono (fun z hz => ⟨hz.1, hz.2.1⟩)))
  have hForwardJointRaw : ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × SurfaceInterior S => ψ.symm (L idx ε z.1 (ψ z.2))) (univ ×ˢ port ψ r) :=
    hψI.comp hForwardCoord (fun z hz => L_ball_chart_target idx ψ hε hr hBall z.1 hz.2.2)
  have hForwardJoint : ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
      (fun z : Time × SurfaceInterior S => Φ z.1 z.2) (univ ×ˢ port ψ r) :=
    hForwardJointRaw.congr (fun z _ => localPhi_apply idx ψ ε r hε z.1 z.2)
  refine ⟨Φ, ?_, ?_, ?_, hForwardJoint, hDOpen, hInverseJoint⟩
  · intro t
    have hPlaneSlice : ContMDiff ordinaryModel (𝓘(ℝ).prod ordinaryModel) ∞
        (fun z : Plane => (t, z)) := contMDiff_const.prodMk contMDiff_id
    have hLSlice : ContMDiff ordinaryModel ordinaryModel ∞ (L idx ε t) :=
      (model_match_contract idx ε hε).1.comp hPlaneSlice
    have hInvSlice : ContMDiff ordinaryModel ordinaryModel ∞ (Linv idx ε t) :=
      (model_match_contract idx ε hε).2.1.comp hPlaneSlice
    refine ⟨localPhi_source idx ψ hε hr hBall t,
      localPhi_target idx ψ hε hr hBall t, ?_, ?_⟩
    · rw [localPhi_source idx ψ hε hr hBall t]
      change ContMDiffOn ordinaryModel ordinaryModel ∞
        (fun q => ψ.symm (L idx ε t (ψ q))) (port ψ r)
      exact hψI.comp (hLSlice.comp_contMDiffOn (hψ.mono (fun _ hq => hq.1)))
        (fun _ hq => L_ball_chart_target idx ψ hε hr hBall t hq.2)
    · change ContMDiffOn ordinaryModel ordinaryModel ∞
        (fun q => ψ.symm (Linv idx ε t (ψ q))) (Φ t).target
      exact hψI.comp (hInvSlice.comp_contMDiffOn
        (hψ.mono (fun q hq => (hDCond (t,q)).mp hq |>.1)))
        (fun q hq => ball_chart_target ψ hr hBall ((hDCond (t,q)).mp hq |>.2))
  · intro t q hq
    rw [localPhi_apply, ψ.right_inv (L_ball_chart_target idx ψ hε hr hBall t hq.2)]
  · intro t q ht hq
    rw [localPhi_apply, L_at_zero idx ε hε t ht, ψ.left_inv hq.1]

end SingleCritical

/-! ## Whole model sublevels, including the cutoff transition region -/

/-- The vertical cutoff creates no extra saddle sublevel components anywhere
in the whole chart. Its transition region is excluded by an actual inequality. -/
theorem saddle_model_sublevel_iff (ε r : ℝ) (hε : 0 < ε) (t : Time) (z : Plane) :
    Q 1 z - (t : ℝ) * modelBump 1 ε r z ≤ ε - 2 * ε * (t : ℝ) ↔
      z 1 ^ 2 ≤ Bt ε t (z 0) := by
  have ht := time_bounds t
  have hμ := μ_bounds ε hε (sq_nonneg (z 0))
  have hχ := χ_bounds (z 1 ^ 2 / (9 * ε))
  have hProd : 0 ≤ μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) ∧
      μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) ≤ 2 * ε := by
    refine ⟨mul_nonneg hμ.1 hχ.1, ?_⟩
    have hP := mul_le_mul_of_nonneg_left hχ.2 hμ.1
    nlinarith
  have hBt : Bt ε t (z 0) = z 0 ^ 2 + ε +
      (t : ℝ) * (μ ε (z 0 ^ 2) - 2 * ε) := by
    rw [Bt, B_eq_add]
    ring
  have hFlat : μ ε (z 0 ^ 2) = 0 ∨ z 1 ^ 2 < 9 * ε →
      μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) = μ ε (z 0 ^ 2) := by
    rintro (hZero | hV)
    · rw [hZero, zero_mul]
    · rw [χ_one ((div_le_one (by positivity : 0 < 9 * ε)).mpr hV.le), mul_one]
  have hU : μ ε (z 0 ^ 2) ≠ 0 → z 0 ^ 2 < 9 * ε / 4 := by
    intro hNonzero
    by_contra hTooLarge
    exact hNonzero (μ_upper_tail ε hε (le_of_not_gt hTooLarge))
  change -(z 0 ^ 2) + z 1 ^ 2 -
    (t : ℝ) * (μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε))) ≤
      ε - 2 * ε * (t : ℝ) ↔ z 1 ^ 2 ≤ Bt ε t (z 0)
  constructor
  · intro hSub
    have hCut : μ ε (z 0 ^ 2) = 0 ∨ z 1 ^ 2 < 9 * ε := by
      by_cases hZero : μ ε (z 0 ^ 2) = 0
      · exact Or.inl hZero
      · right
        have hu := hU hZero
        have hCoeff : 0 ≤ 2 * ε - μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) ∧
            2 * ε - μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε)) ≤ 2 * ε := by
          constructor <;> linarith
        have hLower : -(ε / 2) ≤ (t : ℝ) *
            (2 * ε - μ ε (z 0 ^ 2) * χ (z 1 ^ 2 / (9 * ε))) := by
          by_cases hT : 0 ≤ (t : ℝ)
          · have hP := mul_nonneg hT hCoeff.1
            linarith
          · have hL := mul_le_mul_of_nonpos_left hCoeff.2 (le_of_lt (lt_of_not_ge hT))
            nlinarith
        nlinarith
    rw [hFlat hCut] at hSub
    rw [hBt]
    nlinarith
  · intro hSub
    have hCut : μ ε (z 0 ^ 2) = 0 ∨ z 1 ^ 2 < 9 * ε := by
      by_cases hZero : μ ε (z 0 ^ 2) = 0
      · exact Or.inl hZero
      · right
        have hu := hU hZero
        have hHeight := (Bt_bounds ε hε t (z 0)).2.2
        nlinarith
    rw [hFlat hCut]
    rw [hBt] at hSub
    nlinarith

/-- The birth endpoint is exactly the full closed Cartesian model disk. -/
theorem birth_model_endpoint_iff (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hSmall : 128 * ε < r ^ 2) (z : Plane) :
    Q 0 z - modelBump 0 ε r z ≤ -ε ↔ ‖z‖ ^ 2 ≤ 2 * ε := by
  have hQ : Q 0 z = ‖z‖ ^ 2 := by rw [plane_norm_sq]; simp [Q]
  have hM := modelBump_bounds 0 ε r hε z
  rw [hQ]
  constructor
  · intro hSub
    linarith
  · intro hN
    have hRatio : ‖z‖ ^ 2 / r ^ 2 ≤ 1 := by
      apply (div_le_one (sq_pos_of_pos hr)).mpr
      linarith
    have hFlat : modelBump 0 ε r z = 3 * ε := by
      simp only [modelBump, Fin.val_zero, zero_ne_one, ite_false, χ_one hRatio, mul_one]
    rw [hFlat]
    linarith

/-- The cap endpoint fills the whole actual local chart; outside the central
cap the same chart points were already in the old lower sublevel. -/
theorem cap_model_endpoint_sublevel (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hSmall : 128 * ε < r ^ 2) (z : Plane) :
    Q 2 z - modelBump 2 ε r z ≤ -ε := by
  have hQ : Q 2 z = -(‖z‖ ^ 2) := by rw [plane_norm_sq]; simp [Q]; ring
  rw [hQ]
  have hM := modelBump_bounds 2 ε r hε z
  by_cases hOld : ε ≤ ‖z‖ ^ 2
  · linarith
  · have hRatio : ‖z‖ ^ 2 / r ^ 2 ≤ 1 := by
      apply (div_le_one (sq_pos_of_pos hr)).mpr
      linarith
    have hFlat : modelBump 2 ε r z = 3 * ε := by
      simp [modelBump, χ_one hRatio]
    rw [hFlat]
    nlinarith [sq_nonneg ‖z‖]

private theorem model_local_sublevel_matching (idx : Fin 3) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (hSmall : 128 * ε < r ^ 2)
    (t : Time) {z : Plane} (hz : z ∈ Metric.ball 0 (r / 4)) :
    (Q idx (L idx ε t z) - (t : ℝ) * modelBump idx ε r (L idx ε t z) ≤
      ε - 2 * ε * (t : ℝ) ↔ Q idx z ≤ ε) := by
  have hNorm := ((model_match_contract idx ε hε).2.2.2 t z).1
  have hzN : ‖z‖ < r / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hRadius : ‖L idx ε t z‖ ^ 2 < r ^ 2 := by
    nlinarith [norm_nonneg (L idx ε t z), norm_nonneg z]
  have hRatio : ‖L idx ε t z‖ ^ 2 / r ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hr)).mpr hRadius.le
  fin_cases idx
  · change (Q 0 (L 0 ε t z) - (t : ℝ) * modelBump 0 ε r (L 0 ε t z) ≤
      ε - 2 * ε * (t : ℝ) ↔ Q 0 z ≤ ε)
    change ‖L 0 ε t z‖ ^ 2 / r ^ 2 ≤ 1 at hRatio
    have hQ : Q 0 z = ‖z‖ ^ 2 := by rw [plane_norm_sq]; simp [Q]
    have hQL : Q 0 (L 0 ε t z) = (1 + (t : ℝ)) * ‖z‖ ^ 2 := by
      have hQ' : Q 0 (L 0 ε t z) = ‖L 0 ε t z‖ ^ 2 := by rw [plane_norm_sq]; simp [Q]
      rw [hQ']
      change ‖Real.sqrt (1 + (t : ℝ)) • z‖ ^ 2 = _
      rw [plane_smul_norm_sq, Real.sq_sqrt (positive_time t).le]
    have hM : modelBump 0 ε r (L 0 ε t z) = 3 * ε := by
      simp only [modelBump, Fin.val_zero, zero_ne_one, ite_false, χ_one hRatio, mul_one]
    rw [hQ, hQL, hM]
    constructor
    · intro h
      apply (mul_le_mul_iff_left₀ (positive_time t)).mp
      nlinarith
    · intro h
      have hProd := (mul_le_mul_iff_left₀ (positive_time t)).mpr h
      nlinarith
  · change (Q 1 (L 1 ε t z) - (t : ℝ) * modelBump 1 ε r (L 1 ε t z) ≤
      ε - 2 * ε * (t : ℝ) ↔ Q 1 z ≤ ε)
    rw [saddle_model_sublevel_iff ε r hε t]
    have hBase : 0 < z 0 ^ 2 + ε := by positivity
    have hBt := positive_Bt ε hε t (z 0)
    have hL0 : L 1 ε t z 0 = z 0 := by
      simp only [L, Fin.val_one, one_ne_zero, ite_false, ite_true, pairPlane_zero]
    have hL1 : L 1 ε t z 1 =
        z 1 * Real.sqrt (Bt ε t (z 0) / (z 0 ^ 2 + ε)) := by
      simp only [L, Fin.val_one, one_ne_zero, ite_false, ite_true, pairPlane_one]
    rw [hL0, hL1]
    change (z 1 * Real.sqrt (Bt ε t (z 0) / (z 0 ^ 2 + ε))) ^ 2 ≤
      Bt ε t (z 0) ↔ -(z 0 ^ 2) + z 1 ^ 2 ≤ ε
    rw [mul_pow, Real.sq_sqrt (div_pos hBt hBase).le, ← mul_div_assoc]
    constructor
    · intro h
      have hScaled := (div_le_iff₀ hBase).mp h
      have hOld : z 1 ^ 2 ≤ z 0 ^ 2 + ε :=
        (mul_le_mul_iff_left₀ hBt).mp (by simpa only [mul_comm] using hScaled)
      linarith
    · intro h
      have hOld : z 1 ^ 2 ≤ z 0 ^ 2 + ε := by linarith
      apply (div_le_iff₀ hBase).mpr
      have hScaled := mul_le_mul_of_nonneg_left hOld hBt.le
      simpa only [mul_comm] using hScaled
  · change (Q 2 (L 2 ε t z) - (t : ℝ) * modelBump 2 ε r (L 2 ε t z) ≤
      ε - 2 * ε * (t : ℝ) ↔ Q 2 z ≤ ε)
    change ‖L 2 ε t z‖ ^ 2 / r ^ 2 ≤ 1 at hRatio
    have hL : L 2 ε t z = z := by simp [L]
    have hQ : Q 2 z = -(‖z‖ ^ 2) := by rw [plane_norm_sq]; simp [Q]; ring
    have hM : modelBump 2 ε r (L 2 ε t z) = 3 * ε := by
      simp [modelBump, χ_one hRatio]
    rw [hM, hL, hQ]
    have hPositive := mul_pos hε (positive_time t)
    constructor <;> intro h <;> nlinarith [sq_nonneg ‖z‖]

section SingleCritical
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]

/-- The generated local modification contract; no global sublevel transport
or handle attachment is asserted here. -/
def Modification (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S)) : Prop :=
  IsCompact (tsupport (M : S → ℝ)) ∧
  tsupport (M : S → ℝ) ⊆ imageψ ψ (Metric.closedBall 0 (2 * r)) ∧
  (∀ q : S, 0 ≤ M q ∧ M q ≤ 3 * ε) ∧
  (∀ q ∈ ψ.source, M (q : S) = modelBump idx ε r (ψ q)) ∧
  (∀ q ∉ Uψ ψ, M q = 0) ∧
  (∀ q : S, boundaryModel.IsBoundaryPoint q →
    (M : S → ℝ) =ᶠ[𝓝 q] (fun _ => 0)) ∧
  ContMDiff (𝓘(ℝ).prod boundaryModel) 𝓘(ℝ) ∞
    (fun z : ℝ × S => f z.2 - z.1 * M z.2) ∧
  (∀ (t : Time) (q : S), f q - (t : ℝ) * M q =
    f (p : S) + ε - 2 * ε * (t : ℝ) →
      ¬IsCritical (fun x : S => f x - (t : ℝ) * M x) q) ∧
  (∀ t : Time, (Φ t).source = port ψ r ∧
    (Φ t).target = ψ.symm '' (L idx ε t '' Metric.ball 0 (r / 4)) ∧
    ContMDiffOn ordinaryModel ordinaryModel ∞ (Φ t) (Φ t).source ∧
    ContMDiffOn ordinaryModel ordinaryModel ∞ (Φ t).symm (Φ t).target) ∧
  (∀ (t : Time) (q : SurfaceInterior S), q ∈ port ψ r →
    ψ (Φ t q) = L idx ε t (ψ q) ∧
    (f (Φ t q : S) - (t : ℝ) * M (Φ t q : S) ≤
      f (p : S) + ε - 2 * ε * (t : ℝ) ↔ f (q : S) ≤ f (p : S) + ε)) ∧
  (∀ (t : Time) (q : SurfaceInterior S), (t : ℝ) = 0 → q ∈ port ψ r → Φ t q = q) ∧
  ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
    (fun z : Time × SurfaceInterior S => Φ z.1 z.2) (univ ×ˢ port ψ r) ∧
  IsOpen {z : Time × SurfaceInterior S | z.2 ∈ (Φ z.1).target} ∧
  ContMDiffOn (𝓘(ℝ).prod ordinaryModel) ordinaryModel ∞
    (fun z : Time × SurfaceInterior S => (Φ z.1).symm z.2)
    {z : Time × SurfaceInterior S | z.2 ∈ (Φ z.1).target}

/-- The same actual chart and arbitrary small scale generate actual M and Φ,
including complete spatial regularity and local sublevel matching for all time. -/
theorem exists_modification_on_signed_chart (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    ∃ (M : Scalar (S := S))
      (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S)),
      Modification f p idx ψ ε r M Φ := by
  have hCore := hSigned.1
  have hε := hSigned.2.1
  have hSmall := hSigned.2.2.1
  have hr := hCore.2.2.2.2.2.2.2.1
  have hBall := hCore.2.2.2.2.2.2.2.2
  have hFeq := hCore.2.2.2.2.2.2.1
  obtain ⟨M, hK, hSupp, hBounds, hEq, hZero, hBoundary, hJointG⟩ :=
    exists_chart_model_modification f p idx ψ ε r hCore hε hSmall
  obtain ⟨Φ, hPhi, hCoord, hTimeZero, hForward, hOpen, hInverse⟩ :=
    exists_chart_local_model_maps f p idx ψ ε r hCore hε
  have hRegular := chart_model_moving_regular f p idx ψ ε r hSigned M hSupp hEq
  refine ⟨M, Φ, hK, hSupp, hBounds, hEq, hZero, hBoundary, hJointG,
    hRegular, hPhi, ?_, hTimeZero, hForward, hOpen, hInverse⟩
  intro t q hq
  have hCoordinate := hCoord t q hq
  have hPhiTarget : Φ t q ∈ (Φ t).target :=
    (Φ t).map_source (by rw [(hPhi t).1]; exact hq)
  rw [(hPhi t).2.1] at hPhiTarget
  obtain ⟨_, ⟨z, hz, rfl⟩, hImage⟩ := hPhiTarget
  have hPhiSource : Φ t q ∈ ψ.source := by
    rw [← hImage]
    exact ψ.map_target (L_ball_chart_target idx ψ hε hr hBall t hz)
  refine ⟨hCoordinate, ?_⟩
  rw [hFeq (Φ t q) hPhiSource, hEq (Φ t q) hPhiSource, hCoordinate, hFeq q hq.1]
  have hMatch := model_local_sublevel_matching idx ε r hε hr hSmall t hq.2
  constructor
  · intro h
    have hModel : Q idx (L idx ε t (ψ q)) - (t : ℝ) *
        modelBump idx ε r (L idx ε t (ψ q)) ≤ ε - 2 * ε * (t : ℝ) := by linarith
    have hOld := hMatch.mp hModel
    linarith
  · intro h
    have hOld : Q idx (ψ q) ≤ ε := by linarith
    have hModel := hMatch.mpr hOld
    linarith

end SingleCritical

/-! ## Literal closed cells and collars on the unchanged original carrier -/

abbrev J := Icc (-1 : ℝ) 1
abbrev Rect := J × J
abbrev rectModel := (𝓡∂ 1).prod (𝓡∂ 1)
local instance j_lt_fact : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

def collarOpen (ε : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-ε / 2) (ε / 2), isOpen_Ioo⟩
abbrev CTime (ε : ℝ) := collarOpen ε

def rawCoord (ε : ℝ) (z : Rect) : Plane := pairPlaneEquiv
  ((z.1 : ℝ) * Real.sqrt (ε + ε * (z.2 : ℝ) ^ 2), Real.sqrt ε * (z.2 : ℝ))

def σ (i : Fin 2) : ℝ := if i.val = 0 then -1 else 1
def face (i : Fin 2) : J := ⟨σ i, by fin_cases i <;> norm_num [σ]⟩
def arcCoord (ε : ℝ) (i : Fin 2) (y : J) : Plane := pairPlaneEquiv
  (σ i * Real.sqrt (ε + ε * (y : ℝ) ^ 2), Real.sqrt ε * (y : ℝ))
def γ : Circle → Plane := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates
def arcStrip (ε : ℝ) (i : Fin 2) : Set Plane :=
  {z | 0 < σ i * z 0 ∧ |z 1 / Real.sqrt ε| ≤ 1 ∧
    z 0 ^ 2 - z 1 ^ 2 - ε ∈ Ioo (-ε / 2) (ε / 2)}
def annulus (ε : ℝ) : Set Plane :=
  {z | ε / 2 < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 3 * ε / 2}
def roundedExcess (ε : ℝ) : Set Plane :=
  {z | |z 0 ^ 2 - 2 * ε| < ε / 4 ∧
    max (z 0 ^ 2 - ε) ε < z 1 ^ 2 ∧ z 1 ^ 2 ≤ B ε (z 0)}

section NativeDisk
attribute [local instance] StandardDiskManifold.diskChartedSpace
  StandardDiskManifold.disk_isManifold StandardDiskManifold.diskCompactSpace

/-- The named genuine native disk atlas supplies actual ambient inclusion
smoothness, including its boundary; no extension or inclusion field is input. -/
private theorem native_disk_val_contMDiff :
    ContMDiff boundaryModel ordinaryModel ∞ (fun d : StandardDiskManifold.Disk => (d : Plane)) := by
  intro d
  let a := StandardDiskManifold.selectedIndex d
  let e := StandardDiskManifold.actualChart a
  have hm : e ∈ IsManifold.maximalAtlas boundaryModel ∞ StandardDiskManifold.Disk :=
    IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) d
  have hF : ContMDiffOn boundaryModel boundaryModel ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas hm
  have hInv := StandardDiskManifold.actualChart_symm_ambient_contMDiffOn a
  have hComp : ContMDiffOn boundaryModel ordinaryModel ∞
      (fun x : StandardDiskManifold.Disk => (e.symm (e x) : Plane)) e.source :=
    hInv.comp hF (fun _ hx => e.map_source hx)
  have hVal : ContMDiffOn boundaryModel ordinaryModel ∞
      (fun x : StandardDiskManifold.Disk => (x : Plane)) e.source :=
    hComp.congr (fun x hx => congrArg (fun q : StandardDiskManifold.Disk => (q : Plane))
      (e.left_inv hx).symm)
  exact hVal.contMDiffAt (e.open_source.mem_nhds (StandardDiskManifold.selectedIndex_mem_source d))

end NativeDisk

private theorem J_sq_le_one (y : J) : (y : ℝ) ^ 2 ≤ 1 := by
  have hLow : -1 ≤ (y : ℝ) := y.property.1
  have hHigh : (y : ℝ) ≤ 1 := y.property.2
  have hProd : 0 ≤ (1 - (y : ℝ)) * (1 + (y : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private theorem rawCoord_contMDiff (ε : ℝ) (hε : 0 < ε) :
    ContMDiff rectModel ordinaryModel ∞ (rawCoord ε) := by
  have hX : ContMDiff rectModel 𝓘(ℝ) ∞ (fun z : Rect => (z.1 : ℝ)) :=
    (contMDiff_subtypeVal_Icc (x := (-1 : ℝ)) (y := 1)).comp contMDiff_fst
  have hY : ContMDiff rectModel 𝓘(ℝ) ∞ (fun z : Rect => (z.2 : ℝ)) :=
    (contMDiff_subtypeVal_Icc (x := (-1 : ℝ)) (y := 1)).comp contMDiff_snd
  have hH : ContMDiff rectModel 𝓘(ℝ) ∞
      (fun z : Rect => ε + ε * (z.2 : ℝ) ^ 2) :=
    contMDiff_const.add (contMDiff_const.mul (hY.pow 2))
  have hR : ContMDiff rectModel 𝓘(ℝ) ∞
      (fun z : Rect => Real.sqrt (ε + ε * (z.2 : ℝ) ^ 2)) := by
    intro z
    exact (Real.contDiffAt_sqrt (by positivity : ε + ε * (z.2 : ℝ) ^ 2 ≠ 0)).contMDiffAt.comp z (hH z)
  have hPair : ContMDiff rectModel 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : Rect => ((z.1 : ℝ) * Real.sqrt (ε + ε * (z.2 : ℝ) ^ 2),
        Real.sqrt ε * (z.2 : ℝ))) :=
    (hX.mul hR).prodMk_space (contMDiff_const.mul hY)
  exact pairPlaneEquiv.contDiff.contMDiff.comp hPair

private theorem rawCoord_norm_sq (ε : ℝ) (hε : 0 < ε) (z : Rect) :
    ‖rawCoord ε z‖ ^ 2 = ε * ((z.1 : ℝ) ^ 2 * (1 + (z.2 : ℝ) ^ 2) + (z.2 : ℝ) ^ 2) := by
  have hR : 0 ≤ ε + ε * (z.2 : ℝ) ^ 2 := by positivity
  rw [plane_norm_sq]
  simp only [rawCoord, pairPlane_zero, pairPlane_one, mul_pow, Real.sq_sqrt hR,
    Real.sq_sqrt hε.le]
  ring

private theorem rawCoord_norm_bound (ε : ℝ) (hε : 0 < ε) (z : Rect) :
    ‖rawCoord ε z‖ ^ 2 ≤ 3 * ε := by
  rw [rawCoord_norm_sq ε hε z]
  have hX := J_sq_le_one z.1
  have hY := J_sq_le_one z.2
  have hXY := mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ 1 + (z.2 : ℝ) ^ 2)
  nlinarith

section Cells
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]

def cut (h : S → ℝ) (d : ℝ) : Set S := {q | h q ≤ d}
def rawRect (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) (z : Rect) : S :=
  (ψ.symm (rawCoord ε z) : S)
def diskMap (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (R : ℝ)
    (d : StandardDiskManifold.Disk) : S := (ψ.symm (R • (d : Plane)) : S)
def arcCollar (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (i : Fin 2) (z : J × CTime ε) : S :=
  (ψ.symm (pairPlaneEquiv
    (σ i * Real.sqrt (ε + ε * (z.1 : ℝ) ^ 2 + (z.2 : ℝ)),
      Real.sqrt ε * (z.1 : ℝ))) : S)
def circleCollar (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (z : Circle × CTime ε) : S :=
  (ψ.symm (Real.sqrt (ε + (z.2 : ℝ)) • γ z.1) : S)
def arcInverseCoord (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (q : SurfaceInterior S) : ℝ × ℝ :=
  (ψ q 1 / Real.sqrt ε, ψ q 0 ^ 2 - ψ q 1 ^ 2 - ε)
def capInverseCoord (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (q : SurfaceInterior S) : Circle × ℝ :=
  ((StandardDiskManifold.ambientInverse (ψ q)).1, ‖ψ q‖ ^ 2 - ε)

end Cells

section CellGeometry
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]

private theorem imageψ_subset_U (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (E : Set Plane) : imageψ ψ E ⊆ Uψ ψ := by
  rintro q ⟨z, ⟨hz, _⟩, rfl⟩
  exact ⟨ψ.symm z, ψ.map_target hz, rfl⟩

private theorem original_image_chart_iff (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (E : Set Plane) (q : SurfaceInterior S) :
    (q : S) ∈ imageψ ψ E ↔ q ∈ ψ.source ∧ ψ q ∈ E := by
  constructor
  · rintro ⟨z, ⟨hz, hzE⟩, hEq⟩
    have hq : ψ.symm z = q := Subtype.ext hEq
    have hSource : q ∈ ψ.source := by rw [← hq]; exact ψ.map_target hz
    have hCoord : ψ q = z := by rw [← hq, ψ.right_inv hz]
    exact ⟨hSource, by rwa [hCoord]⟩
  · rintro ⟨hq, hqE⟩
    exact ⟨ψ q, ⟨ψ.map_source hq, hqE⟩,
      congrArg (fun x : SurfaceInterior S => (x : S)) (ψ.left_inv hq)⟩

variable [IsManifold boundaryModel ∞ S]

/-- The old lower endpoint is genuinely regular for the original differential;
its regularity is generated from the same actual critical-value window. -/
theorem signed_chart_lower_regular (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    f (p : S) - ε < 1 ∧
      ∀ q : S, f q = f (p : S) - ε → ¬IsCritical f q := by
  have hε := hSigned.2.1
  have hUpper := hSigned.2.2.2.1
  have hWindow := hSigned.2.2.2.2.1
  refine ⟨by linarith, ?_⟩
  intro q hValue hCritical
  have hIn : f q ∈ Icc (f (p : S) - 4 * ε) (f (p : S) + 4 * ε) := by
    constructor <;> linarith
  have hqp := hWindow q hCritical hIn
  rw [hqp] at hValue
  linarith

private theorem rawCoord_chart_target (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (z : Rect) : rawCoord ε z ∈ ψ.target := by
  have hε := hSigned.2.1
  have hSmall := hSigned.2.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hBall := hSigned.1.2.2.2.2.2.2.2.2
  have hN := rawCoord_norm_bound ε hε z
  apply hBall
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (rawCoord ε z)]

attribute [local instance] StandardDiskManifold.diskChartedSpace
  StandardDiskManifold.disk_isManifold StandardDiskManifold.diskCompactSpace

omit [IsManifold boundaryModel ∞ S] in
private theorem scaled_disk_chart_target
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hRr : R ≤ r)
    (hBall : Metric.closedBall 0 (4 * r) ⊆ ψ.target) (d : StandardDiskManifold.Disk) :
    R • (d : Plane) ∈ ψ.target := by
  have hD := StandardDiskManifold.disk_norm_le_one d
  have hScale : ‖R • (d : Plane)‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith
  apply hBall
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

variable [T2Space S]

omit [IsManifold boundaryModel ∞ S] in
/-- Actual native scaled disk maps, on the entire genuine disk including its
boundary and center. Full range equality keeps the actual chart target guard. -/
theorem scaled_disk_chart_geometry
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (hLift : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun z : Plane => (ψ.symm z : S)) ψ.target)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hRr : R ≤ r)
    (hBall : Metric.closedBall 0 (4 * r) ⊆ ψ.target) :
    ContMDiff boundaryModel boundaryModel ∞ (diskMap ψ R) ∧
    Topology.IsEmbedding (diskMap ψ R) ∧
    range (diskMap ψ R) = imageψ ψ (Metric.closedBall 0 R) := by
  have hConst : ContMDiff boundaryModel 𝓘(ℝ) ∞
      (fun _ : StandardDiskManifold.Disk => R) := contMDiff_const
  have hScale : ContMDiff boundaryModel ordinaryModel ∞
      (fun d : StandardDiskManifold.Disk => R • (d : Plane)) := by
    convert hConst.smul native_disk_val_contMDiff using 1
  have hMap : ContMDiff boundaryModel boundaryModel ∞ (diskMap ψ R) :=
    hLift.comp_contMDiff hScale
      (scaled_disk_chart_target ψ hR hr hRr hBall)
  have hInjective : Injective (diskMap ψ R) := by
    intro d e hEq
    have hI : ψ.symm (R • (d : Plane)) = ψ.symm (R • (e : Plane)) := Subtype.ext hEq
    have hCoord := congrArg ψ hI
    rw [ψ.right_inv (scaled_disk_chart_target ψ hR hr hRr hBall d),
      ψ.right_inv (scaled_disk_chart_target ψ hR hr hRr hBall e)] at hCoord
    have hScaled := congrArg (fun z : Plane => R⁻¹ • z) hCoord
    have hVal : (d : Plane) = (e : Plane) := by
      simpa only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul] using hScaled
    exact Subtype.ext hVal
  refine ⟨hMap, (hMap.continuous.isClosedEmbedding hInjective).isEmbedding, ?_⟩
  ext q
  constructor
  · rintro ⟨d, rfl⟩
    have hTarget := scaled_disk_chart_target ψ hR hr hRr hBall d
    have hNorm : R • (d : Plane) ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      have hD := StandardDiskManifold.disk_norm_le_one d
      nlinarith
    exact ⟨R • (d : Plane), ⟨hTarget, hNorm⟩, rfl⟩
  · rintro ⟨z, ⟨_, hz⟩, rfl⟩
    have hzN : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hD : R⁻¹ • z ∈ KnotHolonomy.Dots.SharedGeometry.closedD2 := by
      rw [KnotHolonomy.Dots.SharedGeometry.closedD2, Metric.mem_closedBall, dist_zero_right]
      have hNorm : ‖R⁻¹ • z‖ = ‖z‖ / R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        ring
      rw [hNorm]
      exact (div_le_one hR).mpr hzN
    refine ⟨⟨R⁻¹ • z, hD⟩, ?_⟩
    change (ψ.symm (R • (R⁻¹ • z)) : S) = (ψ.symm z : S)
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

omit [T2Space S] in
/-- The whole genuine rectangle maps smoothly into the unchanged original
surface. Its two corner normal directions retain their real product model. -/
theorem rawRect_contMDiff (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    ContMDiff rectModel boundaryModel ∞ (rawRect ψ ε) :=
  hSigned.1.2.2.2.2.2.1.comp_contMDiff (rawCoord_contMDiff ε hSigned.2.1)
    (rawCoord_chart_target f p idx ψ ε r hSigned)

end CellGeometry

private theorem rawCoord_injective (ε : ℝ) (hε : 0 < ε) : Injective (rawCoord ε) := by
  intro z w hEq
  have hV := congrArg (fun q : Plane => q 1) hEq
  simp only [rawCoord, pairPlane_one] at hV
  have hY : (z.2 : ℝ) = (w.2 : ℝ) := mul_left_cancel₀ (Real.sqrt_pos.mpr hε).ne' hV
  have hJ : z.2 = w.2 := Subtype.ext hY
  have hU := congrArg (fun q : Plane => q 0) hEq
  simp only [rawCoord, pairPlane_zero] at hU
  rw [hJ] at hU
  have hRoot : Real.sqrt (ε + ε * (w.2 : ℝ) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hX : (z.1 : ℝ) = (w.1 : ℝ) := mul_right_cancel₀ hRoot hU
  exact Prod.ext (Subtype.ext hX) hJ

section CellGeometry
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]
attribute [local instance] StandardDiskManifold.diskChartedSpace
  StandardDiskManifold.disk_isManifold StandardDiskManifold.diskCompactSpace

theorem scaled_disk_chart_value (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) {R : ℝ} (hR : 0 < R) (hRr : R ≤ r)
    (d : StandardDiskManifold.Disk) :
    f (diskMap ψ R d) = f (p : S) + Q idx (R • (d : Plane)) := by
  have hr := hCore.2.2.2.2.2.2.2.1
  have hBall := hCore.2.2.2.2.2.2.2.2
  have hFeq := hCore.2.2.2.2.2.2.1
  have hTarget := scaled_disk_chart_target ψ hR hr hRr hBall d
  change f (ψ.symm (R • (d : Plane)) : S) = _
  rw [hFeq (ψ.symm (R • (d : Plane))) (ψ.map_target hTarget), ψ.right_inv hTarget]

theorem rawRect_chart_value (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (z : Rect) :
    f (rawRect ψ ε z) = f (p : S) + Q idx (rawCoord ε z) := by
  have hFeq := hSigned.1.2.2.2.2.2.2.1
  have hTarget := rawCoord_chart_target f p idx ψ ε r hSigned z
  change f (ψ.symm (rawCoord ε z) : S) = _
  rw [hFeq (ψ.symm (rawCoord ε z)) (ψ.map_target hTarget), ψ.right_inv hTarget]

variable [T2Space S]

/-- The literal corner-model rectangle is an actual native smooth embedding
into the original surface, on all four closed faces and their corners. -/
theorem rawRect_isEmbedding (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : Topology.IsEmbedding (rawRect ψ ε) := by
  have hInjective : Injective (rawRect ψ ε) := by
    intro z w hEq
    have hI : ψ.symm (rawCoord ε z) = ψ.symm (rawCoord ε w) := Subtype.ext hEq
    have hCoord := congrArg ψ hI
    rw [ψ.right_inv (rawCoord_chart_target f p idx ψ ε r hSigned z),
      ψ.right_inv (rawCoord_chart_target f p idx ψ ε r hSigned w)] at hCoord
    exact rawCoord_injective ε hSigned.2.1 hCoord
  exact ((rawRect_contMDiff f p idx ψ ε r hSigned).continuous.isClosedEmbedding hInjective).isEmbedding

end CellGeometry


/-! ## Whole original endpoint coverage -/

private theorem norm_sq_le_sqrt_iff (z : Plane) (a : ℝ) (ha : 0 ≤ a) :
    z ∈ Metric.closedBall 0 (Real.sqrt a) ↔ ‖z‖ ^ 2 ≤ a := by
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a, norm_nonneg z]
  · intro h
    nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a, norm_nonneg z]

private theorem norm_sq_eq_sqrt_iff (z : Plane) (a : ℝ) (ha : 0 ≤ a) :
    z ∈ Metric.sphere 0 (Real.sqrt a) ↔ ‖z‖ ^ 2 = a := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    rw [h, Real.sq_sqrt ha]
  · intro h
    nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a, norm_nonneg z]

/-- Exact image of the literal Cartesian rectangle; the inverse coordinates
are constructed on every point of the full closed algebraic domain. -/
private theorem rawCoord_range (ε : ℝ) (hε : 0 < ε) :
    range (rawCoord ε) = {z : Plane | z 1 ^ 2 ≤ ε ∧ z 0 ^ 2 ≤ ε + z 1 ^ 2} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    have hY := J_sq_le_one w.2
    have hX := J_sq_le_one w.1
    have hBase : 0 ≤ ε + ε * (w.2 : ℝ) ^ 2 := by positivity
    simp only [mem_ofPred_eq, rawCoord, pairPlane_zero, pairPlane_one, mul_pow,
      Real.sq_sqrt hε.le, Real.sq_sqrt hBase]
    have hXY := mul_le_mul_of_nonneg_right hX hBase
    constructor <;> nlinarith
  · rintro ⟨hv, hu⟩
    have hRootε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hySq : (z 1 / Real.sqrt ε) ^ 2 ≤ 1 := by
      rw [div_pow, Real.sq_sqrt hε.le]
      exact (div_le_one hε).mpr hv
    let y : J := ⟨z 1 / Real.sqrt ε,
      abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hySq)⟩
    have hBase : ε + ε * (y : ℝ) ^ 2 = ε + z 1 ^ 2 := by
      dsimp only [y]
      rw [div_pow, Real.sq_sqrt hε.le]
      field_simp
    have hPositive : 0 < ε + ε * (y : ℝ) ^ 2 := by positivity
    have hRoot : Real.sqrt (ε + ε * (y : ℝ) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hPositive).ne'
    have hxSq : (z 0 / Real.sqrt (ε + ε * (y : ℝ) ^ 2)) ^ 2 ≤ 1 := by
      rw [div_pow, Real.sq_sqrt hPositive.le]
      apply (div_le_one hPositive).mpr
      rwa [hBase]
    let x : J := ⟨z 0 / Real.sqrt (ε + ε * (y : ℝ) ^ 2),
      abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hxSq)⟩
    refine ⟨(x,y), ?_⟩
    apply pairPlaneEquiv.symm.injective
    rw [rawCoord, pairPlaneEquiv.symm_apply_apply]
    change ((x : ℝ) * Real.sqrt (ε + ε * (y : ℝ) ^ 2),
      Real.sqrt ε * (y : ℝ)) = (z 0, z 1)
    apply Prod.ext
    · dsimp only [x]
      exact div_mul_cancel₀ _ hRoot
    · dsimp only [y]
      field_simp

section EndpointCoverage
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

/-- Coverage is a generated conclusion on the unchanged original surface.
Every image retains the actual chart target, including its full excess set. -/
def EndpointCoverage (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (M : Scalar (S := S)) : Prop :=
  let a := f (p : S) - ε
  let g : S → ℝ := fun q => f q - M q
  if idx.val = 0 then
    cut g a = cut f a ∪ imageψ ψ (Metric.closedBall 0 (Real.sqrt (2 * ε))) ∧
    Disjoint (cut f a) (imageψ ψ (Metric.closedBall 0 (Real.sqrt (2 * ε))))
  else if idx.val = 1 then
    cut g a = cut f a ∪ imageψ ψ {z | z 1 ^ 2 ≤ B ε (z 0)} ∧
    (∀ q ∈ ψ.source,
      ((q : S) ∈ cut g a ↔ ψ q 1 ^ 2 ≤ B ε (ψ q 0)) ∧
      ((q : S) ∈ cut f a ∪ range (rawRect ψ ε) ↔
        ψ q 1 ^ 2 ≤ max (ψ q 0 ^ 2 - ε) ε)) ∧
    cut g a \ (cut f a ∪ range (rawRect ψ ε)) = imageψ ψ (roundedExcess ε)
  else
    cut g a = cut f a ∪ imageψ ψ (Metric.closedBall 0 (Real.sqrt ε)) ∧
    cut f a ∩ imageψ ψ (Metric.closedBall 0 (Real.sqrt ε)) =
      imageψ ψ (Metric.sphere 0 (Real.sqrt ε))

private theorem rawRect_range_chart_iff (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (q : SurfaceInterior S) (hq : q ∈ ψ.source) :
    (q : S) ∈ range (rawRect ψ ε) ↔
      ψ q 1 ^ 2 ≤ ε ∧ ψ q 0 ^ 2 ≤ ε + ψ q 1 ^ 2 := by
  constructor
  · rintro ⟨w, hEq⟩
    have hI : ψ.symm (rawCoord ε w) = q := Subtype.ext hEq
    have hCoordinate : rawCoord ε w = ψ q := by
      rw [← hI, ψ.right_inv (rawCoord_chart_target f p idx ψ ε r hSigned w)]
    rw [← hCoordinate]
    have hRange : rawCoord ε w ∈ range (rawCoord ε) := mem_range_self w
    rwa [rawCoord_range ε hSigned.2.1] at hRange
  · intro hCoordinate
    have hRange : ψ q ∈ range (rawCoord ε) := by
      rwa [rawCoord_range ε hSigned.2.1]
    obtain ⟨w, hw⟩ := hRange
    refine ⟨w, ?_⟩
    change (ψ.symm (rawCoord ε w) : S) = (q : S)
    rw [hw, ψ.left_inv hq]

omit [IsManifold boundaryModel ∞ S] in
private theorem rawRect_range_subset_U (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε : ℝ) (hTarget : ∀ w : Rect, rawCoord ε w ∈ ψ.target) :
    range (rawRect ψ ε) ⊆ Uψ ψ := by
  rintro q ⟨w, rfl⟩
  exact ⟨ψ.symm (rawCoord ε w), ψ.map_target (hTarget w), rfl⟩

private theorem saddle_old_union_rect_iff (ε : ℝ) (u v : ℝ) :
    (v ^ 2 ≤ u ^ 2 - ε ∨ v ^ 2 ≤ ε ∧ u ^ 2 ≤ ε + v ^ 2) ↔
      v ^ 2 ≤ max (u ^ 2 - ε) ε := by
  constructor
  · rintro (hOld | ⟨hV, _⟩)
    · exact hOld.trans (le_max_left _ _)
    · exact hV.trans (le_max_right _ _)
  · intro h
    by_cases hOld : v ^ 2 ≤ u ^ 2 - ε
    · exact Or.inl hOld
    · right
      have hu : u ^ 2 ≤ ε + v ^ 2 := by linarith
      have hMax : u ^ 2 - ε ≤ ε := by
        by_contra hTooLarge
        rw [max_eq_left (le_of_not_ge hTooLarge)] at h
        exact hOld h
      rw [max_eq_right hMax] at h
      exact ⟨h, hu⟩

private theorem rounded_excess_iff (ε : ℝ) (hε : 0 < ε) (z : Plane) :
    z ∈ roundedExcess ε ↔ z 1 ^ 2 ≤ B ε (z 0) ∧
      ¬z 1 ^ 2 ≤ max (z 0 ^ 2 - ε) ε := by
  constructor
  · rintro ⟨_, hLower, hUpper⟩
    exact ⟨hUpper, not_le_of_gt hLower⟩
  · rintro ⟨hUpper, hLower⟩
    have hGap : |z 0 ^ 2 - 2 * ε| < ε / 4 := by
      by_contra hLarge
      have hAbs : ε / 4 ≤ |(z 0 ^ 2 - ε) - ε| := by
        have hAlgebra : (z 0 ^ 2 - ε) - ε = z 0 ^ 2 - 2 * ε := by ring
        rw [hAlgebra]
        exact le_of_not_gt hLarge
      have hB : B ε (z 0) = max (z 0 ^ 2 - ε) ε :=
        smoothMax_eq_max (ε / 4) (by positivity) _ _ hAbs
      exact hLower (by rwa [← hB])
    exact ⟨hGap, lt_of_not_ge hLower, hUpper⟩

private theorem birth_endpoint_coverage (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) (M : Scalar (S := S))
    (hM : ∀ q ∈ ψ.source, M (q : S) = modelBump 0 ε r (ψ q))
    (hZero : ∀ q ∉ Uψ ψ, M q = 0) : EndpointCoverage f p 0 ψ ε M := by
  have hε := hSigned.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hSmall := hSigned.2.2.1
  have hFeq := hSigned.1.2.2.2.2.2.2.1
  change _ ∧ _
  constructor
  · ext q
    change f q - M q ≤ f (p : S) - ε ↔
      f q ≤ f (p : S) - ε ∨ q ∈ imageψ ψ (Metric.closedBall 0 (Real.sqrt (2 * ε)))
    by_cases hU : q ∈ Uψ ψ
    · obtain ⟨x, hx, rfl⟩ := hU
      have hQ : Q 0 (ψ x) = ‖ψ x‖ ^ 2 := by rw [plane_norm_sq]; simp [Q]
      have hOld : ¬f (x : S) ≤ f (p : S) - ε := by
        rw [hFeq x hx, hQ]
        nlinarith [sq_nonneg ‖ψ x‖]
      rw [hFeq x hx, hM x hx, original_image_chart_iff ψ _ x]
      simp only [hx, true_and]
      have hBirth := birth_model_endpoint_iff ε r hε hr hSmall (ψ x)
      have hBall := norm_sq_le_sqrt_iff (ψ x) (2 * ε) (by positivity)
      constructor
      · intro h
        right
        apply hBall.mpr
        apply hBirth.mp
        linarith
      · rintro (hOld' | hBall')
        · rw [hQ] at hOld'
          nlinarith [sq_nonneg ‖ψ x‖]
        · have hModel := hBirth.mpr (hBall.mp hBall')
          linarith
    · have hNo : q ∉ imageψ ψ (Metric.closedBall 0 (Real.sqrt (2 * ε))) :=
        fun h => hU (imageψ_subset_U ψ _ h)
      rw [hZero q hU]
      simp only [sub_zero, hNo, or_false]
  · apply disjoint_left.mpr
    intro q hOld hImage
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hImage
    have hValue := hFeq (ψ.symm z) (ψ.map_target hz)
    rw [ψ.right_inv hz] at hValue
    have hQ : Q 0 z = ‖z‖ ^ 2 := by rw [plane_norm_sq]; simp [Q]
    change f (ψ.symm z : S) ≤ f (p : S) - ε at hOld
    rw [hValue, hQ] at hOld
    nlinarith [sq_nonneg ‖z‖]

private theorem cap_endpoint_coverage (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (M : Scalar (S := S))
    (hM : ∀ q ∈ ψ.source, M (q : S) = modelBump 2 ε r (ψ q))
    (hZero : ∀ q ∉ Uψ ψ, M q = 0) : EndpointCoverage f p 2 ψ ε M := by
  have hε := hSigned.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hSmall := hSigned.2.2.1
  have hFeq := hSigned.1.2.2.2.2.2.2.1
  change _ ∧ _
  constructor
  · ext q
    change f q - M q ≤ f (p : S) - ε ↔
      f q ≤ f (p : S) - ε ∨ q ∈ imageψ ψ (Metric.closedBall 0 (Real.sqrt ε))
    by_cases hU : q ∈ Uψ ψ
    · obtain ⟨x, hx, rfl⟩ := hU
      have hQ : Q 2 (ψ x) = -(‖ψ x‖ ^ 2) := by rw [plane_norm_sq]; simp [Q]; ring
      have hSub := cap_model_endpoint_sublevel ε r hε hr hSmall (ψ x)
      rw [hFeq x hx, hM x hx, original_image_chart_iff ψ _ x]
      simp only [hx, true_and]
      constructor
      · intro _
        rcases le_total ε (‖ψ x‖ ^ 2) with hOld | hCap
        · left
          rw [hQ]
          linarith
        · exact Or.inr ((norm_sq_le_sqrt_iff (ψ x) ε hε.le).mpr hCap)
      · intro _
        linarith
    · have hNo : q ∉ imageψ ψ (Metric.closedBall 0 (Real.sqrt ε)) :=
        fun h => hU (imageψ_subset_U ψ _ h)
      rw [hZero q hU]
      simp only [sub_zero, hNo, or_false]
  · ext q
    change (f q ≤ f (p : S) - ε ∧ q ∈ imageψ ψ (Metric.closedBall 0 (Real.sqrt ε))) ↔
      q ∈ imageψ ψ (Metric.sphere 0 (Real.sqrt ε))
    by_cases hU : q ∈ Uψ ψ
    · obtain ⟨x, hx, rfl⟩ := hU
      have hQ : Q 2 (ψ x) = -(‖ψ x‖ ^ 2) := by rw [plane_norm_sq]; simp [Q]; ring
      rw [hFeq x hx, hQ, original_image_chart_iff ψ _ x, original_image_chart_iff ψ _ x]
      simp only [hx, true_and]
      rw [norm_sq_le_sqrt_iff (ψ x) ε hε.le, norm_sq_eq_sqrt_iff (ψ x) ε hε.le]
      constructor
      · rintro ⟨hOld, hCap⟩
        linarith
      · intro hSphere
        constructor <;> linarith
    · have hNoBall : q ∉ imageψ ψ (Metric.closedBall 0 (Real.sqrt ε)) :=
        fun h => hU (imageψ_subset_U ψ _ h)
      have hNoSphere : q ∉ imageψ ψ (Metric.sphere 0 (Real.sqrt ε)) :=
        fun h => hU (imageψ_subset_U ψ _ h)
      simp only [hNoBall, hNoSphere, and_false]

private theorem saddle_endpoint_coverage (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hM : ∀ q ∈ ψ.source, M (q : S) = modelBump 1 ε r (ψ q))
    (hZero : ∀ q ∉ Uψ ψ, M q = 0) : EndpointCoverage f p 1 ψ ε M := by
  have hε := hSigned.2.1
  have hFeq := hSigned.1.2.2.2.2.2.2.1
  let tOne : Time := ⟨1, by norm_num [timeOpen]⟩
  have hGt (q : SurfaceInterior S) (hq : q ∈ ψ.source) :
      f (q : S) - M (q : S) ≤ f (p : S) - ε ↔ ψ q 1 ^ 2 ≤ B ε (ψ q 0) := by
    rw [hFeq q hq, hM q hq]
    have hModel := saddle_model_sublevel_iff ε r hε tOne (ψ q)
    have hBt : Bt ε tOne (ψ q 0) = B ε (ψ q 0) := by simp [Bt, tOne]
    rw [hBt] at hModel
    change (Q 1 (ψ q) - 1 * modelBump 1 ε r (ψ q) ≤ ε - 2 * ε * 1 ↔ _) at hModel
    constructor
    · intro h
      apply hModel.mp
      linarith
    · intro h
      have h := hModel.mpr h
      linarith
  have hOldRect (q : SurfaceInterior S) (hq : q ∈ ψ.source) :
      (q : S) ∈ cut f (f (p : S) - ε) ∪ range (rawRect ψ ε) ↔
        ψ q 1 ^ 2 ≤ max (ψ q 0 ^ 2 - ε) ε := by
    change (f (q : S) ≤ f (p : S) - ε ∨ (q : S) ∈ range (rawRect ψ ε)) ↔ _
    rw [hFeq q hq, rawRect_range_chart_iff f p 1 ψ ε r hSigned q hq]
    have hOld : f (p : S) + Q 1 (ψ q) ≤ f (p : S) - ε ↔
        ψ q 1 ^ 2 ≤ ψ q 0 ^ 2 - ε := by
      change (f (p : S) + (-(ψ q 0 ^ 2) + ψ q 1 ^ 2) ≤ f (p : S) - ε ↔ _)
      constructor <;> intro h <;> linarith
    rw [hOld]
    exact saddle_old_union_rect_iff ε _ _
  change _ ∧ _ ∧ _
  refine ⟨?_, fun q hq => ⟨hGt q hq, hOldRect q hq⟩, ?_⟩
  · ext q
    change f q - M q ≤ f (p : S) - ε ↔
      f q ≤ f (p : S) - ε ∨ q ∈ imageψ ψ {z | z 1 ^ 2 ≤ B ε (z 0)}
    by_cases hU : q ∈ Uψ ψ
    · obtain ⟨x, hx, rfl⟩ := hU
      rw [hGt x hx, original_image_chart_iff ψ _ x]
      simp only [hx, true_and, mem_ofPred_eq]
      constructor
      · exact Or.inr
      · rintro (hOld | hNew)
        · rw [hFeq x hx] at hOld
          have hLower := (smoothMax_bounds (ε / 4) (by positivity) (ψ x 0 ^ 2 - ε) ε).1
          have hB : ψ x 0 ^ 2 - ε ≤ B ε (ψ x 0) :=
            (le_max_left _ _).trans hLower
          change f (p : S) + (-(ψ x 0 ^ 2) + ψ x 1 ^ 2) ≤ f (p : S) - ε at hOld
          linarith
        · exact hNew
    · have hNo : q ∉ imageψ ψ {z | z 1 ^ 2 ≤ B ε (z 0)} :=
        fun h => hU (imageψ_subset_U ψ _ h)
      rw [hZero q hU]
      simp only [sub_zero, hNo, or_false]
  · ext q
    change (f q - M q ≤ f (p : S) - ε ∧
      ¬q ∈ cut f (f (p : S) - ε) ∪ range (rawRect ψ ε)) ↔
      q ∈ imageψ ψ (roundedExcess ε)
    by_cases hU : q ∈ Uψ ψ
    · obtain ⟨x, hx, rfl⟩ := hU
      rw [hGt x hx, hOldRect x hx, original_image_chart_iff ψ _ x]
      simp only [hx, true_and]
      exact (rounded_excess_iff ε hε (ψ x)).symm
    · have hNo : q ∉ imageψ ψ (roundedExcess ε) := fun h => hU (imageψ_subset_U ψ _ h)
      rw [hZero q hU]
      simp only [hNo, sub_zero, iff_false]
      rintro ⟨hOld, hNotOld⟩
      exact hNotOld (Or.inl hOld)

variable [T2Space S]

omit [T2Space S] in
/-- Full coverage for the same already generated original modification, with
no restriction to a smaller local chart or to selected index zero/one cases. -/
theorem modification_endpoint_coverage (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hModification : Modification f p idx ψ ε r M Φ) :
    EndpointCoverage f p idx ψ ε M := by
  have hM := hModification.2.2.2.1
  have hZero := hModification.2.2.2.2.1
  fin_cases idx
  · exact birth_endpoint_coverage f p ψ ε r hSigned M hM hZero
  · exact saddle_endpoint_coverage f p ψ ε r hSigned M hM hZero
  · exact cap_endpoint_coverage f p ψ ε r hSigned M hM hZero

end EndpointCoverage

/-! ## Actual open attaching-strip model and its full inverse -/

private theorem σ_sq (i : Fin 2) : σ i ^ 2 = 1 := by
  fin_cases i <;> norm_num [σ]

private theorem σ_ne_zero (i : Fin 2) : σ i ≠ 0 := by
  intro h
  have hSq := σ_sq i
  rw [h] at hSq
  norm_num at hSq

private def arcModelCoord (ε : ℝ) (i : Fin 2) (z : J × CTime ε) : Plane :=
  pairPlaneEquiv (σ i * Real.sqrt (ε + ε * (z.1 : ℝ) ^ 2 + (z.2 : ℝ)),
    Real.sqrt ε * (z.1 : ℝ))

private theorem arcModel_positive (ε : ℝ) (hε : 0 < ε) (z : J × CTime ε) :
    0 < ε + ε * (z.1 : ℝ) ^ 2 + (z.2 : ℝ) := by
  have hTime : -ε / 2 < (z.2 : ℝ) := z.2.property.1
  have hSq : 0 ≤ ε * (z.1 : ℝ) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  linarith

private theorem arcModel_norm_sq (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (z : J × CTime ε) :
    ‖arcModelCoord ε i z‖ ^ 2 = ε + 2 * ε * (z.1 : ℝ) ^ 2 + (z.2 : ℝ) := by
  rw [plane_norm_sq]
  simp only [arcModelCoord, pairPlane_zero, pairPlane_one, mul_pow, σ_sq,
    Real.sq_sqrt (arcModel_positive ε hε z).le, Real.sq_sqrt hε.le, one_mul]
  ring

private theorem arcModel_norm_bound (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (z : J × CTime ε) : ‖arcModelCoord ε i z‖ ^ 2 < 7 * ε / 2 := by
  rw [arcModel_norm_sq ε hε i z]
  have hY := J_sq_le_one z.1
  have hT : (z.2 : ℝ) < ε / 2 := z.2.property.2
  nlinarith

private theorem arcModel_contMDiff (ε : ℝ) (hε : 0 < ε) (i : Fin 2) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) ordinaryModel ∞ (arcModelCoord ε i) := by
  have hY : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : J × CTime ε => (z.1 : ℝ)) :=
    (contMDiff_subtypeVal_Icc (x := (-1 : ℝ)) (y := 1)).comp contMDiff_fst
  have hT : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : J × CTime ε => (z.2 : ℝ)) :=
    (contMDiff_subtype_val (U := collarOpen ε)).comp contMDiff_snd
  have hBase : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : J × CTime ε => ε + ε * (z.1 : ℝ) ^ 2 + (z.2 : ℝ)) :=
    (contMDiff_const.add (contMDiff_const.mul (hY.pow 2))).add hT
  have hRoot : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : J × CTime ε => Real.sqrt (ε + ε * (z.1 : ℝ) ^ 2 + (z.2 : ℝ))) := by
    intro z
    exact (Real.contDiffAt_sqrt (arcModel_positive ε hε z).ne').contMDiffAt.comp z (hBase z)
  have hPair : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : J × CTime ε =>
        (σ i * Real.sqrt (ε + ε * (z.1 : ℝ) ^ 2 + (z.2 : ℝ)),
          Real.sqrt ε * (z.1 : ℝ))) :=
    (contMDiff_const.mul hRoot).prodMk_space (contMDiff_const.mul hY)
  exact pairPlaneEquiv.contDiff.contMDiff.comp hPair

private theorem arcModel_inverse_coord (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (z : J × CTime ε) :
    (arcModelCoord ε i z 1 / Real.sqrt ε,
      arcModelCoord ε i z 0 ^ 2 - arcModelCoord ε i z 1 ^ 2 - ε) =
        ((z.1 : ℝ), (z.2 : ℝ)) := by
  simp only [arcModelCoord, pairPlane_zero, pairPlane_one]
  apply Prod.ext
  · field_simp [(Real.sqrt_pos.mpr hε).ne']
  · rw [mul_pow, mul_pow, σ_sq,
      Real.sq_sqrt (arcModel_positive ε hε z).le, Real.sq_sqrt hε.le]
    ring

private theorem arcModel_mem_strip (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (z : J × CTime ε) : arcModelCoord ε i z ∈ arcStrip ε i := by
  have hInverse := arcModel_inverse_coord ε hε i z
  have hFirst := congrArg Prod.fst hInverse
  have hSecond := congrArg Prod.snd hInverse
  change arcModelCoord ε i z 1 / Real.sqrt ε = (z.1 : ℝ) at hFirst
  change arcModelCoord ε i z 0 ^ 2 - arcModelCoord ε i z 1 ^ 2 - ε = (z.2 : ℝ) at hSecond
  refine ⟨?_, ?_, ?_⟩
  · simp only [arcModelCoord, pairPlane_zero]
    have hSigma : σ i * σ i = 1 := by nlinarith [σ_sq i]
    rw [← mul_assoc, hSigma, one_mul]
    exact Real.sqrt_pos.mpr (arcModel_positive ε hε z)
  · rw [hFirst]
    exact abs_le.mpr z.1.property
  · rw [hSecond]
    exact z.2.property

private def arcModelInverse (ε : ℝ) (i : Fin 2) (z : arcStrip ε i) : J × CTime ε :=
  (⟨z.1 1 / Real.sqrt ε, abs_le.mp z.property.2.1⟩,
    ⟨z.1 0 ^ 2 - z.1 1 ^ 2 - ε, z.property.2.2⟩)

private theorem arcModel_left_inverse (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (z : J × CTime ε) :
    arcModelInverse ε i ⟨arcModelCoord ε i z, arcModel_mem_strip ε hε i z⟩ = z := by
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst (arcModel_inverse_coord ε hε i z)
  · apply Subtype.ext
    exact congrArg Prod.snd (arcModel_inverse_coord ε hε i z)

private theorem arcModel_right_inverse (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (z : arcStrip ε i) : arcModelCoord ε i (arcModelInverse ε i z) = (z : Plane) := by
  let y := (arcModelInverse ε i z).1
  let t := (arcModelInverse ε i z).2
  have hBase : ε + ε * (y : ℝ) ^ 2 + (t : ℝ) = z.1 0 ^ 2 := by
    dsimp only [y, t, arcModelInverse]
    rw [div_pow, Real.sq_sqrt hε.le]
    field_simp [hε.ne']; ring
  have hSign : 0 < σ i * z.1 0 := z.property.1
  have hSqrt : Real.sqrt (ε + ε * (y : ℝ) ^ 2 + (t : ℝ)) = σ i * z.1 0 := by
    rw [hBase, Real.sqrt_sq_eq_abs]
    fin_cases i
    · simp only [σ, ite_true, neg_one_mul] at hSign ⊢
      exact abs_of_neg (by linarith)
    · simp only [σ, one_ne_zero, ite_false, one_mul] at hSign ⊢
      exact abs_of_pos hSign
  apply pairPlaneEquiv.symm.injective
  rw [arcModelCoord, pairPlaneEquiv.symm_apply_apply]
  change (σ i * Real.sqrt (ε + ε * (y : ℝ) ^ 2 + (t : ℝ)),
    Real.sqrt ε * (y : ℝ)) = (z.1 0, z.1 1)
  apply Prod.ext
  · rw [hSqrt]
    have hSigma : σ i * σ i = 1 := by nlinarith [σ_sq i]
    rw [← mul_assoc, hSigma, one_mul]
  · dsimp only [y, arcModelInverse]
    field_simp [(Real.sqrt_pos.mpr hε).ne']

/-- This actual homeomorphism covers the entire half-strip, including both
closed arc ends, while the normal-time interval stays genuinely open. -/
private def arcModelHomeomorph (ε : ℝ) (hε : 0 < ε) (i : Fin 2) :
    J × CTime ε ≃ₜ arcStrip ε i where
  toFun z := ⟨arcModelCoord ε i z, arcModel_mem_strip ε hε i z⟩
  invFun := arcModelInverse ε i
  left_inv := arcModel_left_inverse ε hε i
  right_inv z := Subtype.ext (arcModel_right_inverse ε hε i z)
  continuous_toFun := (arcModel_contMDiff ε hε i).continuous.subtype_mk _
  continuous_invFun := by
    have hY : Continuous (fun z : arcStrip ε i => z.1 1 / Real.sqrt ε) := by
      fun_prop
    have hT : Continuous (fun z : arcStrip ε i => z.1 0 ^ 2 - z.1 1 ^ 2 - ε) := by
      fun_prop
    exact (hY.subtype_mk _).prodMk (hT.subtype_mk _)

section ArcGeometry
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

private theorem arcModel_chart_target (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (i : Fin 2) (z : J × CTime ε) :
    arcModelCoord ε i z ∈ ψ.target := by
  have hNorm := arcModel_norm_bound ε hSigned.2.1 i z
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hSmall := hSigned.2.2.1
  apply hSigned.1.2.2.2.2.2.2.2.2
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (arcModelCoord ε i z)]

private theorem arcStrip_chart_target (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (i : Fin 2) : arcStrip ε i ⊆ ψ.target := by
  intro z hz
  let w : arcStrip ε i := ⟨z,hz⟩
  change (w : Plane) ∈ ψ.target
  rw [← arcModel_right_inverse ε hSigned.2.1 i w]
  exact arcModel_chart_target f p idx ψ ε r hSigned i (arcModelInverse ε i w)

/-- Actual open normal collar of either attaching arc, with its complete
image and inverse coordinates on the unchanged original surface. -/
theorem arcCollar_geometry (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) boundaryModel ∞ (arcCollar ψ ε i) ∧
    Topology.IsEmbedding (arcCollar ψ ε i) ∧
    range (arcCollar ψ ε i) = imageψ ψ (arcStrip ε i) ∧
    (∀ z : J × CTime ε, f (arcCollar ψ ε i z) = f (p : S) - ε - (z.2 : ℝ)) ∧
    (∀ z : J × CTime ε,
      arcInverseCoord ψ ε (ψ.symm (arcModelCoord ε i z)) = ((z.1 : ℝ), (z.2 : ℝ))) := by
  have hε := hSigned.2.1
  have hTarget := arcModel_chart_target f p 1 ψ ε r hSigned i
  have hStripTarget := arcStrip_chart_target f p 1 ψ ε r hSigned i
  have hNative : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) boundaryModel ∞ (arcCollar ψ ε i) :=
    hSigned.1.2.2.2.2.2.1.comp_contMDiff (arcModel_contMDiff ε hε i) hTarget
  let lift : arcStrip ε i → ψ.target := fun z => ⟨z.1, hStripTarget z.property⟩
  have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hLiftEmb : Topology.IsEmbedding lift :=
    Topology.IsEmbedding.of_comp hLift continuous_subtype_val Topology.IsEmbedding.subtypeVal
  have hEmbedding := interior_inclusion_isOpenEmbedding.isEmbedding.comp
    (ψ.symm.isEmbedding_restrict.comp (hLiftEmb.comp (arcModelHomeomorph ε hε i).isEmbedding))
  refine ⟨hNative, hEmbedding, ?_, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨arcModelCoord ε i z, ⟨hTarget z, arcModel_mem_strip ε hε i z⟩, rfl⟩
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩
      refine ⟨arcModelInverse ε i ⟨z,hz⟩, ?_⟩
      change (ψ.symm (arcModelCoord ε i (arcModelInverse ε i ⟨z,hz⟩)) : S) = (ψ.symm z : S)
      rw [arcModel_right_inverse ε hε i ⟨z,hz⟩]
  · intro z
    have hValue := hSigned.1.2.2.2.2.2.2.1 (ψ.symm (arcModelCoord ε i z))
      (ψ.map_target (hTarget z))
    change f (ψ.symm (arcModelCoord ε i z) : S) = _
    rw [hValue, ψ.right_inv (hTarget z)]
    have hInverse := congrArg Prod.snd (arcModel_inverse_coord ε hε i z)
    change arcModelCoord ε i z 0 ^ 2 - arcModelCoord ε i z 1 ^ 2 - ε = (z.2 : ℝ) at hInverse
    change f (p : S) + (-(arcModelCoord ε i z 0 ^ 2) + arcModelCoord ε i z 1 ^ 2) = _
    linarith
  · intro z
    change (ψ (ψ.symm (arcModelCoord ε i z)) 1 / Real.sqrt ε,
      ψ (ψ.symm (arcModelCoord ε i z)) 0 ^ 2 -
        ψ (ψ.symm (arcModelCoord ε i z)) 1 ^ 2 - ε) = _
    rw [ψ.right_inv (hTarget z)]
    exact arcModel_inverse_coord ε hε i z

/-- Smoothness of the full ambient inverse on the actual whole chart source;
there is no global smoothness assertion for the raw chart outside its source. -/
theorem arcInverseCoord_contMDiffOn
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source) (ε : ℝ) :
    ContMDiffOn ordinaryModel (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (arcInverseCoord ψ ε) ψ.source := by
  have hU : ContMDiff ordinaryModel 𝓘(ℝ) ∞ (fun z : Plane => z 0) :=
    (coordinateCovector 0).contMDiff
  have hV : ContMDiff ordinaryModel 𝓘(ℝ) ∞ (fun z : Plane => z 1) :=
    (coordinateCovector 1).contMDiff
  have hFirst : ContMDiffOn ordinaryModel 𝓘(ℝ) ∞
      (fun q : SurfaceInterior S => ψ q 1 / Real.sqrt ε) ψ.source := by
    have hMul := (hV.comp_contMDiffOn hψ).mul
      (contMDiffOn_const : ContMDiffOn ordinaryModel 𝓘(ℝ) ∞
        (fun _ : SurfaceInterior S => (Real.sqrt ε)⁻¹) ψ.source)
    exact hMul.congr (fun q _ => by simp only [Function.comp_apply, Pi.mul_apply, div_eq_mul_inv])
  exact hFirst.prodMk
    (((hU.comp_contMDiffOn hψ).pow 2).sub ((hV.comp_contMDiffOn hψ).pow 2) |>.sub_const ε)

end ArcGeometry

/-! ## Actual cap annulus and its full polar inverse -/

private theorem γ_norm (z : Circle) : ‖γ z‖ = 1 :=
  KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_norm z

private theorem ambient_direction_scaled (R : ℝ) (hR : 0 < R) (z : Circle) :
    (StandardDiskManifold.ambientInverse (R • γ z)).1 = z := by
  change PuncturedTorusSmoothCoordinates.totalDirection
    (Complex.orthonormalBasisOneI.repr.symm (R •
      Complex.orthonormalBasisOneI.repr (z : ℂ))) = z
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply,
    PuncturedTorusSmoothCoordinates.totalDirection_pos_smul R hR]

private def circleModelCoord (ε : ℝ) (z : Circle × CTime ε) : Plane :=
  Real.sqrt (ε + (z.2 : ℝ)) • γ z.1

private theorem circleModel_positive (ε : ℝ) (hε : 0 < ε) (z : Circle × CTime ε) :
    0 < ε + (z.2 : ℝ) := by
  have hTime : -ε / 2 < (z.2 : ℝ) := z.2.property.1
  linarith

private theorem circleModel_norm (ε : ℝ) (_hε : 0 < ε) (z : Circle × CTime ε) :
    ‖circleModelCoord ε z‖ = Real.sqrt (ε + (z.2 : ℝ)) := by
  rw [circleModelCoord, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    γ_norm, mul_one]

private theorem circleModel_norm_sq (ε : ℝ) (hε : 0 < ε) (z : Circle × CTime ε) :
    ‖circleModelCoord ε z‖ ^ 2 = ε + (z.2 : ℝ) := by
  rw [circleModel_norm ε hε z, Real.sq_sqrt (circleModel_positive ε hε z).le]

private theorem circleModel_mem_annulus (ε : ℝ) (hε : 0 < ε) (z : Circle × CTime ε) :
    circleModelCoord ε z ∈ annulus ε := by
  change ε / 2 < ‖circleModelCoord ε z‖ ^ 2 ∧ ‖circleModelCoord ε z‖ ^ 2 < 3 * ε / 2
  rw [circleModel_norm_sq ε hε z]
  have hLow : -ε / 2 < (z.2 : ℝ) := z.2.property.1
  have hHigh : (z.2 : ℝ) < ε / 2 := z.2.property.2
  constructor <;> linarith

private theorem annulus_ne_zero (ε : ℝ) (hε : 0 < ε) (z : Plane)
    (hz : z ∈ annulus ε) : z ≠ 0 := by
  intro h
  have hLow := hz.1
  rw [h, norm_zero] at hLow
  nlinarith

private theorem circleModel_contMDiff (ε : ℝ) (hε : 0 < ε) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) ordinaryModel ∞ (circleModelCoord ε) := by
  have hTime : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : Circle × CTime ε => (z.2 : ℝ)) :=
    (contMDiff_subtype_val (U := collarOpen ε)).comp contMDiff_snd
  have hBase : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : Circle × CTime ε => ε + (z.2 : ℝ)) := contMDiff_const.add hTime
  have hRoot : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : Circle × CTime ε => Real.sqrt (ε + (z.2 : ℝ))) := by
    intro z
    exact (Real.contDiffAt_sqrt (circleModel_positive ε hε z).ne').contMDiffAt.comp z (hBase z)
  have hCircle : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) ordinaryModel ∞
      (fun z : Circle × CTime ε => γ z.1) :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp contMDiff_fst
  exact hRoot.smul hCircle

private def circleModelInverse (ε : ℝ) (z : annulus ε) : Circle × CTime ε :=
  ((StandardDiskManifold.ambientInverse z.1).1,
    ⟨‖z.1‖ ^ 2 - ε, by
      have hLow := z.property.1
      have hHigh := z.property.2
      constructor <;> linarith⟩)

private theorem circleModel_left_inverse (ε : ℝ) (hε : 0 < ε) (z : Circle × CTime ε) :
    circleModelInverse ε ⟨circleModelCoord ε z, circleModel_mem_annulus ε hε z⟩ = z := by
  apply Prod.ext
  · exact ambient_direction_scaled _ (Real.sqrt_pos.mpr (circleModel_positive ε hε z)) z.1
  · apply Subtype.ext
    change ‖circleModelCoord ε z‖ ^ 2 - ε = (z.2 : ℝ)
    rw [circleModel_norm_sq ε hε z]
    ring

private theorem circleModel_right_inverse (ε : ℝ) (hε : 0 < ε) (w : annulus ε) :
    circleModelCoord ε (circleModelInverse ε w) = (w : Plane) := by
  have hN : 0 < ‖(w : Plane)‖ := by
    have hLow := w.property.1
    nlinarith [norm_nonneg (w : Plane)]
  have hUnit : ‖‖(w : Plane)‖⁻¹ • (w : Plane)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), inv_mul_cancel₀ hN.ne']
  obtain ⟨z, hz⟩ := KnotHolonomy.Dots.SharedGeometry.exists_circlePoint_of_norm_eq_one _ hUnit
  have hScale : ‖(w : Plane)‖ • γ z = (w : Plane) := by
    change ‖(w : Plane)‖ • KnotHolonomy.Dots.SharedGeometry.circlePoint z = _
    rw [hz, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  have hDirection : (StandardDiskManifold.ambientInverse (w : Plane)).1 = z := by
    rw [← hScale]
    exact ambient_direction_scaled _ hN z
  change Real.sqrt (ε + (‖(w : Plane)‖ ^ 2 - ε)) •
    γ (StandardDiskManifold.ambientInverse (w : Plane)).1 = (w : Plane)
  have hRadius : Real.sqrt (ε + (‖(w : Plane)‖ ^ 2 - ε)) = ‖(w : Plane)‖ := by
    have hAlgebra : ε + (‖(w : Plane)‖ ^ 2 - ε) = ‖(w : Plane)‖ ^ 2 := by ring
    rw [hAlgebra, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hRadius, hDirection]
  exact hScale

/-- Genuine full-annulus parametrization, with the standard existing circle
smooth structure and the actual open normal interval. -/
private def circleModelHomeomorph (ε : ℝ) (hε : 0 < ε) :
    Circle × CTime ε ≃ₜ annulus ε where
  toFun z := ⟨circleModelCoord ε z, circleModel_mem_annulus ε hε z⟩
  invFun := circleModelInverse ε
  left_inv := circleModel_left_inverse ε hε
  right_inv z := Subtype.ext (circleModel_right_inverse ε hε z)
  continuous_toFun := (circleModel_contMDiff ε hε).continuous.subtype_mk _
  continuous_invFun := by
    have hDirection : Continuous (fun z : annulus ε => (StandardDiskManifold.ambientInverse z.1).1) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ((StandardDiskManifold.ambientInverse_contMDiffAt z.1
        (annulus_ne_zero ε hε z.1 z.property)).fst.continuousAt).comp
        continuous_subtype_val.continuousAt
    have hTime : Continuous (fun z : annulus ε => ‖z.1‖ ^ 2 - ε) := by fun_prop
    exact hDirection.prodMk (hTime.subtype_mk _)

section CapGeometry
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

private theorem annulus_chart_target (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : annulus ε ⊆ ψ.target := by
  intro z hz
  have hNorm : ‖z‖ ^ 2 < 3 * ε / 2 := hz.2
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hSmall := hSigned.2.2.1
  apply hSigned.1.2.2.2.2.2.2.2.2
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg z]

/-- The full cap collar covers the exact ambient annulus, with a genuine
native inverse at all its nonzero points. No polar claim is made at the center. -/
theorem circleCollar_geometry (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) boundaryModel ∞ (circleCollar ψ ε) ∧
    Topology.IsEmbedding (circleCollar ψ ε) ∧
    range (circleCollar ψ ε) = imageψ ψ (annulus ε) ∧
    (∀ z : Circle × CTime ε, f (circleCollar ψ ε z) = f (p : S) - ε - (z.2 : ℝ)) ∧
    (∀ z : Circle × CTime ε,
      capInverseCoord ψ ε (ψ.symm (circleModelCoord ε z)) = (z.1, (z.2 : ℝ))) := by
  have hε := hSigned.2.1
  have hAnnulus := annulus_chart_target f p 2 ψ ε r hSigned
  have hTarget (z : Circle × CTime ε) : circleModelCoord ε z ∈ ψ.target :=
    hAnnulus (circleModel_mem_annulus ε hε z)
  have hNative : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) boundaryModel ∞ (circleCollar ψ ε) :=
    hSigned.1.2.2.2.2.2.1.comp_contMDiff (circleModel_contMDiff ε hε) hTarget
  let lift : annulus ε → ψ.target := fun z => ⟨z.1, hAnnulus z.property⟩
  have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hLiftEmb : Topology.IsEmbedding lift :=
    Topology.IsEmbedding.of_comp hLift continuous_subtype_val Topology.IsEmbedding.subtypeVal
  have hEmbedding := interior_inclusion_isOpenEmbedding.isEmbedding.comp
    (ψ.symm.isEmbedding_restrict.comp (hLiftEmb.comp (circleModelHomeomorph ε hε).isEmbedding))
  refine ⟨hNative, hEmbedding, ?_, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨circleModelCoord ε z, ⟨hTarget z, circleModel_mem_annulus ε hε z⟩, rfl⟩
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩
      refine ⟨circleModelInverse ε ⟨z,hz⟩, ?_⟩
      change (ψ.symm (circleModelCoord ε (circleModelInverse ε ⟨z,hz⟩)) : S) = (ψ.symm z : S)
      rw [circleModel_right_inverse ε hε ⟨z,hz⟩]
  · intro z
    have hValue := hSigned.1.2.2.2.2.2.2.1 (ψ.symm (circleModelCoord ε z))
      (ψ.map_target (hTarget z))
    change f (ψ.symm (circleModelCoord ε z) : S) = _
    rw [hValue, ψ.right_inv (hTarget z)]
    have hQ : Q 2 (circleModelCoord ε z) = -(‖circleModelCoord ε z‖ ^ 2) := by
      rw [plane_norm_sq]
      simp [Q]
      ring
    rw [hQ, circleModel_norm_sq ε hε z]
    ring
  · intro z
    change ((StandardDiskManifold.ambientInverse (ψ (ψ.symm (circleModelCoord ε z)))).1,
      ‖ψ (ψ.symm (circleModelCoord ε z))‖ ^ 2 - ε) = (z.1, (z.2 : ℝ))
    rw [ψ.right_inv (hTarget z)]
    apply Prod.ext
    · exact ambient_direction_scaled _ (Real.sqrt_pos.mpr (circleModel_positive ε hε z)) z.1
    · rw [circleModel_norm_sq ε hε z]
      ring

/-- Actual ordinary native inverse coordinates on the entire chart source
minus the true Euclidean zero set. -/
theorem capInverseCoord_contMDiffOn
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source) (ε : ℝ) :
    ContMDiffOn ordinaryModel ((𝓡 1).prod 𝓘(ℝ)) ∞ (capInverseCoord ψ ε)
      (ψ.source ∩ ψ ⁻¹' ({0}ᶜ : Set Plane)) := by
  intro q hq
  have hCoord := hψ q hq.1
  have hDirection := (StandardDiskManifold.ambientInverse_contMDiffAt (ψ q) hq.2).fst
  have hNorm : ContMDiff ordinaryModel 𝓘(ℝ) ∞ (fun z : Plane => ‖z‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff
  exact (hDirection.comp_contMDiffWithinAt q (hCoord.mono inter_subset_left)).prodMk
    (((hNorm.contMDiffAt.comp_contMDiffWithinAt q (hCoord.mono inter_subset_left))).sub_const ε)

end CapGeometry

/-! ## Native attaching maps into the unchanged regular original level -/

section NativeAttaching
universe v
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

/-- A constructed actual interior lift consumes the generated complementary
level immersion. The level charted-space instance is produced by the frozen
native atlas factory rather than supplied as a raw hypothesis. -/
private theorem actual_original_level_lift
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] (J₀ : ModelWithCorners ℝ E H)
    {X : Type v} [TopologicalSpace X] [ChartedSpace H X]
    (f : Scalar (S := S))
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (a : ℝ) (ha : a < 1) (hRA : ∀ q : S, f q = a → ¬IsCritical f q)
    (h : X → SurfaceInterior S) (hNative : ContMDiff J₀ ordinaryModel ∞ h)
    (hValue : ∀ x : X, f (h x : S) = a) :
    letI := nativeOriginalLevelChartedSpace f hBoundary a ha hRA
    ContMDiff J₀ 𝓘(ℝ) ∞
      (fun x : X => (⟨(h x : S), hValue x⟩ : OriginalLevel f a)) := by
  let hRI : ∀ q : SurfaceInterior S, interiorFunction f q = a → ¬IsCritical f (q : S) :=
    fun q hq => hRA (q : S) hq
  let _ := nativeLevelChartedSpace f a hRI
  let _ := nativeOriginalLevelChartedSpace f hBoundary a ha hRA
  let B₀ : X → Level f a := fun x => ⟨h x, hValue x⟩
  have hB₀ : ContMDiff J₀ 𝓘(ℝ) ∞ B₀ :=
    (native_level_lift_contMDiff_iff J₀ f a hRI B₀).mpr
      ⟨hNative.continuous.subtype_mk _, hNative⟩
  obtain ⟨_, _, _, d, hd⟩ := original_regular_level_geometry f hBoundary a ha hRA
  have hActual : (fun x : X => d.symm (B₀ x)) =
      (fun x : X => (⟨(h x : S), hValue x⟩ : OriginalLevel f a)) := by
    funext x
    apply Subtype.ext
    exact congrArg (fun e : OriginalLevel f a ≃ₜ Level f a => (e.symm (B₀ x) : S)) hd
  rw [← hActual]
  exact d.symm.contMDiff.comp hB₀

private theorem arcCoord_contMDiff (ε : ℝ) (hε : 0 < ε) (i : Fin 2) :
    ContMDiff (𝓡∂ 1) ordinaryModel ∞ (arcCoord ε i) := by
  let tZero : CTime ε := ⟨0, by constructor <;> linarith⟩
  have hInsert : ContMDiff (𝓡∂ 1) ((𝓡∂ 1).prod 𝓘(ℝ)) ∞
      (fun y : J => (y,tZero)) := contMDiff_id.prodMk contMDiff_const
  have hActual : (arcModelCoord ε i ∘ fun y : J => (y,tZero)) = arcCoord ε i := by
    funext y
    simp only [Function.comp_apply, arcModelCoord, arcCoord, tZero, add_zero]
  have hNative := (arcModel_contMDiff ε hε i).comp hInsert
  rwa [hActual] at hNative

private theorem arcCoord_chart_target (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (i : Fin 2) (y : J) : arcCoord ε i y ∈ ψ.target := by
  let tZero : CTime ε := ⟨0, by have hε := hSigned.2.1; constructor <;> linarith⟩
  simpa only [arcModelCoord, arcCoord, tZero, add_zero] using
    arcModel_chart_target f p idx ψ ε r hSigned i (y,tZero)

private theorem arcCoord_Q (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (y : J) :
    Q 1 (arcCoord ε i y) = -ε := by
  change -(arcCoord ε i y 0 ^ 2) + arcCoord ε i y 1 ^ 2 = -ε
  have hBase : 0 ≤ ε + ε * (y : ℝ) ^ 2 := by positivity
  simp only [arcCoord, pairPlane_zero, pairPlane_one, mul_pow, σ_sq,
    Real.sq_sqrt hBase, Real.sq_sqrt hε.le, one_mul]
  ring

variable [T2Space S]

/-- Both actual attaching arcs lie in the native original lower regular level;
their embeddings include their closed ends and their ranges are disjoint. -/
theorem exists_native_attaching_arcs (f : Scalar (S := S))
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r)
    (ha : f (p : S) - ε < 1)
    (hRA : ∀ q : S, f q = f (p : S) - ε → ¬IsCritical f q) :
    letI := nativeOriginalLevelChartedSpace f hBoundary (f (p : S) - ε) ha hRA
    ∃ A : Fin 2 → J → OriginalLevel f (f (p : S) - ε),
      (∀ i : Fin 2,
        ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (A i) ∧ Topology.IsEmbedding (A i) ∧
        (∀ y : J, (A i y : S) = (ψ.symm (arcCoord ε i y) : S) ∧
          rawRect ψ ε (face i,y) = (A i y : S))) ∧
      Disjoint (range (A 0)) (range (A 1)) := by
  let _ := nativeOriginalLevelChartedSpace f hBoundary (f (p : S) - ε) ha hRA
  have hε := hSigned.2.1
  have hTarget := arcCoord_chart_target f p 1 ψ ε r hSigned
  have hValue (i : Fin 2) (y : J) : f (ψ.symm (arcCoord ε i y) : S) = f (p : S) - ε := by
    rw [hSigned.1.2.2.2.2.2.2.1 _ (ψ.map_target (hTarget i y)),
      ψ.right_inv (hTarget i y), arcCoord_Q ε hε i y]
    ring
  let A : Fin 2 → J → OriginalLevel f (f (p : S) - ε) :=
    fun i y => ⟨(ψ.symm (arcCoord ε i y) : S), hValue i y⟩
  have hCDF (i : Fin 2) : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (A i) := by
    have hLift : ContMDiff (𝓡∂ 1) ordinaryModel ∞ (fun y : J => ψ.symm (arcCoord ε i y)) :=
      hSigned.1.2.2.2.2.1.comp_contMDiff (arcCoord_contMDiff ε hε i) (hTarget i)
    exact actual_original_level_lift (𝓡∂ 1) f hBoundary (f (p : S) - ε) ha hRA _ hLift (hValue i)
  have hInjective (i : Fin 2) : Injective (A i) := by
    intro y w hEq
    have hI : ψ.symm (arcCoord ε i y) = ψ.symm (arcCoord ε i w) :=
      Subtype.ext (congrArg (fun q : OriginalLevel f (f (p : S) - ε) => (q : S)) hEq)
    have hCoordinate := congrArg (fun q : SurfaceInterior S => ψ q 1) hI
    rw [ψ.right_inv (hTarget i y), ψ.right_inv (hTarget i w)] at hCoordinate
    simp only [arcCoord, pairPlane_one] at hCoordinate
    apply Subtype.ext
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr hε).ne' hCoordinate
  refine ⟨A, ?_, ?_⟩
  · intro i
    refine ⟨hCDF i, ((hCDF i).continuous.isClosedEmbedding (hInjective i)).isEmbedding, ?_⟩
    intro y
    exact ⟨rfl,rfl⟩
  · apply disjoint_left.mpr
    rintro q ⟨y, rfl⟩ ⟨w, hEq⟩
    have hI : ψ.symm (arcCoord ε 1 w) = ψ.symm (arcCoord ε 0 y) :=
      Subtype.ext (congrArg (fun q : OriginalLevel f (f (p : S) - ε) => (q : S)) hEq)
    have hU := congrArg (fun q : SurfaceInterior S => ψ q 0) hI
    rw [ψ.right_inv (hTarget 1 w), ψ.right_inv (hTarget 0 y)] at hU
    simp only [arcCoord, pairPlane_zero, σ, Fin.val_one, Fin.val_zero,
      one_ne_zero, ite_false, ite_true, one_mul, neg_one_mul] at hU
    have hPosY : 0 < Real.sqrt (ε + ε * (y : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hPosW : 0 < Real.sqrt (ε + ε * (w : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    linarith

/-- Actual cap boundary circle lifted into the native original lower regular
level, with literal compatibility with the already proved native disk map. -/
theorem exists_native_attaching_circle (f : Scalar (S := S))
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r)
    (ha : f (p : S) - ε < 1)
    (hRA : ∀ q : S, f q = f (p : S) - ε → ¬IsCritical f q) :
    letI := nativeOriginalLevelChartedSpace f hBoundary (f (p : S) - ε) ha hRA
    ∃ A : Circle → OriginalLevel f (f (p : S) - ε),
      ContMDiff (𝓡 1) 𝓘(ℝ) ∞ A ∧ Topology.IsEmbedding A ∧
      (∀ z : Circle, (A z : S) = (ψ.symm (Real.sqrt ε • γ z) : S) ∧
        diskMap ψ (Real.sqrt ε) (StandardDiskManifold.boundaryCircle z) = (A z : S)) := by
  let _ := nativeOriginalLevelChartedSpace f hBoundary (f (p : S) - ε) ha hRA
  have hε := hSigned.2.1
  let tZero : CTime ε := ⟨0, by constructor <;> linarith⟩
  have hTarget (z : Circle) : Real.sqrt ε • γ z ∈ ψ.target := by
    apply annulus_chart_target f p 2 ψ ε r hSigned
    simpa only [circleModelCoord, tZero, add_zero] using circleModel_mem_annulus ε hε (z,tZero)
  have hRootConst : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun _ : Circle => Real.sqrt ε) := contMDiff_const
  have hGamma : ContMDiff (𝓡 1) ordinaryModel ∞ γ :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff
  have hScaled : ContMDiff (𝓡 1) ordinaryModel ∞ (fun z : Circle => Real.sqrt ε • γ z) := by
    convert hRootConst.smul hGamma using 1
  have hNorm (z : Circle) : ‖Real.sqrt ε • γ z‖ ^ 2 = ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ε), γ_norm,
      mul_one, Real.sq_sqrt hε.le]
  have hValue (z : Circle) : f (ψ.symm (Real.sqrt ε • γ z) : S) = f (p : S) - ε := by
    rw [hSigned.1.2.2.2.2.2.2.1 _ (ψ.map_target (hTarget z)), ψ.right_inv (hTarget z)]
    have hQ : Q 2 (Real.sqrt ε • γ z) = -(‖Real.sqrt ε • γ z‖ ^ 2) := by
      rw [plane_norm_sq]
      simp [Q]
      ring
    rw [hQ, hNorm z]
    ring
  let A : Circle → OriginalLevel f (f (p : S) - ε) :=
    fun z => ⟨(ψ.symm (Real.sqrt ε • γ z) : S), hValue z⟩
  have hLift : ContMDiff (𝓡 1) ordinaryModel ∞ (fun z : Circle => ψ.symm (Real.sqrt ε • γ z)) :=
    hSigned.1.2.2.2.2.1.comp_contMDiff hScaled hTarget
  have hCDF : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ A :=
    actual_original_level_lift (𝓡 1) f hBoundary (f (p : S) - ε) ha hRA _ hLift hValue
  have hInjective : Injective A := by
    intro z w hEq
    have hI : ψ.symm (Real.sqrt ε • γ z) = ψ.symm (Real.sqrt ε • γ w) :=
      Subtype.ext (congrArg (fun q : OriginalLevel f (f (p : S) - ε) => (q : S)) hEq)
    have hCoordinate := congrArg ψ hI
    rw [ψ.right_inv (hTarget z), ψ.right_inv (hTarget w)] at hCoordinate
    have hScaledEq := congrArg (fun v : Plane => (Real.sqrt ε)⁻¹ • v) hCoordinate
    have hGamma : γ z = γ w := by
      simpa only [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_smul] using hScaledEq
    exact KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective hGamma
  exact ⟨A, hCDF, (hCDF.continuous.isClosedEmbedding hInjective).isEmbedding, fun _ => ⟨rfl,rfl⟩⟩

end NativeAttaching

/-! ## Literal endpoint-map output and same-chart principal existence -/

section EndpointMaps
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]
attribute [local instance] StandardDiskManifold.diskChartedSpace
  StandardDiskManifold.disk_isManifold StandardDiskManifold.diskCompactSpace

/-- Actual closed cells, native regular-level attaching maps, whole collars
and full inverse domains. This proposition is an output, never principal input. -/
def EndpointMaps (f : Scalar (S := S))
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (ha : f (p : S) - ε < 1)
    (hRA : ∀ q : S, f q = f (p : S) - ε → ¬IsCritical f q) : Prop :=
  let a := f (p : S) - ε
  letI := nativeOriginalLevelChartedSpace f hBoundary a ha hRA
  if idx.val = 0 then
    ContMDiff boundaryModel boundaryModel ∞ (diskMap ψ (Real.sqrt (2 * ε))) ∧
    Topology.IsEmbedding (diskMap ψ (Real.sqrt (2 * ε))) ∧
    range (diskMap ψ (Real.sqrt (2 * ε))) =
      imageψ ψ (Metric.closedBall 0 (Real.sqrt (2 * ε))) ∧
    (∀ d : StandardDiskManifold.Disk,
      f (diskMap ψ (Real.sqrt (2 * ε)) d) = f (p : S) + 2 * ε * ‖(d : Plane)‖ ^ 2)
  else if idx.val = 1 then
    ContMDiff rectModel boundaryModel ∞ (rawRect ψ ε) ∧
    Topology.IsEmbedding (rawRect ψ ε) ∧
    (∃ A : Fin 2 → J → OriginalLevel f a,
      (∀ i : Fin 2,
        ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (A i) ∧ Topology.IsEmbedding (A i) ∧
        (∀ y : J, (A i y : S) = (ψ.symm (arcCoord ε i y) : S) ∧
          rawRect ψ ε (face i,y) = (A i y : S))) ∧
      Disjoint (range (A 0)) (range (A 1))) ∧
    (∀ i : Fin 2,
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) boundaryModel ∞ (arcCollar ψ ε i) ∧
      Topology.IsEmbedding (arcCollar ψ ε i) ∧
      range (arcCollar ψ ε i) = imageψ ψ (arcStrip ε i) ∧
      (∀ z : J × CTime ε, f (arcCollar ψ ε i z) = a - (z.2 : ℝ)) ∧
      (∀ z : J × CTime ε,
        arcInverseCoord ψ ε (ψ.symm (pairPlaneEquiv
          (σ i * Real.sqrt (ε + ε * (z.1 : ℝ) ^ 2 + (z.2 : ℝ)),
            Real.sqrt ε * (z.1 : ℝ)))) = ((z.1 : ℝ), (z.2 : ℝ)))) ∧
    ContMDiffOn ordinaryModel (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (arcInverseCoord ψ ε) ψ.source
  else
    ContMDiff boundaryModel boundaryModel ∞ (diskMap ψ (Real.sqrt ε)) ∧
    Topology.IsEmbedding (diskMap ψ (Real.sqrt ε)) ∧
    range (diskMap ψ (Real.sqrt ε)) = imageψ ψ (Metric.closedBall 0 (Real.sqrt ε)) ∧
    (∀ d : StandardDiskManifold.Disk,
      f (diskMap ψ (Real.sqrt ε) d) = f (p : S) - ε * ‖(d : Plane)‖ ^ 2) ∧
    (∃ A : Circle → OriginalLevel f a,
      ContMDiff (𝓡 1) 𝓘(ℝ) ∞ A ∧ Topology.IsEmbedding A ∧
      (∀ z : Circle, (A z : S) = (ψ.symm (Real.sqrt ε • γ z) : S) ∧
        diskMap ψ (Real.sqrt ε) (StandardDiskManifold.boundaryCircle z) = (A z : S))) ∧
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) boundaryModel ∞ (circleCollar ψ ε) ∧
    Topology.IsEmbedding (circleCollar ψ ε) ∧
    range (circleCollar ψ ε) = imageψ ψ (annulus ε) ∧
    (∀ z : Circle × CTime ε, f (circleCollar ψ ε z) = a - (z.2 : ℝ)) ∧
    (∀ z : Circle × CTime ε,
      capInverseCoord ψ ε (ψ.symm (Real.sqrt (ε + (z.2 : ℝ)) • γ z.1)) = (z.1, (z.2 : ℝ))) ∧
    ContMDiffOn ordinaryModel ((𝓡 1).prod 𝓘(ℝ)) ∞
      (capInverseCoord ψ ε) (ψ.source ∩ ψ ⁻¹' ({0}ᶜ : Set Plane))

/-- Every endpoint map and attaching collar is constructed from this same
signed chart; the original lower native atlas is generated from actual f. -/
theorem signed_chart_endpoint_maps (f : Scalar (S := S))
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r)
    (ha : f (p : S) - ε < 1)
    (hRA : ∀ q : S, f q = f (p : S) - ε → ¬IsCritical f q) :
    EndpointMaps f hBoundary p idx ψ ε ha hRA := by
  have hε := hSigned.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hSmall := hSigned.2.2.1
  have hBall := hSigned.1.2.2.2.2.2.2.2.2
  have hLift := hSigned.1.2.2.2.2.2.1
  fin_cases idx
  · change _ ∧ _ ∧ _ ∧ _
    have hR : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
    have hRr : Real.sqrt (2 * ε) ≤ r := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 2 * ε by positivity)]
    obtain ⟨hNative, hEmb, hRange⟩ := scaled_disk_chart_geometry ψ hLift hR hr hRr hBall
    refine ⟨hNative, hEmb, hRange, ?_⟩
    intro d
    rw [scaled_disk_chart_value f p 0 ψ r hSigned.1 hR hRr d]
    have hQ : Q 0 (Real.sqrt (2 * ε) • (d : Plane)) =
        ‖Real.sqrt (2 * ε) • (d : Plane)‖ ^ 2 := by rw [plane_norm_sq]; simp [Q]
    rw [hQ, plane_smul_norm_sq, Real.sq_sqrt (show 0 ≤ 2 * ε by positivity)]
  · let _ := nativeOriginalLevelChartedSpace f hBoundary (f (p : S) - ε) ha hRA
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    exact ⟨rawRect_contMDiff f p 1 ψ ε r hSigned, rawRect_isEmbedding f p 1 ψ ε r hSigned,
      exists_native_attaching_arcs f hBoundary p ψ ε r hSigned ha hRA,
      arcCollar_geometry f p ψ ε r hSigned,
      arcInverseCoord_contMDiffOn ψ hSigned.1.2.2.2.1 ε⟩
  · let _ := nativeOriginalLevelChartedSpace f hBoundary (f (p : S) - ε) ha hRA
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    have hR : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hRr : Real.sqrt ε ≤ r := by nlinarith [Real.sq_sqrt hε.le]
    obtain ⟨hNative, hEmb, hRange⟩ := scaled_disk_chart_geometry ψ hLift hR hr hRr hBall
    obtain ⟨hCollar, hCollarEmb, hCollarRange, hCollarValue, hCollarInverse⟩ :=
      circleCollar_geometry f p ψ ε r hSigned
    refine ⟨hNative, hEmb, hRange, ?_,
      exists_native_attaching_circle f hBoundary p ψ ε r hSigned ha hRA,
      hCollar, hCollarEmb, hCollarRange, hCollarValue, hCollarInverse,
      capInverseCoord_contMDiffOn ψ hSigned.1.2.2.2.1 ε⟩
    intro d
    rw [scaled_disk_chart_value f p 2 ψ r hSigned.1 hR hRr d]
    have hQ : Q 2 (Real.sqrt ε • (d : Plane)) = -(‖Real.sqrt ε • (d : Plane)‖ ^ 2) := by
      rw [plane_norm_sq]
      simp [Q]
      ring
    rw [hQ, plane_smul_norm_sq, Real.sq_sqrt hε.le]
    ring

/-- Actual whole single-critical local modification. One signed chart and
radius are chosen before every small-scale bound; all maps, coverage and
regular-level atlas data are generated for the same original smooth f. -/
theorem exists_single_critical_modification (f : Scalar (S := S))
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hc : f (p : S) < 1) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) :
    ∃ (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ),
      SignedChartCore f p idx ψ r ∧
      ∀ (εUpper : ℝ), 0 < εUpper →
      ∃ (ε : ℝ) (M : Scalar (S := S))
        (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
        (ha : f (p : S) - ε < 1)
        (hRA : ∀ q : S, f q = f (p : S) - ε → ¬IsCritical f q),
        ε < εUpper ∧ SignedChart f p idx ψ ε r ∧ Modification f p idx ψ ε r M Φ ∧
        EndpointCoverage f p idx ψ ε M ∧ EndpointMaps f hBoundary p idx ψ ε ha hRA := by
  obtain ⟨idx, ψ, r, hCore⟩ := exists_signed_chart_core f p hp
  refine ⟨idx, ψ, r, hCore, ?_⟩
  intro εUpper hUpper
  obtain ⟨ε, hεUpper, hSigned⟩ :=
    exists_signed_chart_scale f p hp hc hFinite hValues idx ψ r hCore εUpper hUpper
  obtain ⟨M, Φ, hModification⟩ := exists_modification_on_signed_chart f p idx ψ ε r hSigned
  obtain ⟨ha, hRA⟩ := signed_chart_lower_regular f p idx ψ ε r hSigned
  exact ⟨ε, M, Φ, ha, hRA, hεUpper, hSigned, hModification,
    modification_endpoint_coverage f p idx ψ ε r hSigned M Φ hModification,
    signed_chart_endpoint_maps f hBoundary p idx ψ ε r hSigned ha hRA⟩

end EndpointMaps
end KnotHolonomy.Geometry.SurfaceCriticalHandleModification

import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal Convolution
open KnotHolonomy.ProofExecution20261113

open private eLpNorm_comp_smul_volume from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

local notation "E4" => S4StereographicMetric.E4
local notation "Ball" => Metric.ball (0 : E4) 1
local notation "μ" => Measure.restrict (volume : Measure E4) Ball

namespace KnotHolonomy.ProofExecution20261113.OriginalACommonPositiveKernelBoundsTheSquareAndTheActualQuaternion

local instance {E : Type} [TopologicalSpace E] : SecondCountableTopologyEither E4 E :=
  secondCountableTopologyEither_of_left E4 E

-- The displacement has two contributions.  The change of center is
-- controlled by the norm of z, even when the point y is outside Ball.
private lemma sample_displacement {d : ℝ} {y z : E4}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hz : z ∈ Ball)
    (hsmall : z - y ∈ Metric.ball 0 (1 - d)) :
    dist (d • y) z ≤ 2 * (1 - d) := by
  have hz₁ : ‖z‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hz.le
  have hdist : ‖y - z‖ ≤ 1 - d := by
    rw [Metric.mem_ball, dist_zero_right, norm_sub_rev] at hsmall
    exact hsmall.le
  have hδ : 0 ≤ 1 - d := sub_nonneg.mpr hd₁
  have hshift : d • y - z = d • (y - z) - (1 - d) • z := by module
  rw [dist_eq_norm, hshift]
  calc
    ‖d • (y - z) - (1 - d) • z‖ ≤ ‖d • (y - z)‖ + ‖(1 - d) • z‖ :=
      norm_sub_le _ _
    _ = d * ‖y - z‖ + (1 - d) * ‖z‖ := by
      rw [norm_smul_of_nonneg hd.le, norm_smul_of_nonneg hδ]
    _ ≤ (1 - d) + (1 - d) :=
      add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans hdist)
        (mul_le_of_le_one_right hδ hz₁)
    _ = 2 * (1 - d) := (two_mul _).symm

private lemma sample_in_inner_domain {x z : E4} {r d : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall x (2 * r) ⊆ Ball)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hδ : 1 - d < r / 3)
    {η : E4 → ℝ} (hs : Function.support η ⊆ Metric.ball 0 (1 - d))
    (hz : z ∈ Metric.closedBall x r) :
    ∀ y, η (z - y) ≠ 0 → d • y ∈ Metric.ball x (2 * r) := by
  have hzdist : dist z x ≤ r := Metric.mem_closedBall.mp hz
  have hzB : z ∈ Ball :=
    hsub (Metric.mem_closedBall.mpr (hzdist.trans (by linarith)))
  intro y hy
  have hsmall : z - y ∈ Metric.ball 0 (1 - d) := hs hy
  have hmove := sample_displacement hd hd₁ hzB hsmall
  apply Metric.mem_ball.mpr
  calc
    dist (d • y) x ≤ dist (d • y) z + dist z x := dist_triangle _ _ _
    _ ≤ 2 * (1 - d) + r := add_le_add hmove hzdist
    _ < 2 * r := by linarith

-- Pull back the implication on the full Haar measure.  The original
-- exceptional set need only be null for the indicated restricted measure.
private lemma dilated_local_ae {s : Set E4} (hs : MeasurableSet s)
    {P : E4 → Prop} (hP : ∀ᵐ y ∂volume.restrict s, P y)
    {d : ℝ} (hd : 0 < d) :
    ∀ᵐ y : E4 ∂volume, d • y ∈ s → P (d • y) := by
  have hfull : ∀ᵐ y : E4 ∂volume, y ∈ s → P y := (ae_restrict_iff' hs).mp hP
  exact (Measure.quasiMeasurePreserving_smul volume hd.ne').tendsto_ae.eventually hfull

private lemma dilated_indicator_nonnegative {F : E4 → ℝ}
    (hF : ∀ᵐ y ∂μ, 0 ≤ F y) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ y : E4 ∂volume, 0 ≤ Set.indicator Ball F (d • y) := by
  have hp : ∀ᵐ y : E4 ∂volume, d • y ∈ Ball → 0 ≤ F (d • y) :=
    dilated_local_ae Metric.isOpen_ball.measurableSet hF hd
  filter_upwards [hp] with y hy
  by_cases h : d • y ∈ Ball
  · rw [Set.indicator_of_mem h]
    exact hy h
  · exact le_of_eq (Set.indicator_of_notMem h F).symm

private lemma nonnegative_average {F η : E4 → ℝ}
    (hF : ∀ᵐ y ∂μ, 0 ≤ F y) (hη : ∀ y, 0 ≤ η y)
    {d : ℝ} (hd : 0 < d) (z : E4) :
    0 ≤ ∫ y, η (z - y) • Set.indicator Ball F (d • y) := by
  apply integral_nonneg_of_ae
  filter_upwards [dilated_indicator_nonnegative hF hd] with y hy
  exact mul_nonneg (hη (z - y)) hy

-- Use the exact four-dimensional change of variables at exponent one.
-- This gives genuine integrability before adding the unit-mass term.
private lemma dilated_indicator_integrable {E : Type} [NormedAddCommGroup E]
    {G : E4 → E} (hG : Integrable G μ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun y => Set.indicator Ball G (d • y)) volume := by
  have hext : Integrable (Set.indicator Ball G) volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hG
  have hone : MemLp (Set.indicator Ball G) 1 volume :=
    memLp_one_iff_integrable.mpr hext
  have hscale := eLpNorm_comp_smul_volume (p := 1) le_rfl hd hext.aestronglyMeasurable
  rw [ENNReal.ofReal_one] at hscale
  apply memLp_one_iff_integrable.mp
  rw [memLp_iff, hscale]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hone.eLpNorm_lt_top

private lemma weighted_row_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E4 → E} (hG : Integrable G μ)
    {d : ℝ} (hd : 0 < d) {η : E4 → ℝ}
    (hη : Continuous η) (hs : HasCompactSupport η) (z : E4) :
    Integrable (fun y => η (z - y) • Set.indicator Ball G (d • y)) volume := by
  have hext := dilated_indicator_integrable hG hd
  have hconv : ConvolutionExistsAt (fun y => Set.indicator Ball G (d • y)) η z
      (ContinuousLinearMap.lsmul ℝ ℝ).flip volume :=
    hs.convolutionExists_right _ hext.locallyIntegrable hη z
  exact hconv

-- There is no need to choose representatives which satisfy the bound
-- everywhere.  Off the translated support both weighted rows vanish.
private lemma compare_weighted_rows {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E4 → E} {F η : E4 → ℝ} {d C : ℝ} {z y : E4}
    (hη : 0 ≤ η (z - y))
    (hs : η (z - y) ≠ 0 → d • y ∈ Ball ∧ ‖G (d • y)‖ ≤ C * (1 + F (d • y))) :
    ‖η (z - y) • Set.indicator Ball G (d • y)‖ ≤
      C * (η (z - y) + η (z - y) • Set.indicator Ball F (d • y)) := by
  by_cases hzero : η (z - y) = 0
  · simp [hzero]
  obtain ⟨hB, hG⟩ := hs hzero
  rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB, norm_smul_of_nonneg hη]
  calc
    η (z - y) * ‖G (d • y)‖ ≤ η (z - y) * (C * (1 + F (d • y))) :=
      mul_le_mul_of_nonneg_left hG hη
    _ = C * (η (z - y) + η (z - y) • F (d • y)) := by
      rw [smul_eq_mul]
      ring

private lemma local_majorization_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x z : E4} {r d C : ℝ} {G : E4 → E} {F η : E4 → ℝ}
    (hsub : Metric.closedBall x (2 * r) ⊆ Ball) (hd : 0 < d)
    (hη : ∀ y, 0 ≤ η y)
    (hs : ∀ y, η (z - y) ≠ 0 → d • y ∈ Metric.ball x (2 * r))
    (hbound : ∀ᵐ y ∂volume.restrict (Metric.ball x (2 * r)),
      ‖G y‖ ≤ C * (1 + F y)) :
    ∀ᵐ y : E4 ∂volume, ‖η (z - y) • Set.indicator Ball G (d • y)‖ ≤
      C * (η (z - y) + η (z - y) • Set.indicator Ball F (d • y)) := by
  have hp : ∀ᵐ y : E4 ∂volume, d • y ∈ Metric.ball x (2 * r) →
      ‖G (d • y)‖ ≤ C * (1 + F (d • y)) :=
    dilated_local_ae Metric.isOpen_ball.measurableSet hbound hd
  filter_upwards [hp] with y hy
  apply compare_weighted_rows (hη (z - y))
  intro hne
  have hloc := hs y hne
  exact ⟨hsub (Metric.ball_subset_closedBall hloc), hy hloc⟩

-- Split the majorant only after proving that both summands are integrable.
private lemma integrate_affine_majorant {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {a b : E4 → ℝ} {g : E4 → E} {C : ℝ}
    (ha : Integrable a volume) (hb : Integrable b volume) (hg : Integrable g volume)
    (hone : (∫ y, a y) = 1)
    (hbound : ∀ᵐ y : E4 ∂volume, ‖g y‖ ≤ C * (a y + b y)) :
    ‖∫ y, g y‖ ≤ C * (1 + ∫ y, b y) := by
  have hi : Integrable (fun y => C * (a y + b y)) volume :=
    (ha.add hb).const_mul C
  calc
    ‖∫ y, g y‖ ≤ ∫ y, ‖g y‖ := norm_integral_le_integral_norm g
    _ ≤ ∫ y, C * (a y + b y) := integral_mono_ae hg.norm hi hbound
    _ = C * ∫ y, a y + b y := integral_const_mul C _
    _ = C * (1 + ∫ y, b y) := by
      rw [integral_add ha hb, hone]

private lemma normalized_translated_kernel {η : E4 → ℝ}
    (hη : Continuous η) (hc : HasCompactSupport η)
    (hone : (∫ y, η y) = 1) (z : E4) :
    Integrable (fun y => η (z - y)) volume ∧ (∫ y, η (z - y)) = 1 := by
  have hint : Integrable η volume := hη.integrable_of_hasCompactSupport hc
  exact ⟨hint.comp_sub_left z, (integral_sub_left_eq_self η volume z).trans hone⟩

theorem a_common_positive_kernel_bounds_the_square_and_the_actual_quaternion :
∀ (x : E4) (r d : ℝ), 0 < r → Metric.closedBall x (2 * r) ⊆ Ball →
  1 / 2 ≤ d → d ≤ 1 → 1 - d < r / 3 →
  ∀ η : E4 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    (∀ y, 0 ≤ η y) → (∫ y, η y) = 1 → Function.support η ⊆ Metric.ball 0 (1 - d) →
  ∀ F : E4 → ℝ, Integrable F μ → (∀ᵐ y ∂μ, 0 ≤ F y) →
  let h := fun (z : E4) => ∫ y, η (z - y) • Set.indicator Ball F (d • y)
  ∀ z ∈ Metric.closedBall x r, 0 ≤ h z ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ G : E4 → E, Integrable G μ → ∀ C : ℝ, 0 ≤ C →
      (∀ᵐ y ∂volume.restrict (Metric.ball x (2 * r)), ‖G y‖ ≤ C * (1 + F y)) →
      ‖∫ y, η (z - y) • Set.indicator Ball G (d • y)‖ ≤ C * (1 + h z) := by
  intro x r d hr hsub hd₀ hd₁ hδ η hη hc hpos hone hs F hF hFpos h z hz
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hd₀
  refine ⟨nonnegative_average hFpos hpos hd z, ?_⟩
  have hloc := sample_in_inner_domain hr hsub hd hd₁ hδ hs hz
  obtain ⟨ha, hamass⟩ := normalized_translated_kernel hη.continuous hc hone z
  have hb := weighted_row_integrable hF hd hη.continuous hc z
  intro E _ _ _ G hG C _hC hbound
  have hg := weighted_row_integrable hG hd hη.continuous hc z
  exact integrate_affine_majorant ha hb hg hamass
    (local_majorization_ae hsub hd hpos hloc hbound)

private theorem checkedExpected :
  ∀ (x : E4) (r d : ℝ), 0 < r → Metric.closedBall x (2 * r) ⊆ Ball →
  1 / 2 ≤ d → d ≤ 1 → 1 - d < r / 3 →
  ∀ η : E4 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    (∀ y, 0 ≤ η y) → (∫ y, η y) = 1 → Function.support η ⊆ Metric.ball 0 (1 - d) →
  ∀ F : E4 → ℝ, Integrable F μ → (∀ᵐ y ∂μ, 0 ≤ F y) →
  let h := fun (z : E4) => ∫ y, η (z - y) • Set.indicator Ball F (d • y)
  ∀ z ∈ Metric.closedBall x r, 0 ≤ h z ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ G : E4 → E, Integrable G μ → ∀ C : ℝ, 0 ≤ C →
      (∀ᵐ y ∂volume.restrict (Metric.ball x (2 * r)), ‖G y‖ ≤ C * (1 + F y)) →
      ‖∫ y, η (z - y) • Set.indicator Ball G (d • y)‖ ≤ C * (1 + h z) := a_common_positive_kernel_bounds_the_square_and_the_actual_quaternion

end KnotHolonomy.ProofExecution20261113.OriginalACommonPositiveKernelBoundsTheSquareAndTheActualQuaternion

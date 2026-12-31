import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 50000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open private skew_left skew_right from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
open private smooth_direction compact_direction from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeQuaternionTestsAlreadyDetermineTheFourOffAxisFirstRows

/- All products are taken in their prescribed order.  The same multiplier
   estimates apply to W and to a compact test, with no bound on W. -/
private theorem coefficient_bounds
    {O : Set E4} (hO : IsOpen O) {b c : E4 → Quaternion ℝ} {L : ℝ}
    (hc : ContinuousOn b O ∧ ContinuousOn c O)
    (hb : ∀ x ∈ O, ‖b x‖ ≤ L ∧ ‖c x‖ ≤ L) :
    MemLp b (⊤ : ℝ≥0∞) (volume.restrict O) ∧
    MemLp c (⊤ : ℝ≥0∞) (volume.restrict O) := by
  constructor
  · apply memLp_top_of_bound (hc.1.aestronglyMeasurable hO.measurableSet) L
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact (hb x hx).1
  · apply memLp_top_of_bound (hc.2.aestronglyMeasurable hO.measurableSet) L
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact (hb x hx).2

private theorem row_mem
    {ν : Measure E4} {b c r w : E4 → Quaternion ℝ}
    (hb : MemLp b (⊤ : ℝ≥0∞) ν) (hc : MemLp c (⊤ : ℝ≥0∞) ν)
    (hr : MemLp r 2 ν) (hw : MemLp w 2 ν) :
    MemLp (fun x => r x - b x * w x + w x * c x) 2 ν := by
  have hbw : MemLp (b * w) 2 ν := hb.mul hw
  have hwc : MemLp (w * c) 2 ν := hw.mul hc
  exact (hr.sub hbw).add hwc

private theorem row_growth
    (b c r w : Quaternion ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hb : ‖b‖ ≤ L) (hc : ‖c‖ ≤ L) (hr : ‖r‖ ≤ L) :
    ‖r - b * w + w * c‖ ≤ (2 * L) * (1 + ‖w‖) := by
  have hbw : ‖b * w‖ ≤ L * ‖w‖ :=
    (norm_mul_le b w).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg w))
  have hwc : ‖w * c‖ ≤ ‖w‖ * L :=
    (norm_mul_le w c).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg w))
  calc
    ‖r - b * w + w * c‖ ≤ ‖r - b * w‖ + ‖w * c‖ := norm_add_le _ _
    _ ≤ (‖r‖ + ‖b * w‖) + ‖w * c‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (L + L * ‖w‖) + ‖w‖ * L := add_le_add (add_le_add hr hbw) hwc
    _ ≤ (2 * L) * (1 + ‖w‖) := by linarith only [hL]

private theorem row_on_window
    {O : Set E4} (hO : IsOpen O) {b c r w : E4 → Quaternion ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hbc : ∀ x ∈ O, ‖b x‖ ≤ L ∧ ‖c x‖ ≤ L)
    (hr : ∀ᵐ x ∂volume.restrict O, ‖r x‖ ≤ L) :
    ∀ᵐ x ∂volume.restrict O,
      ‖r x - b x * w x + w x * c x‖ ≤ (2 * L) * (1 + ‖w x‖) := by
  filter_upwards [ae_restrict_mem hO.measurableSet, hr] with x hx hrx
  exact row_growth (b x) (c x) (r x) (w x) hL (hbc x hx).1 (hbc x hx).2 hrx

private theorem test_derivative_mem
    {ν : Measure E4} [IsFiniteMeasureOnCompacts ν] {φ : E4 → Quaternion ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (i : Fin 4) :
    MemLp (D φ i) 2 ν := by
  have hD : Continuous (D φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hD.memLp_of_hasCompactSupport (hk.fderiv_apply ℝ (S4StereographicMetric.basis i))

private theorem covariant_test_mem
    {ν : Measure E4} {b c φ : E4 → Quaternion ℝ} {i : Fin 4}
    (hb : MemLp b (⊤ : ℝ≥0∞) ν) (hc : MemLp c (⊤ : ℝ≥0∞) ν)
    (hp : MemLp φ 2 ν) (hd : MemLp (D φ i) 2 ν) :
    MemLp (fun x => D φ i x + b x * φ x - φ x * c x) 2 ν := by
  have hbp : MemLp (b * φ) 2 ν := hb.mul hp
  have hpc : MemLp (φ * c) 2 ν := hp.mul hc
  exact (hd.add hbp).sub hpc

private theorem integrable_pair
    {ν : Measure E4} {v w : E4 → Quaternion ℝ}
    (hv : MemLp v 2 ν) (hw : MemLp w 2 ν) :
    Integrable (fun x => ⟪v x, w x⟫_ℝ) ν := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hv.toLp v) (hw.toLp w)).congr
  filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with x hx hy
  rw [hx, hy]

/- Taking the skew adjoints before splitting the integral avoids any
   assumption on either coefficient away from the window. -/
private theorem signed_pair
    (b c r w p v : Quaternion ℝ) (hb : b.re = 0) (hc : c.re = 0) :
    ⟪p, r - b * w + w * c⟫_ℝ - ⟪-v, w⟫_ℝ =
      ⟪r, p⟫_ℝ + ⟪w, v + b * p - p * c⟫_ℝ := by
  rw [real_inner_comm (r - b * w + w * c) p, real_inner_comm w (-v),
    inner_add_left, inner_sub_left, inner_neg_right, inner_sub_right, inner_add_right]
  linarith only [skew_left b w p hb, skew_right c w p hc]

private theorem move_integral
    {ν : Measure E4} {F G A B : E4 → ℝ}
    (hf : Integrable F ν) (hg : Integrable G ν)
    (ha : Integrable A ν) (hb : Integrable B ν)
    (he : ∀ᵐ x ∂ν, F x - G x = A x + B x)
    (hzero : (∫ x, A x ∂ν) + (∫ x, B x ∂ν) = 0) :
    (∫ x, F x ∂ν) = ∫ x, G x ∂ν := by
  apply sub_eq_zero.mp
  calc
    (∫ x, F x ∂ν) - (∫ x, G x ∂ν) = ∫ x, F x - G x ∂ν := (integral_sub hf hg).symm
    _ = ∫ x, A x + B x ∂ν := integral_congr_ae he
    _ = (∫ x, A x ∂ν) + (∫ x, B x ∂ν) := integral_add ha hb
    _ = 0 := hzero

private theorem first_test
    {O : Set E4} (hO : IsOpen O) {b c r w : E4 → Quaternion ℝ}
    (hskew : ∀ x ∈ O, (b x).re = 0 ∧ (c x).re = 0)
    (hb : MemLp b (⊤ : ℝ≥0∞) (volume.restrict O))
    (hc : MemLp c (⊤ : ℝ≥0∞) (volume.restrict O))
    (hr : MemLp r 2 (volume.restrict O)) (hw : MemLp w 2 (volume.restrict O))
    (i : Fin 4) (φ : E4 → Quaternion ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    let ν := (volume : Measure E4).restrict O
    let g := fun x => r x - b x * w x + w x * c x
    let test := fun x => D φ i x + b x * φ x - φ x * c x
    (∫ x, ⟪r x, φ x⟫_ℝ ∂ν) + (∫ x, ⟪w x, test x⟫_ℝ ∂ν) = 0 →
      Integrable (fun x => ⟪φ x, g x⟫_ℝ) ν ∧
      Integrable (fun x => ⟪-D φ i x, w x⟫_ℝ) ν ∧
      (∫ x, ⟪φ x, g x⟫_ℝ ∂ν) = ∫ x, ⟪-D φ i x, w x⟫_ℝ ∂ν := by
  intro ν g test hzero
  have hp : MemLp φ 2 ν := hφ.continuous.memLp_of_hasCompactSupport hk
  have hd : MemLp (D φ i) 2 ν := test_derivative_mem hφ hk i
  have ht : MemLp test 2 ν := covariant_test_mem hb hc hp hd
  have hg : MemLp g 2 ν := row_mem hb hc hr hw
  have hleft := integrable_pair hp hg
  have hright : Integrable (fun x => ⟪-D φ i x, w x⟫_ℝ) ν :=
    integrable_pair hd.neg hw
  refine ⟨hleft, hright, move_integral hleft hright (integrable_pair hr hp)
    (integrable_pair hw ht) ?_ hzero⟩
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  exact signed_pair (b x) (c x) (r x) (w x) (φ x) (D φ i x)
    (hskew x hx).1 (hskew x hx).2

/- Testing against a scalar times a fixed quaternion identifies the actual
   Bochner integral rather than just its scalar projections. -/
private theorem scalar_test
    {O : Set E4} {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ O) (q : Quaternion ℝ) :
    let φ := fun x => ψ x • q
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O ∧
      ∀ i x, D φ i x = D ψ i x • q := by
  intro φ
  have hsub : tsupport φ ⊆ tsupport ψ :=
    tsupport_smul_subset_left ψ (fun _ => q)
  refine ⟨hψ.smul_const q, hk.smul_right (f' := fun _ => q), hsub.trans hs, ?_⟩
  intro i x
  have h := ((hψ.differentiable (by simp) x).hasFDerivAt.smul_const q).fderiv
  exact congrArg (fun A : E4 →L[ℝ] Quaternion ℝ => A (S4StereographicMetric.basis i)) h

private theorem scalar_projection
    {ν : Measure E4} {g w : E4 → Quaternion ℝ} {ψ : E4 → ℝ}
    (i : Fin 4) (q : Quaternion ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) {O : Set E4} (hs : tsupport ψ ⊆ O)
    (ht : ∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      (∫ x, ⟪φ x, g x⟫_ℝ ∂ν) = ∫ x, ⟪-D φ i x, w x⟫_ℝ ∂ν) :
    (∫ x, ⟪q, ψ x • g x⟫_ℝ ∂ν) = -(∫ x, ⟪q, D ψ i x • w x⟫_ℝ ∂ν) := by
  let φ := fun x => ψ x • q
  obtain ⟨hp, hc, ho, hd⟩ := scalar_test hψ hk hs q
  calc
    (∫ x, ⟪q, ψ x • g x⟫_ℝ ∂ν) = ∫ x, ⟪φ x, g x⟫_ℝ ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [φ, real_inner_smul_right, real_inner_smul_left]
    _ = ∫ x, ⟪-D φ i x, w x⟫_ℝ ∂ν := ht φ hp hc ho
    _ = ∫ x, -⟪q, D ψ i x • w x⟫_ℝ ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      have hx : D φ i x = D ψ i x • q := hd i x
      rw [hx, inner_neg_left, real_inner_smul_left, real_inner_smul_right]
    _ = -(∫ x, ⟪q, D ψ i x • w x⟫_ℝ ∂ν) := integral_neg _

private theorem integrable_scalar_row
    {ν : Measure E4} [IsFiniteMeasure ν] {v : E4 → Quaternion ℝ} {ψ : E4 → ℝ}
    (hv : MemLp v 2 ν) (hp : Continuous ψ) (hk : HasCompactSupport ψ) :
    Integrable (fun x => ψ x • v x) ν := by
  have h : MemLp (ψ • v) 2 ν := (hp.memLp_top_of_hasCompactSupport hk ν).smul hv
  exact h.integrable (by norm_num)

private theorem from_quaternion_tests
    {O : Set E4} (hOB : O ⊆ Ball) {w g : E4 → Quaternion ℝ} (i : Fin 4)
    (hw : MemLp w 2 (volume.restrict O)) (hg : MemLp g 2 (volume.restrict O))
    (ht : ∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      (∫ x, ⟪φ x, g x⟫_ℝ ∂volume.restrict O) =
        ∫ x, ⟪-D φ i x, w x⟫_ℝ ∂volume.restrict O) :
    weakSixLocalDirection O w g i := by
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hOB).trans_lt measure_ball_lt_top⟩
  let ν := (volume : Measure E4).restrict O
  change ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
    (∫ x, ψ x • g x ∂ν) = -(∫ x, D ψ i x • w x ∂ν)
  intro ψ hψ hk hs
  have hg' : Integrable (fun x => ψ x • g x) ν :=
    integrable_scalar_row hg hψ.continuous hk
  have hw' : Integrable (fun x => D ψ i x • w x) ν :=
    integrable_scalar_row hw (smooth_direction hψ i).continuous (compact_direction hk i)
  apply ext_inner_left ℝ
  intro q
  rw [inner_neg_right, ← integral_inner hg' q, ← integral_inner hw' q]
  exact scalar_projection i q hψ hk hs ht

theorem three_quaternion_tests_already_determine_the_four_off_axis_first_rows :
∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (B C R : Fin 4 → E4 → Quaternion ℝ) (W : E4 → Quaternion ℝ) (L : ℝ), 0 ≤ L →
    let ν := (volume : Measure E4).restrict O
    (∀ i, ContinuousOn (B i) O ∧ ContinuousOn (C i) O) →
    (∀ i x, x ∈ O → (B i x).re = 0 ∧ (C i x).re = 0 ∧
      ‖B i x‖ ≤ L ∧ ‖C i x‖ ≤ L) →
    MemLp W 2 ν → (∀ i, MemLp (R i) 2 ν) → (∀ i, ∀ᵐ z ∂ν, ‖R i z‖ ≤ L) →
    let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (x : E4) =>
      fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))
    let D := fun i φ x => d i φ x + B i x * φ x - φ x * C i x
    (∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) + (∫ x, ⟪W x, D i φ x⟫_ℝ ∂ν) = 0) →
    let g := fun i x => R i x - B i x * W x + W x * C i x
    (∀ i, MemLp (g i) 2 ν ∧ ∀ᵐ z ∂ν, ‖g i z‖ ≤ (2 * L) * (1 + ‖W z‖)) ∧
    (∀ i, ∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun z => ⟪φ z, g i z⟫_ℝ) ν ∧
      Integrable (fun z => ⟪-d i φ z, W z⟫_ℝ) ν ∧
      (∫ z, ⟪φ z, g i z⟫_ℝ ∂ν) = ∫ z, ⟪-d i φ z, W z⟫_ℝ ∂ν) ∧
    ∀ i, weakSixLocalDirection O W (g i) i := by
  intro O hO hOB B C R W L hL ν hcont hbc hw hr hbound d cov htest g
  have hcoeff (i : Fin 4) :
      MemLp (B i) (⊤ : ℝ≥0∞) ν ∧ MemLp (C i) (⊤ : ℝ≥0∞) ν :=
    coefficient_bounds hO (hcont i) (fun x hx => (hbc i x hx).2.2)
  have hmem (i : Fin 4) : MemLp (g i) 2 ν :=
    row_mem (hcoeff i).1 (hcoeff i).2 (hr i) hw
  have hgrowth (i : Fin 4) :
      ∀ᵐ z ∂ν, ‖g i z‖ ≤ (2 * L) * (1 + ‖W z‖) :=
    row_on_window (w := W) hO hL
      (b := B i) (c := C i) (fun x hx => (hbc i x hx).2.2) (hbound i)
  have hmoved (i : Fin 4) (φ : E4 → Quaternion ℝ)
      (hp : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
      Integrable (fun z => ⟪φ z, g i z⟫_ℝ) ν ∧
      Integrable (fun z => ⟪-d i φ z, W z⟫_ℝ) ν ∧
      (∫ z, ⟪φ z, g i z⟫_ℝ ∂ν) = ∫ z, ⟪-d i φ z, W z⟫_ℝ ∂ν := by
    have hskew : ∀ x ∈ O, (B i x).re = 0 ∧ (C i x).re = 0 :=
      fun x hx => ⟨(hbc i x hx).1, (hbc i x hx).2.1⟩
    exact first_test hO hskew (hcoeff i).1 (hcoeff i).2 (hr i) hw i φ hp hk
      (htest φ hp hk hs i)
  refine ⟨fun i => ⟨hmem i, hgrowth i⟩, hmoved, ?_⟩
  intro i
  exact from_quaternion_tests hOB i hw (hmem i)
    (fun φ hp hk hs => (hmoved i φ hp hk hs).2.2)

private theorem checkedExpected :
  ∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (B C R : Fin 4 → E4 → Quaternion ℝ) (W : E4 → Quaternion ℝ) (L : ℝ), 0 ≤ L →
    let ν := (volume : Measure E4).restrict O
    (∀ i, ContinuousOn (B i) O ∧ ContinuousOn (C i) O) →
    (∀ i x, x ∈ O → (B i x).re = 0 ∧ (C i x).re = 0 ∧
      ‖B i x‖ ≤ L ∧ ‖C i x‖ ≤ L) →
    MemLp W 2 ν → (∀ i, MemLp (R i) 2 ν) → (∀ i, ∀ᵐ z ∂ν, ‖R i z‖ ≤ L) →
    let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (x : E4) =>
      fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))
    let D := fun i φ x => d i φ x + B i x * φ x - φ x * C i x
    (∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) + (∫ x, ⟪W x, D i φ x⟫_ℝ ∂ν) = 0) →
    let g := fun i x => R i x - B i x * W x + W x * C i x
    (∀ i, MemLp (g i) 2 ν ∧ ∀ᵐ z ∂ν, ‖g i z‖ ≤ (2 * L) * (1 + ‖W z‖)) ∧
    (∀ i, ∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun z => ⟪φ z, g i z⟫_ℝ) ν ∧
      Integrable (fun z => ⟪-d i φ z, W z⟫_ℝ) ν ∧
      (∫ z, ⟪φ z, g i z⟫_ℝ ∂ν) = ∫ z, ⟪-d i φ z, W z⟫_ℝ ∂ν) ∧
    ∀ i, weakSixLocalDirection O W (g i) i := three_quaternion_tests_already_determine_the_four_off_axis_first_rows

end KnotHolonomy.ProofExecution20261113.OriginalThreeQuaternionTestsAlreadyDetermineTheFourOffAxisFirstRows

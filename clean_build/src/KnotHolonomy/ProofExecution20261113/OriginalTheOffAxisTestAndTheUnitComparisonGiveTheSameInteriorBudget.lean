import KnotHolonomy.ProofExecution20261113.OriginalAllFourMovedQuaternionRowsCrossThePhysicalAxisAtOnce
import KnotHolonomy.ProofExecution20261113.OriginalAContinuousCovariantRightHandSideRecoversThePhysicalFirstEquation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Order.LiminfLimsup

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
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball)
open OriginalAllFourMovedQuaternionRowsCrossThePhysicalAxisAtOnce
  (all_four_moved_quaternion_rows_cross_the_physical_axis_at_once)
open OriginalAContinuousCovariantRightHandSideRecoversThePhysicalFirstEquation
  (a_continuous_covariant_right_hand_side_recovers_the_physical_first_equation)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisTestAndTheUnitComparisonGiveTheSameInteriorBudget

-- A local change of representative preserves the error, even if the comparator
-- has not been supplied with a separate measurability hypothesis.
private theorem restrict_comparison
    {ν μ : Measure E4} (hμ : μ ≤ ν)
    {P W b : ℕ → E4 → Quaternion ℝ}
    (he : ∀ n, P n =ᵐ[μ] W n)
    (hw : ∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν)
    (hlim : Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0)) :
    (∀ n, MemLp (P n) 2 μ) ∧
    (∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (P n - b n) 2 μ) ∧
    Tendsto (fun n => (eLpNorm (P n - b n) 2 μ).toReal) atTop (𝓝 0) := by
  have hd (n : ℕ) : P n - b n =ᵐ[μ] W n - b n := by
    filter_upwards [he n] with z hz
    simp only [Pi.sub_apply, hz]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (memLp_congr_ae (he n)).2 ((hw n).1.mono_measure hμ)
  · intro n
    exact ⟨(hw n).2.1.filter_mono (ae_mono hμ),
      (memLp_congr_ae (hd n)).2 ((hw n).2.2.mono_measure hμ)⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => ENNReal.toReal_nonneg) ?_
    intro n
    change (eLpNorm (P n - b n) 2 μ).toReal ≤ (eLpNorm (W n - b n) 2 ν).toReal
    apply ENNReal.toReal_mono (hw n).2.2.eLpNorm_lt_top.ne
    rw [eLpNorm_congr_ae (hd n)]
    exact eLpNorm_mono_measure _ hμ

-- Keep the measure factor in extended reals until both factors are known finite.
-- This argument includes the case that the restricted measure vanishes.
private theorem error_integral
    {μ : Measure E4} [IsFiniteMeasure μ] {f : E4 → Quaternion ℝ} (hf : MemLp f 2 μ) :
    (∫ z, ‖f z‖ ∂μ) ≤ (eLpNorm f 2 μ).toReal * (μ univ ^ (1 / 2 : ℝ)).toReal := by
  have hmeas := hf.aestronglyMeasurable
  have hcmp : eLpNorm f 1 μ ≤ eLpNorm f 2 μ * μ univ ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) hmeas
    have he : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
      norm_num
    rw [he] at h
    exact h
  have hfin : μ univ ^ (1 / 2 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  rw [integral_norm_eq_lintegral_enorm hmeas, ← eLpNorm_one_eq_lintegral_enorm hmeas,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hfin) hcmp

-- The converging sequence is bounded on the entire index set. The contribution
-- of b to the L¹ estimate is exactly the integral of the constant one.
private theorem one_integral_budget
    {μ : Measure E4} [IsFiniteMeasure μ] {P b : ℕ → E4 → Quaternion ℝ}
    (hp : ∀ n, MemLp (P n) 2 μ)
    (hcmp : ∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (P n - b n) 2 μ)
    (hlim : Tendsto (fun n => (eLpNorm (P n - b n) 2 μ).toReal) atTop (𝓝 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n, (∫ z, ‖P n z‖ ∂μ) ≤ A := by
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  have hbound (n : ℕ) : (eLpNorm (P n - b n) 2 μ).toReal ≤ C :=
    hC (Set.mem_range_self n)
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg.trans (hbound 0)
  let F := (μ univ ^ (1 / 2 : ℝ)).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hvol : 0 ≤ ∫ _ : E4, (1 : ℝ) ∂μ :=
    integral_nonneg fun _ => zero_le_one
  refine ⟨C * F + (∫ _ : E4, (1 : ℝ) ∂μ), add_nonneg (mul_nonneg hC0 hF) hvol, ?_⟩
  intro n
  obtain ⟨hunit, herr⟩ := hcmp n
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hpi := ((hp n).integrable htwo).norm
  have hei := (herr.integrable htwo).norm
  have hone : Integrable (fun _ : E4 => (1 : ℝ)) μ := integrable_const _
  have hpoint : (fun z => ‖P n z‖) ≤ᵐ[μ] (fun z => ‖(P n - b n) z‖ + 1) := by
    filter_upwards [hunit] with z hz
    change ‖P n z‖ ≤ ‖P n z - b n z‖ + 1
    calc
      ‖P n z‖ = ‖P n z - b n z + b n z‖ := by rw [sub_add_cancel]
      _ ≤ ‖P n z - b n z‖ + ‖b n z‖ := norm_add_le _ _
      _ = _ := by rw [hz]
  calc
    (∫ z, ‖P n z‖ ∂μ) ≤ ∫ z, ‖(P n - b n) z‖ + 1 ∂μ :=
      integral_mono_ae hpi (hei.add hone) hpoint
    _ = (∫ z, ‖(P n - b n) z‖ ∂μ) + (∫ _ : E4, (1 : ℝ) ∂μ) :=
      integral_add hei hone
    _ ≤ C * F + (∫ _ : E4, (1 : ℝ) ∂μ) :=
      add_le_add ((error_integral herr).trans (mul_le_mul_of_nonneg_right (hbound n) hF)) le_rfl

-- The residual extends continuously to U. Obtain its L² membership there,
-- and then restrict, so no measurability of the deleted set is needed here.
private theorem residual_on_subset
    {U O : Set E4} (hU : IsOpen U) (hUB : U ⊆ Ball) (hOU : O ⊆ U)
    {T : E4 → Quaternion ℝ} {L : ℝ}
    (hc : ContinuousOn T U) (hb : ∀ z ∈ U, ‖T z‖ ≤ L) :
    MemLp T 2 (volume.restrict O) ∧ (∀ᵐ z ∂volume.restrict O, ‖T z‖ ≤ L) := by
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hUB).trans_lt measure_ball_lt_top⟩
  have hbound : ∀ᵐ z ∂volume.restrict U, ‖T z‖ ≤ L := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hb z hz
  have ht : MemLp T 2 (volume.restrict U) :=
    MemLp.of_bound (hc.aestronglyMeasurable hU.measurableSet) L hbound
  have hm : (volume : Measure E4).restrict O ≤ volume.restrict U :=
    Measure.restrict_mono hOU le_rfl
  exact ⟨ht.mono_measure hm, hbound.filter_mono (ae_mono hm)⟩

-- Work at one index. Keep the equality of measures alongside the representative
-- so the later restrictions apply also to the original off-axis comparison.
private theorem recover_one
    (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (U : Set E4) (hU : IsOpen U) (hUB : U ⊆ Ball)
    (x : E4) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L) (hs : 256 * r * L ≤ 1)
    (hclosed : Metric.closedBall x (4 * r) ⊆ U)
    (B C T : Fin 4 → E4 → Quaternion ℝ) (W : E4 → Quaternion ℝ)
    (hc : ∀ i, ContinuousOn (B i) U ∧ ContinuousOn (C i) U ∧ ContinuousOn (T i) U)
    (hb : ∀ i z, z ∈ U → (B i z).re = 0 ∧ (C i z).re = 0 ∧
      ‖B i z‖ ≤ L ∧ ‖C i z‖ ≤ L ∧ ‖T i z‖ ≤ L) :
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    let O := U \ Z
    let ν := (volume : Measure E4).restrict O
    let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
      fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
    let D := fun i φ z => d i φ z + B i z * φ z - φ z * C i z
    MemLp W 2 ν →
    (∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ i, (∫ z, ⟪T i z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W z, D i φ z⟫_ℝ ∂ν) = 0) →
    let V := Metric.ball x (2 * r)
    ν = volume.restrict U ∧
    ∃ P : E4 → Quaternion ℝ, P =ᵐ[volume.restrict V] W ∧ ContDiffOn ℝ 1 P V ∧
      ∀ i z, z ∈ V → fderiv ℝ P z (EuclideanSpace.single i (1 : ℝ)) =
        T i z - B i z * P z + P z * C i z := by
  intro Z O ν d D hw htest V
  have hOU : O ⊆ U := fun _ hz => hz.1
  have hT (i : Fin 4) : MemLp (T i) 2 ν ∧ (∀ᵐ z ∂ν, ‖T i z‖ ≤ L) :=
    residual_on_subset hU hUB hOU (hc i).2.2 (fun z hz => (hb i z hz).2.2.2.2)
  have hcoef (i : Fin 4) (z : E4) (hz : z ∈ O) :
      (B i z).re = 0 ∧ (C i z).re = 0 ∧ ‖B i z‖ ≤ L ∧ ‖C i z‖ ≤ L := by
    obtain ⟨h1, h2, h3, h4, _⟩ := hb i z (hOU hz)
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨he, hW, hg⟩ :=
    all_four_moved_quaternion_rows_cross_the_physical_axis_at_once
      split U hU hUB B C T W L hL
      (fun i => ⟨(hc i).1.mono hOU, (hc i).2.1.mono hOU⟩)
      hcoef hw (fun i => (hT i).1) (fun i => (hT i).2) htest
  have hVU : V ⊆ U :=
    (Metric.ball_subset_ball (by linarith only [hr] : 2 * r ≤ 4 * r)).trans
      (Metric.ball_subset_closedBall.trans hclosed)
  have hscale : 64 * (2 * r) * (2 * L) ≤ 1 := by linarith only [hs]
  have hbig : Metric.closedBall x (2 * (2 * r)) ⊆ U := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    exact hclosed
  obtain ⟨P, heP, hreg, hd, _⟩ :=
    a_continuous_covariant_right_hand_side_recovers_the_physical_first_equation
      U hU hUB x (2 * r) (2 * L) (by positivity) (by positivity) hscale hbig
      W B C T T hW (fun i => ⟨(hg i).1, (hg i).2.1⟩) (fun i => (hg i).2.2)
      (fun i => ⟨(hc i).1.mono hVU, (hc i).2.1.mono hVU, (hc i).2.2.mono hVU⟩)
      (fun _ => EventuallyEq.rfl)
  exact ⟨he, P, heP, hreg, hd⟩

-- This bound is pointwise, including on the axis and the boundary of K.
private theorem classical_bound
    (B C T p : Quaternion ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hb : ‖B‖ ≤ L) (hc : ‖C‖ ≤ L) (ht : ‖T‖ ≤ L) :
    ‖T - B * p + p * C‖ ≤ (2 * L) * (1 + ‖p‖) := by
  have hl := (norm_mul_le B p).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg p))
  have hr := (norm_mul_le p C).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg p))
  calc
    ‖T - B * p + p * C‖ ≤ ‖T - B * p‖ + ‖p * C‖ := norm_add_le _ _
    _ ≤ (‖T‖ + ‖B * p‖) + ‖p * C‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (L + L * ‖p‖) + ‖p‖ * L := add_le_add (add_le_add ht hl) hr
    _ ≤ (2 * L) * (1 + ‖p‖) := by linarith only [hL]

/-- A single sequence of classical representatives supplies both the uniform
closed-ball budget and the original vanishing error on the smaller open ball. -/
theorem the_off_axis_test_and_the_unit_comparison_give_the_same_interior_budget :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let Z := {x : E4 | (WithLp.ofLp (split x)).2 = 0}
  ∀ (U : Set E4), IsOpen U → U ⊆ Ball →
    ∀ (x : E4) (r L : ℝ), 0 < r → 0 ≤ L → 256 * r * L ≤ 1 →
      Metric.closedBall x (4 * r) ⊆ U →
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W b : ℕ → E4 → Quaternion ℝ),
        (∀ n i, ContinuousOn (B i n) U ∧ ContinuousOn (C i n) U ∧ ContinuousOn (T i n) U) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0 ∧
          ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L) →
        (∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν) →
        Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        let V := Metric.ball x (2 * r)
        let K := Metric.closedBall x r
        let μ := (volume : Measure E4).restrict (Metric.ball x r)
        ∃ P : ℕ → E4 → Quaternion ℝ,
          (∀ n, P n =ᵐ[volume.restrict V] W n ∧ ContDiffOn ℝ 1 (P n) V ∧
            ∀ i z, z ∈ V → fderiv ℝ (P n) z (EuclideanSpace.single i (1 : ℝ)) =
              T i n z - B i n z * P n z + P n z * C i n z) ∧
          (∃ A : ℝ, 0 ≤ A ∧ ∀ n, (∫ z in K, ‖P n z‖) ≤ A) ∧
          (∀ n i, ∀ z ∈ K, ‖fderiv ℝ (P n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤
            (2 * L) * (1 + ‖P n z‖)) ∧
          (∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (P n - b n) 2 μ) ∧
          Tendsto (fun n => (eLpNorm (P n - b n) 2 μ).toReal) atTop (𝓝 0) := by
  intro split Z U hU hUB x r L hr hL hs hclosed O ν B C T W b hc hb hw hlim d D htest V K μ
  have hrec (n : ℕ) :
      ν = volume.restrict U ∧
      ∃ P : E4 → Quaternion ℝ, P =ᵐ[volume.restrict V] W n ∧ ContDiffOn ℝ 1 P V ∧
        ∀ i z, z ∈ V → fderiv ℝ P z (EuclideanSpace.single i (1 : ℝ)) =
          T i n z - B i n z * P z + P z * C i n z :=
    recover_one split U hU hUB x r L hr hL hs hclosed
      (fun i => B i n) (fun i => C i n) (fun i => T i n) (W n)
      (hc n) (hb n) (hw n).1 (htest n)
  have heq : ν = volume.restrict U := (hrec 0).1
  choose P hP using fun n => (hrec n).2
  have hKV : K ⊆ V := Metric.closedBall_subset_ball (by linarith only [hr])
  have hKU : K ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith only [hr] : r ≤ 4 * r)).trans hclosed
  let κ := (volume : Measure E4).restrict K
  have hκ : κ ≤ ν := by
    rw [heq]
    exact Measure.restrict_mono hKU le_rfl
  have hμ : μ ≤ κ := Measure.restrict_mono Metric.ball_subset_closedBall le_rfl
  have he (n : ℕ) : P n =ᵐ[κ] W n :=
    (hP n).1.filter_mono (ae_mono (Measure.restrict_mono hKV le_rfl))
  obtain ⟨hpK, hunitK, hlimK⟩ := restrict_comparison hκ he hw hlim
  obtain ⟨_, hunit, hconv⟩ :=
    restrict_comparison (hμ.trans hκ) (P := P)
      (fun n => (he n).filter_mono (ae_mono hμ)) hw hlim
  refine ⟨P, hP, ?_, ?_, hunit, hconv⟩
  · let _ : IsFiniteMeasure κ :=
      ⟨by
        change volume.restrict K univ < (⊤ : ℝ≥0∞)
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (hKU.trans hUB)).trans_lt measure_ball_lt_top⟩
    exact one_integral_budget hpK hunitK hlimK
  · intro n i z hz
    rw [(hP n).2.2 i z (hKV hz)]
    obtain ⟨_, _, hB, hC, hT⟩ := hb n i z (hKU hz)
    exact classical_bound _ _ _ _ hL hB hC hT

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let Z := {x : E4 | (WithLp.ofLp (split x)).2 = 0}
  ∀ (U : Set E4), IsOpen U → U ⊆ Ball →
    ∀ (x : E4) (r L : ℝ), 0 < r → 0 ≤ L → 256 * r * L ≤ 1 →
      Metric.closedBall x (4 * r) ⊆ U →
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W b : ℕ → E4 → Quaternion ℝ),
        (∀ n i, ContinuousOn (B i n) U ∧ ContinuousOn (C i n) U ∧ ContinuousOn (T i n) U) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0 ∧
          ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L) →
        (∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν) →
        Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        let V := Metric.ball x (2 * r)
        let K := Metric.closedBall x r
        let μ := (volume : Measure E4).restrict (Metric.ball x r)
        ∃ P : ℕ → E4 → Quaternion ℝ,
          (∀ n, P n =ᵐ[volume.restrict V] W n ∧ ContDiffOn ℝ 1 (P n) V ∧
            ∀ i z, z ∈ V → fderiv ℝ (P n) z (EuclideanSpace.single i (1 : ℝ)) =
              T i n z - B i n z * P n z + P n z * C i n z) ∧
          (∃ A : ℝ, 0 ≤ A ∧ ∀ n, (∫ z in K, ‖P n z‖) ≤ A) ∧
          (∀ n i, ∀ z ∈ K, ‖fderiv ℝ (P n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤
            (2 * L) * (1 + ‖P n z‖)) ∧
          (∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (P n - b n) 2 μ) ∧
          Tendsto (fun n => (eLpNorm (P n - b n) 2 μ).toReal) atTop (𝓝 0) := the_off_axis_test_and_the_unit_comparison_give_the_same_interior_budget

end KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisTestAndTheUnitComparisonGiveTheSameInteriorBudget

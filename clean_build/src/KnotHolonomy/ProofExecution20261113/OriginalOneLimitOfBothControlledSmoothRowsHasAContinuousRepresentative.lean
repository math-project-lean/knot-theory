import KnotHolonomy.ProofExecution20261113.OriginalOneLocalSquareBudgetBoundsBothActualSmoothRows
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLimitOfBothControlledSmoothRowsHasAContinuousRepresentative

open OriginalOneLocalSquareBudgetBoundsBothActualSmoothRows
  (one_local_square_budget_bounds_both_actual_smooth_rows)

private lemma nearby_point
    {O : Set E4} {P : E4 → Prop} {z : E4}
    (hO : IsOpen O) (hz : z ∈ O)
    (hae : ∀ᵐ y ∂volume.restrict O, P y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ O, dist y z < δ ∧ P y := by
  let U := O ∩ Metric.ball z δ
  have hopen : IsOpen U := hO.inter Metric.isOpen_ball
  have hne : U.Nonempty := ⟨z, hz, Metric.mem_ball_self hδ⟩
  have hpos : 0 < volume U := hopen.measure_pos volume hne
  have hsub : U ⊆ O := inter_subset_left
  obtain ⟨y, hy, hpy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hpos.ne' (ae_restrict_of_ae_restrict_of_subset hsub hae)
  exact ⟨y, hy.1, Metric.mem_ball.mp hy.2, hpy⟩

private lemma cauchy_at_every_point
    {O : Set E4} {C : ℝ} {w : ℕ → E4 → Quat} {f : E4 → Quat}
    (hO : IsOpen O) (hC : 0 ≤ C)
    (hlip : ∀ n, ∀ y ∈ O, ∀ z ∈ O, dist (w n y) (w n z) ≤ C * dist y z)
    (hae : ∀ᵐ y ∂volume.restrict O, Tendsto (fun n => w n y) atTop (𝓝 (f y))) :
    ∀ z ∈ O, CauchySeq (fun n => w n z) := by
  intro z hz
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  have hden : 0 < 4 * (C + 1) := by positivity
  obtain ⟨y, hy, hclose, hconv⟩ :=
    nearby_point hO hz hae (div_pos hε hden)
  have hsmall : C * dist y z ≤ ε / 4 := by
    have hmul := (lt_div_iff₀ hden).mp hclose
    linarith only [hmul, show 0 ≤ dist y z from dist_nonneg]
  have hmove (n : ℕ) : dist (w n y) (w n z) ≤ ε / 4 :=
    (hlip n y hy z hz).trans hsmall
  obtain ⟨N, hN⟩ :=
    Metric.cauchySeq_iff.mp hconv.cauchySeq (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hleft : dist (w m z) (w m y) ≤ ε / 4 := by
    rw [dist_comm]
    exact hmove m
  calc
    dist (w m z) (w n z)
        ≤ dist (w m z) (w m y) + dist (w m y) (w n y) + dist (w n y) (w n z) :=
      dist_triangle4 _ _ _ _
    _ < ε := by linarith only [hleft, hN m hm n hn, hmove n]

private lemma continuous_limit
    {O : Set E4} {C : ℝ} {w : ℕ → E4 → Quat} {f : E4 → Quat}
    (hO : IsOpen O) (hC : 0 ≤ C)
    (hbound : ∀ n, ∀ z ∈ O, ‖w n z‖ ≤ C)
    (hlip : ∀ n, ∀ y ∈ O, ∀ z ∈ O, dist (w n y) (w n z) ≤ C * dist y z)
    (hae : ∀ᵐ y ∂volume.restrict O, Tendsto (fun n => w n y) atTop (𝓝 (f y))) :
    ∃ g : E4 → Quat, ContinuousOn g O ∧ g =ᵐ[volume.restrict O] f ∧
      (∀ z ∈ O, ‖g z‖ ≤ C) ∧
      ∀ y ∈ O, ∀ z ∈ O, dist (g y) (g z) ≤ C * dist y z := by
  let g : E4 → Quat := fun z => limUnder atTop (fun n => w n z)
  have hlim (z : E4) (hz : z ∈ O) :
      Tendsto (fun n => w n z) atTop (𝓝 (g z)) :=
    (cauchy_at_every_point hO hC hlip hae z hz).tendsto_limUnder
  have hdist : ∀ y ∈ O, ∀ z ∈ O, dist (g y) (g z) ≤ C * dist y z := by
    intro y hy z hz
    exact le_of_tendsto ((hlim y hy).dist (hlim z hz))
      (Eventually.of_forall fun n => hlip n y hy z hz)
  have hg : LipschitzOnWith ⟨C, hC⟩ g O :=
    lipschitzOnWith_iff_dist_le_mul.mpr hdist
  refine ⟨g, hg.continuousOn, ?_, ?_, hdist⟩
  · filter_upwards [hae, ae_restrict_mem hO.measurableSet] with z hconv hz
    exact tendsto_nhds_unique (hlim z hz) hconv
  · intro z hz
    exact le_of_tendsto (hlim z hz).norm
      (Eventually.of_forall fun n => hbound n z hz)

theorem one_limit_of_both_controlled_smooth_rows_has_a_continuous_representative :
  ∀ (x : E4) (r L A : ℝ),
    0 < r → 0 ≤ L → 0 ≤ A → 16 * r * L ≤ 1 →
    let K := Metric.closedBall x r
    let O := Metric.ball x r
    ∀ (h : ℕ → E4 → ℝ) (v : ℕ → E4 → Quat),
      (∀ n, ContDiff ℝ ∞ (h n) ∧ HasCompactSupport (h n) ∧ ContDiff ℝ ∞ (v n) ∧
        (∫ z, ‖h n z‖) ≤ A ∧
        ∀ z ∈ K, 0 ≤ h n z ∧ ‖v n z‖ ≤ 1 + h n z ∧ ∀ i : Fin 4,
          ‖fderiv ℝ (h n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h n z) ∧
          ‖fderiv ℝ (v n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h n z)) →
      ∀ f : E4 → Quat, MemLp f 2 (volume.restrict O) →
        Tendsto (fun n => eLpNorm (fun z => v n z - f z) 2 (volume.restrict O))
          atTop (𝓝 0) →
        ∃ g : E4 → Quat, ContinuousOn g O ∧ g =ᵐ[volume.restrict O] f ∧
          ∃ C : ℝ, 0 ≤ C ∧ (∀ z ∈ O, ‖g z‖ ≤ C) ∧
            ∀ y ∈ O, ∀ z ∈ O, dist (g y) (g z) ≤ C * dist y z := by
  intro x r L A hr hL hA hsmall K O h v hrows f _hf hconv
  obtain ⟨C, hC, hcontrol⟩ :=
    one_local_square_budget_bounds_both_actual_smooth_rows x r L A hr hL hA hsmall
  have hsub : O ⊆ K := Metric.ball_subset_closedBall
  have hest (n : ℕ) :
      (∀ z ∈ K, h n z ≤ C ∧ ‖v n z‖ ≤ C ∧ ‖fderiv ℝ (v n) z‖ ≤ C) ∧
      ∀ y ∈ K, ∀ z ∈ K, dist (v n y) (v n z) ≤ C * dist y z := by
    obtain ⟨hh, hc, hv, hbudget, hpoint⟩ := hrows n
    exact hcontrol (h n) (v n) hh hc hv hbudget hpoint
  have hmeasure : TendstoInMeasure (volume.restrict O) v atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hconv
  obtain ⟨s, _, hae⟩ := hmeasure.exists_seq_tendsto_ae
  let w := fun n => v (s n)
  have hbound : ∀ n, ∀ z ∈ O, ‖w n z‖ ≤ C :=
    fun n z hz => ((hest (s n)).1 z (hsub hz)).2.1
  have hlip : ∀ n, ∀ y ∈ O, ∀ z ∈ O, dist (w n y) (w n z) ≤ C * dist y z :=
    fun n y hy z hz => (hest (s n)).2 y (hsub hy) z (hsub hz)
  have hO : IsOpen O := Metric.isOpen_ball
  obtain ⟨g, hg, hgf, hb, hd⟩ := continuous_limit (f := f) hO hC hbound hlip hae
  exact ⟨g, hg, hgf, C, hC, hb, hd⟩

private theorem checkedExpected :
  ∀ (x : E4) (r L A : ℝ),
    0 < r → 0 ≤ L → 0 ≤ A → 16 * r * L ≤ 1 →
    let K := Metric.closedBall x r
    let O := Metric.ball x r
    ∀ (h : ℕ → E4 → ℝ) (v : ℕ → E4 → Quat),
      (∀ n, ContDiff ℝ ∞ (h n) ∧ HasCompactSupport (h n) ∧ ContDiff ℝ ∞ (v n) ∧
        (∫ z, ‖h n z‖) ≤ A ∧
        ∀ z ∈ K, 0 ≤ h n z ∧ ‖v n z‖ ≤ 1 + h n z ∧ ∀ i : Fin 4,
          ‖fderiv ℝ (h n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h n z) ∧
          ‖fderiv ℝ (v n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h n z)) →
      ∀ f : E4 → Quat, MemLp f 2 (volume.restrict O) →
        Tendsto (fun n => eLpNorm (fun z => v n z - f z) 2 (volume.restrict O))
          atTop (𝓝 0) →
        ∃ g : E4 → Quat, ContinuousOn g O ∧ g =ᵐ[volume.restrict O] f ∧
          ∃ C : ℝ, 0 ≤ C ∧ (∀ z ∈ O, ‖g z‖ ≤ C) ∧
            ∀ y ∈ O, ∀ z ∈ O, dist (g y) (g z) ≤ C * dist y z := one_limit_of_both_controlled_smooth_rows_has_a_continuous_representative

end KnotHolonomy.ProofExecution20261113.OriginalOneLimitOfBothControlledSmoothRowsHasAContinuousRepresentative

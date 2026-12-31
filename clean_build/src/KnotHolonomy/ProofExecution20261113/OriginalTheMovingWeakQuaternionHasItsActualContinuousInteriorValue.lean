import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation
import KnotHolonomy.ProofExecution20261113.OriginalTheSquareOfOneWeakQuaternionHasItsActualLocalDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePositiveSquareControlsBothActualFirstRows
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalKernelGivesBothSmoothRowsOnOneInteriorBall
import KnotHolonomy.ProofExecution20261113.OriginalOneLimitOfBothControlledSmoothRowsHasAContinuousRepresentative

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation (weakSixDirection)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)
open private direction_zero_on_open_of_eq_const from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
open private memLp_supported_smul_two from
  KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation
open private cut_first_row from
  KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation
open OriginalTheSquareOfOneWeakQuaternionHasItsActualLocalDerivative
  (the_square_of_one_weak_quaternion_has_its_actual_local_derivative)
open OriginalTheSamePositiveSquareControlsBothActualFirstRows
  (the_same_positive_square_controls_both_actual_first_rows)
open OriginalThePhysicalKernelGivesBothSmoothRowsOnOneInteriorBall
  (the_physical_kernel_gives_both_smooth_rows_on_one_interior_ball)
open OriginalOneLimitOfBothControlledSmoothRowsHasAContinuousRepresentative
  (one_limit_of_both_controlled_smooth_rows_has_a_continuous_representative)

local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMovingWeakQuaternionHasItsActualContinuousInteriorValue

-- The cutoff is constant on an open neighbourhood of the closed ball.
-- Even at its boundary each derivative row agrees pointwise with g.
private lemma extend_rows {O : Set E4} {x : E4} {r : ℝ}
    {f : E4 → Quat} {g : Fin 4 → E4 → Quat}
    (hO : IsOpen O) (hOB : O ⊆ Ball)
    (hKO : Metric.closedBall x (2 * r) ⊆ O)
    (hf : MemLp f 2 (volume.restrict O))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) :
    ∃ (v : E4 → Quat) (w : Fin 4 → E4 → Quat),
      MemLp v 2 μ ∧ (∀ i, MemLp (w i) 2 μ ∧ weakSixDirection v (w i) i) ∧
      EqOn v f (Metric.closedBall x (2 * r)) ∧
      ∀ i, EqOn (w i) (g i) (Metric.closedBall x (2 * r)) := by
  obtain ⟨χ, U, hU, hKU, _, hχ, hχc, hχO, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff
      (Metric.closedBall x (2 * r)) O (isCompact_closedBall _ _) hO hKO
  let v : E4 → Quat := fun y => χ y • f y
  let w : Fin 4 → E4 → Quat := fun i y => D χ i y • f y + χ y • g i y
  have hv : MemLp v 2 μ :=
    memLp_supported_smul_two hO hχ.continuous hχc hχO hf
  have hw (i : Fin 4) : MemLp (w i) 2 μ ∧ weakSixDirection v (w i) i :=
    cut_first_row hO hOB hχ hχc hχO hf (hg i).1 (hg i).2
  refine ⟨v, w, hv, hw, ?_, ?_⟩
  · intro y hy
    simp [v, hOne y (hKU hy)]
  · intro i y hy
    have hz := direction_zero_on_open_of_eq_const hU hOne i y (hKU hy)
    simp [w, hz, hOne y (hKU hy)]

-- Only the extended fields enter the weak equations tested on Ball.
-- In particular the square on the annulus still differentiates the cutoff.
private lemma extended_square {v : E4 → Quat} {w : Fin 4 → E4 → Quat}
    (hv : MemLp v 2 μ)
    (hw : ∀ i, MemLp (w i) 2 μ ∧ weakSixDirection v (w i) i) :
    let F := fun y => ‖v y‖ ^ 2
    let G := fun i y => 2 * ⟪v y, w i y⟫_ℝ
    Integrable F μ ∧ (∀ i, Integrable (G i) μ ∧ weakSixDirection F (G i) i) ∧
      ∀ᵐ y ∂μ, 0 ≤ F y := by
  intro F G
  have hlocal (i : Fin 4) :
      MemLp (w i) 2 (volume.restrict Ball) ∧ weakSixLocalDirection Ball v (w i) i :=
    ⟨(hw i).1, (hw i).2⟩
  obtain ⟨hF, hG⟩ :=
    the_square_of_one_weak_quaternion_has_its_actual_local_derivative
      Ball Metric.isOpen_ball (Subset.refl Ball) v w hv hlocal
  exact ⟨hF, hG, Eventually.of_forall fun y => sq_nonneg ‖v y‖⟩

-- Apply the growth hypothesis on O before restricting the common full
-- measure set. It need not hold where the derivative of χ contributes.
private lemma interior_growth {O : Set E4} {x : E4} {r L : ℝ}
    {f v : E4 → Quat} {g w : Fin 4 → E4 → Quat}
    (hO : IsOpen O) (hOB : O ⊆ Ball)
    (hKO : Metric.closedBall x (2 * r) ⊆ O)
    (hf : MemLp f 2 (volume.restrict O))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i)
    (hL : 0 ≤ L)
    (hbound : ∀ i, ∀ᵐ y ∂volume.restrict O, ‖g i y‖ ≤ L * (1 + ‖f y‖))
    (hvf : EqOn v f (Metric.closedBall x (2 * r)))
    (hwg : ∀ i, EqOn (w i) (g i) (Metric.closedBall x (2 * r))) :
    ∀ᵐ y ∂volume.restrict (Metric.ball x (2 * r)),
      ‖v y‖ ≤ 1 + ‖v y‖ ^ 2 ∧
        ∀ i, ‖w i y‖ ≤ 4 * L * (1 + ‖v y‖ ^ 2) ∧
          ‖2 * ⟪v y, w i y⟫_ℝ‖ ≤ 4 * L * (1 + ‖v y‖ ^ 2) := by
  obtain ⟨_, _, hboth⟩ :=
    the_same_positive_square_controls_both_actual_first_rows O hO hOB f g hf hg L hL hbound
  have hsub : Metric.ball x (2 * r) ⊆ O :=
    Metric.ball_subset_closedBall.trans hKO
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hboth,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hym
  have hyK : y ∈ Metric.closedBall x (2 * r) := Metric.ball_subset_closedBall hym
  rw [hvf hyK]
  refine ⟨hy.2.1, fun i => ?_⟩
  rw [hwg i hyK]
  exact hy.2.2 i

-- Restriction of the error uses the original representative as target.
-- The values of f outside O play no part in either eLpNorm.
private lemma restrict_error {x : E4} {r : ℝ} {v f : E4 → Quat}
    {u : ℕ → E4 → Quat} (hsub : Metric.ball x r ⊆ Ball)
    (heq : EqOn v f (Metric.ball x r))
    (ht : Tendsto (fun n => eLpNorm (fun z => u n z - v z) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => u n z - f z) 2
      (volume.restrict (Metric.ball x r))) atTop (𝓝 0) := by
  have hm : (volume : Measure E4).restrict (Metric.ball x r) ≤ μ :=
    Measure.restrict_mono hsub le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => ?_)
  calc
    eLpNorm (fun z => u n z - f z) 2 (volume.restrict (Metric.ball x r)) =
        eLpNorm (fun z => u n z - v z) 2 (volume.restrict (Metric.ball x r)) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      rw [heq hz]
    _ ≤ _ := eLpNorm_mono_measure _ hm

theorem the_moving_weak_quaternion_has_its_actual_continuous_interior_value :
∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (x : E4) (r L : ℝ), 0 < r → 0 ≤ L → 64 * r * L ≤ 1 →
    Metric.closedBall x (2 * r) ⊆ O →
    ∀ (f : E4 → Quaternion ℝ) (g : Fin 4 → E4 → Quaternion ℝ),
      MemLp f 2 (volume.restrict O) →
      (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
      (∀ i, ∀ᵐ z ∂volume.restrict O, ‖g i z‖ ≤ L * (1 + ‖f z‖)) →
      ∃ W : E4 → Quaternion ℝ, ContinuousOn W (Metric.ball x r) ∧
        W =ᵐ[volume.restrict (Metric.ball x r)] f ∧
        ∃ C : ℝ, 0 ≤ C ∧ (∀ z ∈ Metric.ball x r, ‖W z‖ ≤ C) ∧
          ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, dist (W y) (W z) ≤ C * dist y z := by
  intro O hO hOB x r L hr hL hsmall hKO f g hf hg hbound
  have hK : Metric.ball x r ⊆ Metric.closedBall x (2 * r) :=
    (Metric.ball_subset_ball (by linarith : r ≤ 2 * r)).trans Metric.ball_subset_closedBall
  have hUO := hK.trans hKO
  have hfu : MemLp f 2 (volume.restrict (Metric.ball x r)) :=
    hf.mono_measure (Measure.restrict_mono hUO le_rfl)
  obtain ⟨v, w, hv, hw, hvf, hwg⟩ := extend_rows hO hOB hKO hf hg
  let F := fun y => ‖v y‖ ^ 2
  let G := fun i y => 2 * ⟪v y, w i y⟫_ℝ
  obtain ⟨hF, hG, hpos⟩ := extended_square hv hw
  have hlocal := interior_growth hO hOB hKO hf hg hL hbound hvf hwg
  have hL' : 0 ≤ 4 * L := mul_nonneg (by norm_num) hL
  have hsmall' : 16 * r * (4 * L) ≤ 1 := by
    calc
      16 * r * (4 * L) = 64 * r * L := by ring
      _ ≤ 1 := hsmall
  obtain ⟨A, hA, h, u, hrows, ht⟩ :=
    the_physical_kernel_gives_both_smooth_rows_on_one_interior_ball
      x r hr (hKO.trans hOB) (4 * L) hL' F G v w hF hG hv hw hpos hlocal
  have heq : EqOn v f (Metric.ball x r) := fun _ hz => hvf (hK hz)
  have hconv := restrict_error (hUO.trans hOB) heq ht
  exact one_limit_of_both_controlled_smooth_rows_has_a_continuous_representative
    x r (4 * L) A hr hL' hA hsmall' h u hrows f hfu hconv

private theorem checkedExpected :
  ∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (x : E4) (r L : ℝ), 0 < r → 0 ≤ L → 64 * r * L ≤ 1 →
    Metric.closedBall x (2 * r) ⊆ O →
    ∀ (f : E4 → Quaternion ℝ) (g : Fin 4 → E4 → Quaternion ℝ),
      MemLp f 2 (volume.restrict O) →
      (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
      (∀ i, ∀ᵐ z ∂volume.restrict O, ‖g i z‖ ≤ L * (1 + ‖f z‖)) →
      ∃ W : E4 → Quaternion ℝ, ContinuousOn W (Metric.ball x r) ∧
        W =ᵐ[volume.restrict (Metric.ball x r)] f ∧
        ∃ C : ℝ, 0 ≤ C ∧ (∀ z ∈ Metric.ball x r, ‖W z‖ ≤ C) ∧
          ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, dist (W y) (W z) ≤ C * dist y z := the_moving_weak_quaternion_has_its_actual_continuous_interior_value

end KnotHolonomy.ProofExecution20261113.OriginalTheMovingWeakQuaternionHasItsActualContinuousInteriorValue

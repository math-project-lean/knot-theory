import KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal Convolution
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation (weakSixDirection)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

open private dilRadius tendsto_dilRadius from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
open private mollifyBall mollifyBall_scaled_uniform directional_smooth
  continuous_memLp_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
open private smooth_direction compact_direction support_direction_subset
  continuous_supported_smul direction_zero_on_open_of_eq_const from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
open private memLp_supported_smul_two weak_supported_product_two
  mollifyBall_derivative_two mollifyBall_scaled_tendsto_two from
  KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation

local instance {E : Type} [TopologicalSpace E] : SecondCountableTopologyEither E4 E :=
  secondCountableTopologyEither_of_left E4 E

local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The product rule needs f in L² only on the open set carrying the cutoff.
-- Use boundedness on its compact closure, without any control near ∂V.
omit [NormedSpace ℝ E] in
private lemma local_square_integrability {O : Set E4} {f : E4 → E}
    (hO : IsOpen O) (hOB : O ⊆ Ball) (hc : IsCompact (closure O))
    (hf : ContinuousOn f (closure O)) :
    MemLp f 2 (volume.restrict O) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict O) :=
    ⟨(Measure.restrict_mono hOB le_rfl Set.univ).trans_lt (measure_lt_top μ _)⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  have hfo : ContinuousOn f O := hf.mono subset_closure
  refine MemLp.of_bound (hfo.aestronglyMeasurable hO.measurableSet) C ?_
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  exact hC x (subset_closure hx)

variable [CompleteSpace E]

-- Both terms are extended by the same pointwise formulas on the ball.
-- The derivative of the cutoff also vanishes off O.
private lemma cut_first_row {O : Set E4} {f g : E4 → E} {i : Fin 4}
    {χ : E4 → ℝ} (hO : IsOpen O) (hOB : O ⊆ Ball)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hf : MemLp f 2 (volume.restrict O))
    (hg : MemLp g 2 (volume.restrict O))
    (hw : weakSixLocalDirection O f g i) :
    MemLp (fun x => D χ i x • f x + χ x • g x) 2 μ ∧
    weakSixDirection (fun x => χ x • f x)
      (fun x => D χ i x • f x + χ x • g x) i := by
  have hleft := memLp_supported_smul_two hO (smooth_direction hχ i).continuous
    (compact_direction hχc i) ((support_direction_subset χ i).trans hχO) hf
  have hright := memLp_supported_smul_two hO hχ.continuous hχc hχO hg
  exact ⟨hleft.add hright,
    weak_supported_product_two hOB hχ hχc hχO hf hg hw⟩

-- Keep pointwise agreement on K as well as weak differentiation on Ball.
-- In particular no change to the given representatives g i on K is needed.
private lemma extend_to_ball {O K : Set E4} {f : E4 → E} {g : Fin 4 → E4 → E}
    (hO : IsOpen O) (hOB : O ⊆ Ball) (hc : IsCompact (closure O))
    (hK : IsCompact K) (hKO : K ⊆ O) (hf : ContinuousOn f (closure O))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) :
    ∃ (v : E4 → E) (w : Fin 4 → E4 → E),
      Continuous v ∧ EqOn v f K ∧
      (∀ i, MemLp (w i) 2 μ ∧ weakSixDirection v (w i) i) ∧
      ∀ i, EqOn (w i) (g i) K := by
  obtain ⟨χ, U, hU, hKU, _, hχ, hχc, hχO, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  let v : E4 → E := fun x => χ x • f x
  let w : Fin 4 → E4 → E := fun i x => D χ i x • f x + χ x • g i x
  have hf₂ := local_square_integrability hO hOB hc hf
  have hv : Continuous v :=
    continuous_supported_smul hO hχ.continuous hχO (hf.mono subset_closure)
  refine ⟨v, w, hv, ?_, ?_, ?_⟩
  · intro x hx
    simp [v, hOne x (hKU hx)]
  · intro i
    exact cut_first_row hO hOB hχ hχc hχO hf₂ (hg i).1 (hg i).2
  · intro i x hx
    have hz := direction_zero_on_open_of_eq_const hU hOne i x (hKU hx)
    simp [w, hz, hOne x (hKU hx)]

-- The zeroth row is continuous on the entire ball after cutoff, hence
-- belongs to L⁶ there. Only this row uses the uniform convergence lemma.
private lemma uniform_on_compact {K : Set E4} {v f : E4 → E}
    (hK : IsCompact K) (hKB : K ⊆ Ball) (hv : Continuous v)
    (hv₆ : MemLp v 6 μ) (heq : EqOn v f K) :
    TendstoUniformlyOn (mollifyBall v) f atTop K := by
  have hlim := mollifyBall_scaled_uniform v hv₆ hv.continuousOn
    (fun _ => 1) tendsto_const_nhds (fun _ => ⟨zero_le_one, le_rfl⟩) hK hKB
  have h : TendstoUniformlyOn (mollifyBall v) v atTop K := by
    simpa only [one_smul] using hlim.1
  exact h.congr_right heq

-- For each n the classical derivative is continuous and the original
-- weak row is L² on O. This also handles all initial terms of the sequence.
omit [CompleteSpace E] in
private lemma error_memLp {K O : Set E4} {u g : E4 → E}
    (hKO : K ⊆ O) (hOB : O ⊆ Ball) (hu : ContDiff ℝ ∞ u)
    (i : Fin 4) (hg : MemLp g 2 (volume.restrict O)) :
    MemLp (fun x => D u i x - g x) 2 (volume.restrict K) := by
  have hd : Continuous (D u i) := (directional_smooth hu i).continuous
  have hd₂ : MemLp (D u i) 2 μ :=
    (continuous_memLp_restrict (D u i) hd).mono_exponent (by norm_num)
  have hm : (volume : Measure E4).restrict K ≤ μ :=
    Measure.restrict_mono (hKO.trans hOB) le_rfl
  exact (hd₂.mono_measure hm).sub (hg.mono_measure (Measure.restrict_mono hKO le_rfl))

-- The dilation factor belongs to the differentiated mollification.
-- Restrict its global L² error only after identifying both rows on K.
private lemma error_tends_to_zero {K : Set E4} {w g : E4 → E}
    (hK : IsCompact K) (hKB : K ⊆ Ball) (hw : MemLp w 2 μ)
    (heq : EqOn w g K) (F : ℕ → E4 → E) (i : Fin 4)
    (hd : ∀ n x, x ∈ Ball → D (F n) i x = dilRadius n • mollifyBall w n x) :
    Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g x) 2 (volume.restrict K))
      atTop (𝓝 0) := by
  have hle : (volume : Measure E4).restrict K ≤ μ :=
    Measure.restrict_mono hKB le_rfl
  have hlim := mollifyBall_scaled_tendsto_two w hw dilRadius tendsto_dilRadius
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun n => ?_)
  calc
    eLpNorm (fun x => D (F n) i x - g x) 2 (volume.restrict K) =
        eLpNorm (fun x => dilRadius n • mollifyBall w n x - w x) 2 (volume.restrict K) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [hd n x (hKB hx), heq hx]
    _ ≤ _ := eLpNorm_mono_measure _ hle

theorem only_the_first_weak_rows_supply_one_uniform_interior_curvature_approximation :
∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (V : Set E4), IsOpen V → V ⊆ Ball →
  ∀ (f : E4 → E) (g : Fin 4 → E4 → E), ContinuousOn f V →
    (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
      ∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
    ∀ K : Set E4, IsCompact K → K ⊆ V →
      ∃ F : ℕ → E4 → E,
        (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
        TendstoUniformlyOn F f atTop K ∧
        ∀ i, (∀ n, MemLp (fun x => D (F n) i x - g i x) 2 (volume.restrict K)) ∧
          Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g i x) 2
            (volume.restrict K)) atTop (𝓝 0) := by
  intro E _ _ _ V hV hVB f g hf hg K hK hKV
  obtain ⟨O, hO, hKO, hOV, hc⟩ :=
    exists_open_between_and_isCompact_closure hK hV hKV
  have hOB : O ⊆ Ball := subset_closure.trans (hOV.trans hVB)
  have hKB : K ⊆ Ball := hKV.trans hVB
  have hrows := hg O hO hc hOV
  obtain ⟨v, w, hv, hvK, hw, hwK⟩ :=
    extend_to_ball hO hOB hc hK hKO (hf.mono hOV) hrows
  have hv₆ := continuous_memLp_restrict v hv
  have hv₂ : MemLp v 2 μ := hv₆.mono_exponent (by norm_num)
  have hs (n : ℕ) := mollifyBall_derivative_two v w hv₂ hw n
  refine ⟨mollifyBall v, fun n => ⟨(hs n).1, (hs n).2.1⟩,
    uniform_on_compact hK hKB hv hv₆ hvK, ?_⟩
  intro i
  refine ⟨fun n => error_memLp hKO hOB (hs n).1 i (hrows i).1, ?_⟩
  exact error_tends_to_zero hK hKB (hw i).1 (hwK i) (mollifyBall v) i
    (fun n x hx => (hs n).2.2 x hx i)

private theorem checkedExpected :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (V : Set E4), IsOpen V → V ⊆ Ball →
  ∀ (f : E4 → E) (g : Fin 4 → E4 → E), ContinuousOn f V →
    (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
      ∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
    ∀ K : Set E4, IsCompact K → K ⊆ V →
      ∃ F : ℕ → E4 → E,
        (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
        TendstoUniformlyOn F f atTop K ∧
        ∀ i, (∀ n, MemLp (fun x => D (F n) i x - g i x) 2 (volume.restrict K)) ∧
          Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g i x) 2
            (volume.restrict K)) atTop (𝓝 0) := only_the_first_weak_rows_supply_one_uniform_interior_curvature_approximation

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation

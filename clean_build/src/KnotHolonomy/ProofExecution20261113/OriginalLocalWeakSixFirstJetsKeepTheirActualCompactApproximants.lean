import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixFirstJetsKeepTheirActualCompactApproximants

universe u
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)
open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation (weakSixDirection IsStrongSixApproximation)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection strongSixOnWindow)

def ExpectedActualWeakSixFirstJetHasItsSameSmoothInteriorApproximation : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E4 → E) (g : Fin 4 → E4 → E),
    MemLp f 6 μ → (∀ i, MemLp (g i) 6 μ ∧ weakSixDirection f (g i) i) →
    ∃ F : ℕ → E4 → E,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      IsStrongSixApproximation F f ∧ (∀ i, IsStrongSixApproximation (fun n => D (F n) i) (g i)) ∧
      (ContinuousOn f Ball → ∀ K : Set E4, IsCompact K → K ⊆ Ball →
        TendstoUniformlyOn F f atTop K ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K → ‖F n x‖ ≤ M ∧ ‖f x‖ ≤ M)

def ExpectedActualLocalWeakSixFirstJetHasItsSameSupportedCompactApproximation : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (O K W : Set E4) (f : E4 → E) (g : Fin 4 → E4 → E),
    let μO := (volume : Measure E4).restrict O
    IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O → MeasurableSet W → W ⊆ K →
    ContinuousOn f O → MemLp f 6 μO →
    (∀ i, MemLp (g i) 6 μO ∧ weakSixLocalDirection O f (g i) i) →
    ∃ F : ℕ → E4 → E,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      TendstoUniformlyOn F f atTop K ∧ strongSixOnWindow W F f ∧
      (∀ i, strongSixOnWindow W (fun n => D (F n) i) (g i)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K → ‖F n x‖ ≤ M ∧ ‖f x‖ ≤ M


open private mollifyBall mollifyBall_derivative mollifyBall_scaled_tendsto
  mollifyBall_scaled_uniform directional_smooth continuous_memLp_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
open private dilRadius tendsto_dilRadius from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

/-- The same interior mollifications approximate the values and the four supplied first rows. -/
theorem the_actual_weak_six_first_jet_has_its_same_smooth_interior_approximation :
    ExpectedActualWeakSixFirstJetHasItsSameSmoothInteriorApproximation.{u} := by
  intro E _ _ _ f g hf hg
  let F : ℕ → E4 → E := mollifyBall f
  have hrows (n : ℕ) := mollifyBall_derivative f g hf hg n
  have hD (n : ℕ) (i : Fin 4) (x : E4) (hx : x ∈ Ball) :
      D (F n) i x = dilRadius n • mollifyBall (g i) n x :=
    (hrows n).2.2 x hx i
  refine ⟨F, fun n => ⟨(hrows n).1, (hrows n).2.1⟩, ⟨fun n => ?_, hf, ?_⟩,
    fun i => ⟨fun n => ?_, (hg i).1, ?_⟩, ?_⟩
  · exact continuous_memLp_restrict _ (hrows n).1.continuous
  · simpa only [F, one_smul] using
      mollifyBall_scaled_tendsto f hf (fun _ => 1) tendsto_const_nhds
  · exact continuous_memLp_restrict _ (directional_smooth (hrows n).1 i).continuous
  · refine (mollifyBall_scaled_tendsto (g i) (hg i).1 dilRadius tendsto_dilRadius).congr
      (fun n => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [hD n i x hx]
  · intro hfc K hK hKB
    simpa only [F, one_smul] using
      mollifyBall_scaled_uniform f hf hfc (fun _ => 1) tendsto_const_nhds
        (fun _ => ⟨zero_le_one, le_rfl⟩) hK hKB

open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)
open private smooth_direction compact_direction support_direction_subset memLp_supported_smul
  weak_supported_product continuous_supported_smul direction_zero_on_open_of_eq_const
  restrict_strong_six from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

/-- A cutoff equal to one near the compact set keeps the supplied row values on the window. -/
theorem the_actual_local_weak_six_first_jet_has_its_same_supported_compact_approximation :
    ExpectedActualLocalWeakSixFirstJetHasItsSameSupportedCompactApproximation.{u} := by
  intro E _ _ _ O K W f g
  dsimp only
  intro hO hOB hK hKO hW hWK hfC hf hg
  obtain ⟨χ, U, hU, hKU, _, hχ, hχc, hχO, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  let a : E4 → E := fun x => χ x • f x
  let b : Fin 4 → E4 → E := fun i x => D χ i x • f x + χ x • g i x
  have haMem : MemLp a 6 μ := memLp_supported_smul hO hχ.continuous hχc hχO hf
  have hbRows (i : Fin 4) : MemLp (b i) 6 μ ∧ weakSixDirection a (b i) i := by
    have hχiO := (support_direction_subset χ i).trans hχO
    have hDf := memLp_supported_smul hO (smooth_direction hχ i).continuous
      (compact_direction hχc i) hχiO hf
    have hχg := memLp_supported_smul hO hχ.continuous hχc hχO (hg i).1
    exact ⟨hDf.add hχg, weak_supported_product hOB hχ hχc hχO hf (hg i).1 (hg i).2⟩
  obtain ⟨F, hF, hFa, hFb, hUniform⟩ :=
    the_actual_weak_six_first_jet_has_its_same_smooth_interior_approximation E a b haMem hbRows
  obtain ⟨hFaK, M, hM, hBound⟩ :=
    hUniform (continuous_supported_smul hO hχ.continuous hχO hfC).continuousOn
      K hK (hKO.trans hOB)
  have hD i := direction_zero_on_open_of_eq_const hU hOne i
  have ha : EqOn a f K := fun x hx => by simp [a, hOne x (hKU hx)]
  have hb (i : Fin 4) : EqOn (b i) (g i) K := fun x hx => by
    simp [b, hOne x (hKU hx), hD i x (hKU hx)]
  have hWB := hWK.trans (hKO.trans hOB)
  refine ⟨F, hF, hFaK.congr_right ha, restrict_strong_six hFa hW hWB (ha.mono hWK),
    fun i => restrict_strong_six (hFb i) hW hWB ((hb i).mono hWK), M, hM, ?_⟩
  intro n x hx
  simpa only [ha hx] using hBound n x hx
end KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixFirstJetsKeepTheirActualCompactApproximants


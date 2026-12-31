import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space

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
open private dilRadius tendsto_dilRadius from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
open private mollifyBall directional_smooth continuous_memLp_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
open private smooth_direction compact_direction support_direction_subset
  direction_zero_on_open_of_eq_const from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
open private memLp_supported_smul_two mollifyBall_derivative_two
  mollifyBall_scaled_tendsto_two from
  KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation
open private cut_first_row from
  KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation

local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSquareOfOneWeakQuaternionHasItsActualLocalDerivative

local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

-- All pairings are real. In particular the two slots can be exchanged
-- without having to reorder any quaternion products.
private lemma integrable_pair {ν : Measure E4} {u v : E4 → Quat}
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    Integrable (fun x => ⟪u x, v x⟫_ℝ) ν := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
  rw [hux, hvx]

-- Keep the actual representatives in every integral, even though the
-- convergence argument takes place in the quotient Hilbert space.
private lemma integral_pair {u v : E4 → Quat} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x, ⟪u x, v x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
  rw [hux, hvx]

private lemma tendsto_classes {u : E4 → Quat} {a : ℕ → E4 → Quat}
    (hu : MemLp u 2 μ) (ha : ∀ n, MemLp (a n) 2 μ)
    (ht : Tendsto (fun n => eLpNorm (fun x => a n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hu.toLp u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (n : ℕ) : ‖(ha n).toLp (a n) - hu.toLp u‖ =
      (eLpNorm (fun x => a n x - u x) 2 μ).toReal := by
    exact Lp.norm_toLp (a n - u) ((ha n).sub hu)
  simp_rw [he]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

private lemma tendsto_pair {u v : E4 → Quat} {a b : ℕ → E4 → Quat}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (ha : ∀ n, MemLp (a n) 2 μ) (hb : ∀ n, MemLp (b n) 2 μ)
    (hta : Tendsto (fun n => eLpNorm (fun x => a n x - u x) 2 μ) atTop (𝓝 0))
    (htb : Tendsto (fun n => eLpNorm (fun x => b n x - v x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪a n x, b n x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪u x, v x⟫_ℝ ∂μ)) := by
  rw [← integral_pair hu hv]
  have h : Tendsto (fun n => ⟪(ha n).toLp (a n), (hb n).toLp (b n)⟫_ℝ)
      atTop (𝓝 ⟪hu.toLp u, hv.toLp v⟫_ℝ) :=
    (tendsto_classes hu ha hta).inner (tendsto_classes hv hb htb)
  exact h.congr' (Eventually.of_forall fun n => integral_pair (ha n) (hb n))

-- Only the scalar test (or its derivative) needs a supremum bound.
private lemma weighted_error {u : E4 → Quat} {a : ℕ → E4 → Quat}
    {ψ : E4 → ℝ} (hψ : MemLp ψ (⊤ : ℝ≥0∞) μ)
    (ht : Tendsto (fun n => eLpNorm (fun x => a n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ψ x • a n x - ψ x • u x) 2 μ)
      atTop (𝓝 0) := by
  have hmajor := ENNReal.Tendsto.const_mul ht (Or.inr hψ.eLpNorm_lt_top.ne)
  rw [mul_zero] at hmajor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ => zero_le) (fun n => ?_)
  simp_rw [← smul_sub]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm
    (φ := ψ) (f := fun x => a n x - u x) 2 hψ.aestronglyMeasurable

private lemma tested_pair {u v : E4 → Quat} {a b : ℕ → E4 → Quat}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (ha : ∀ n, MemLp (a n) 2 μ) (hb : ∀ n, MemLp (b n) 2 μ)
    (hta : Tendsto (fun n => eLpNorm (fun x => a n x - u x) 2 μ) atTop (𝓝 0))
    (htb : Tendsto (fun n => eLpNorm (fun x => b n x - v x) 2 μ) atTop (𝓝 0))
    {φ : E4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (c : ℝ) :
    Tendsto (fun n => ∫ x, φ x • (c * ⟪a n x, b n x⟫_ℝ) ∂μ) atTop
      (𝓝 (∫ x, φ x • (c * ⟪u x, v x⟫_ℝ) ∂μ)) := by
  let ψ : E4 → ℝ := fun x => φ x * c
  have hψc : HasCompactSupport ψ := hc.mul_right
  have hψ : MemLp ψ (⊤ : ℝ≥0∞) μ :=
    (hφ.mul continuous_const).memLp_top_of_hasCompactSupport hψc μ
  have hp := tendsto_pair (u := fun x => ψ x • u x)
    (a := fun n x => ψ x • a n x) (hψ.smul hu) hv
    (fun n => hψ.smul (ha n)) hb (weighted_error hψ hta) htb
  simpa only [real_inner_smul_left, ψ, mul_assoc, smul_eq_mul] using hp

-- The smooth rule comes from the real Fréchet derivative of the norm
-- squared, so it remains valid even where the smooth field vanishes.
private lemma square_derivative {u : E4 → Quat}
    (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    D (fun x => ‖u x‖ ^ 2) i = fun x => 2 * ⟪u x, D u i x⟫_ℝ := by
  funext x
  have hd := (hu.differentiable (by simp) x).hasFDerivAt.norm_sq
  unfold D
  rw [hd.fderiv]
  simp [two_smul, two_mul]

private lemma integral_of_supported_test {O : Set E4} {φ : E4 → ℝ}
    (hs : tsupport φ ⊆ O) (q : E4 → ℝ) :
    (∫ x, φ x • q x ∂volume.restrict O) = ∫ x, φ x • q x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul]

private lemma smooth_weak {q : E4 → ℝ} (hq : ContDiff ℝ ∞ q) (i : Fin 4) :
    weakSixDirection q (D q i) i := by
  intro φ hφ hc hs
  have hdc := compact_direction hc i
  have hd := (smooth_direction hφ i).continuous
  have h₁ : Integrable (fun x => D φ i x • q x) volume :=
    (hd.smul hq.continuous).integrable_of_hasCompactSupport hdc.smul_right
  have h₂ : Integrable (fun x => φ x • D q i x) volume :=
    (hφ.continuous.smul (smooth_direction hq i).continuous).integrable_of_hasCompactSupport
      hc.smul_right
  have h₃ : Integrable (fun x => φ x • q x) volume :=
    (hφ.continuous.smul hq.continuous).integrable_of_hasCompactSupport hc.smul_right
  rw [integral_of_supported_test hs, integral_of_supported_test
    ((support_direction_subset φ i).trans hs)]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₁ h₂ h₃
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x _ => hq.differentiable (by simp) x)

private lemma smooth_square {u : E4 → Quat} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    weakSixDirection (fun x => ‖u x‖ ^ 2) (fun x => 2 * ⟪u x, D u i x⟫_ℝ) i := by
  rw [← square_derivative hu i]
  exact smooth_weak (hu.norm_sq ℝ) i

-- Both sides converge with the same index n. For the right hand side
-- the two slots are the same zeroth row, tested against D φ i.
private lemma pass_square {v w : E4 → Quat} {a : ℕ → E4 → Quat} {i : Fin 4}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) (hs : ∀ n, ContDiff ℝ ∞ (a n))
    (ht : Tendsto (fun n => eLpNorm (fun x => a n x - v x) 2 μ) atTop (𝓝 0))
    (hd : Tendsto (fun n => eLpNorm (fun x => D (a n) i x - w x) 2 μ) atTop (𝓝 0)) :
    weakSixDirection (fun x => ‖v x‖ ^ 2) (fun x => 2 * ⟪v x, w x⟫_ℝ) i := by
  intro φ hφ hc hB
  have ha (n : ℕ) : MemLp (a n) 2 μ :=
    (continuous_memLp_restrict _ (hs n).continuous).mono_exponent (by norm_num)
  have hb (n : ℕ) : MemLp (D (a n) i) 2 μ :=
    (continuous_memLp_restrict _ (directional_smooth (hs n) i).continuous).mono_exponent
      (by norm_num)
  have hl := tested_pair (b := fun n => D (a n) i) hv hw ha hb ht hd hφ.continuous hc 2
  have hr := tested_pair hv hv ha ha ht ht
    (smooth_direction hφ i).continuous (compact_direction hc i) 1
  simp only [one_mul, real_inner_self_eq_norm_sq] at hr
  apply tendsto_nhds_unique hl
  refine hr.neg.congr' (Eventually.of_forall fun n => ?_)
  exact (smooth_square (hs n) i φ hφ hc hB).symm

-- The dilation contributes one factor to the differentiated row only.
-- Its identity is pointwise on Ball and hence valid for the restricted norm.
private lemma derivative_limit {a : ℕ → E4 → Quat} {w : E4 → Quat} {i : Fin 4}
    (hw : MemLp w 2 μ)
    (ha : ∀ n x, x ∈ Ball → D (a n) i x = dilRadius n • mollifyBall w n x) :
    Tendsto (fun n => eLpNorm (fun x => D (a n) i x - w x) 2 μ) atTop (𝓝 0) := by
  have ht := mollifyBall_scaled_tendsto_two w hw dilRadius tendsto_dilRadius
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  rw [ha n x hx]

private lemma square_on_ball {v : E4 → Quat} {w : Fin 4 → E4 → Quat}
    (hv : MemLp v 2 μ) (hw : ∀ j, MemLp (w j) 2 μ ∧ weakSixDirection v (w j) j)
    (i : Fin 4) :
    weakSixDirection (fun x => ‖v x‖ ^ 2) (fun x => 2 * ⟪v x, w i x⟫_ℝ) i := by
  have hreg (n : ℕ) := mollifyBall_derivative_two v w hv hw n
  have ht : Tendsto (fun n => eLpNorm (fun x => mollifyBall v n x - v x) 2 μ)
      atTop (𝓝 0) := by
    simpa only [one_smul] using
      mollifyBall_scaled_tendsto_two v hv (fun _ => 1) tendsto_const_nhds
  refine pass_square (a := mollifyBall v) hv (hw i).1 (fun n => (hreg n).1) ht ?_
  exact derivative_limit (a := mollifyBall v) (i := i) (hw i).1
    (fun n x hx => (hreg n).2.2 x hx i)

-- Localize after choosing the scalar test. No trace or boundary condition
-- on f is required, and the original representatives agree everywhere on K.
private lemma cutoff_rows {O K : Set E4} {f : E4 → Quat} {g : Fin 4 → E4 → Quat}
    (hO : IsOpen O) (hOB : O ⊆ Ball) (hK : IsCompact K) (hKO : K ⊆ O)
    (hf : MemLp f 2 (volume.restrict O))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g j) j) :
    ∃ (v : E4 → Quat) (w : Fin 4 → E4 → Quat),
      MemLp v 2 μ ∧ (∀ j, MemLp (w j) 2 μ ∧ weakSixDirection v (w j) j) ∧
      EqOn v f K ∧ ∀ j, EqOn (w j) (g j) K := by
  obtain ⟨χ, U, hU, hKU, _, hχ, hχc, hχO, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  let v : E4 → Quat := fun x => χ x • f x
  let w : Fin 4 → E4 → Quat := fun j x => D χ j x • f x + χ x • g j x
  refine ⟨v, w, memLp_supported_smul_two hO hχ.continuous hχc hχO hf, ?_, ?_, ?_⟩
  · intro j
    exact cut_first_row hO hOB hχ hχc hχO hf (hg j).1 (hg j).2
  · intro x hx
    simp [v, hOne x (hKU hx)]
  · intro j x hx
    have hz := direction_zero_on_open_of_eq_const hU hOne j x (hKU hx)
    simp [w, hz, hOne x (hKU hx)]

-- Both integrals can be compared on the ambient space, since the test
-- vanishes off K. This also applies to the differentiated test.
private lemma transfer_test {O K : Set E4} {φ p q : E4 → ℝ}
    (hOB : O ⊆ Ball) (hKO : K ⊆ O) (hs : tsupport φ ⊆ K) (he : EqOn q p K) :
    (∫ x, φ x • p x ∂volume.restrict O) = ∫ x, φ x • q x ∂μ := by
  rw [integral_of_supported_test (hs.trans hKO),
    integral_of_supported_test (hs.trans (hKO.trans hOB))]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change φ x • p x = φ x • q x
    by_cases hx : x ∈ K
    · rw [he hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul, zero_smul]

private lemma local_square {O : Set E4} {f : E4 → Quat} {g : Fin 4 → E4 → Quat}
    (hO : IsOpen O) (hOB : O ⊆ Ball)
    (hf : MemLp f 2 (volume.restrict O))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g j) j)
    (i : Fin 4) :
    weakSixLocalDirection O (fun x => ‖f x‖ ^ 2) (fun x => 2 * ⟪f x, g i x⟫_ℝ) i := by
  intro φ hφ hc hs
  obtain ⟨v, w, hv, hw, hvK, hwK⟩ := cutoff_rows hO hOB hc hs hf hg
  have hG : EqOn (fun x => 2 * ⟪v x, w i x⟫_ℝ) (fun x => 2 * ⟪f x, g i x⟫_ℝ)
      (tsupport φ) := by
    intro x hx
    change 2 * ⟪v x, w i x⟫_ℝ = 2 * ⟪f x, g i x⟫_ℝ
    rw [hvK hx, hwK i hx]
  have hF : EqOn (fun x => ‖v x‖ ^ 2) (fun x => ‖f x‖ ^ 2) (tsupport φ) := by
    intro x hx
    change ‖v x‖ ^ 2 = ‖f x‖ ^ 2
    rw [hvK hx]
  rw [transfer_test hOB hs (Subset.refl (tsupport φ)) hG,
    transfer_test hOB hs (support_direction_subset φ i) hF]
  exact square_on_ball hv hw i φ hφ hc (hs.trans hOB)

theorem the_square_of_one_weak_quaternion_has_its_actual_local_derivative :
∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (f : E4 → Quaternion ℝ) (g : Fin 4 → E4 → Quaternion ℝ),
    MemLp f 2 (volume.restrict O) →
    (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
    let F := fun z => ‖f z‖ ^ 2
    let G := fun i z => 2 * ⟪f z, g i z⟫_ℝ
    Integrable F (volume.restrict O) ∧
      ∀ i, Integrable (G i) (volume.restrict O) ∧ weakSixLocalDirection O F (G i) i := by
  intro O hO hOB f g hf hg F G
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf, fun i => ?_⟩
  exact ⟨(integrable_pair hf (hg i).1).const_mul 2, local_square hO hOB hf hg i⟩

private theorem checkedExpected :
  ∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (f : E4 → Quaternion ℝ) (g : Fin 4 → E4 → Quaternion ℝ),
    MemLp f 2 (volume.restrict O) →
    (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
    let F := fun z => ‖f z‖ ^ 2
    let G := fun i z => 2 * ⟪f z, g i z⟫_ℝ
    Integrable F (volume.restrict O) ∧
      ∀ i, Integrable (G i) (volume.restrict O) ∧ weakSixLocalDirection O F (G i) i := the_square_of_one_weak_quaternion_has_its_actual_local_derivative

end KnotHolonomy.ProofExecution20261113.OriginalTheSquareOfOneWeakQuaternionHasItsActualLocalDerivative

import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces
import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombNeumannInverseWithItsActualSmallBracket

private abbrev E4 := S4StereographicMetric.E4
private abbrev B : Set E4 := Metric.ball (0 : E4) 1
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev b := S4StereographicMetric.basis
private abbrev C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel

private lemma finite_volume : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall (0 : E4) 1).measure_lt_top

private lemma bilinear_L2_integrable_and_enorm_integral_le
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Bfun : D → D → D} (hB_cont : Continuous (fun q : D × D => Bfun q.1 q.2))
    {M : ℝ} (hM_nn : 0 ≤ M) (hB_bound : ∀ x y : D, ‖Bfun x y‖ ≤ M * ‖x‖ * ‖y‖)
    {a v : E4 → D} (ha : MemLp a 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => Bfun (a x) (v x)) μ ∧
      ‖∫ x : E4, Bfun (a x) (v x) ∂μ‖ₑ ≤ ENNReal.ofReal M * eLpNorm a 2 μ * eLpNorm v 2 μ := by
  have hMeas : AEStronglyMeasurable (fun x => Bfun (a x) (v x)) μ :=
    hB_cont.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  have hConj : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hPt : ∀ x : E4, ‖Bfun (a x) (v x)‖ₑ ≤ ENNReal.ofReal M * (‖a x‖ₑ * ‖v x‖ₑ) := by
    intro x
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hM_nn, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (hB_bound (a x) (v x))
  have hHold :
      ∫⁻ x : E4, ‖a x‖ₑ * ‖v x‖ₑ ∂μ ≤ eLpNorm a 2 μ * eLpNorm v 2 μ := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hConj
      ha.aestronglyMeasurable.enorm hv.aestronglyMeasurable.enorm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) ha.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, Pi.mul_apply] using h1
  have hLint :
      ∫⁻ x : E4, ‖Bfun (a x) (v x)‖ₑ ∂μ ≤ ENNReal.ofReal M * eLpNorm a 2 μ * eLpNorm v 2 μ := by
    calc
      ∫⁻ x : E4, ‖Bfun (a x) (v x)‖ₑ ∂μ
          ≤ ∫⁻ x : E4, ENNReal.ofReal M * (‖a x‖ₑ * ‖v x‖ₑ) ∂μ := lintegral_mono hPt
      _ = ENNReal.ofReal M * ∫⁻ x : E4, ‖a x‖ₑ * ‖v x‖ₑ ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M * (eLpNorm a 2 μ * eLpNorm v 2 μ) :=
            mul_le_mul_of_nonneg_left hHold bot_le
      _ = ENNReal.ofReal M * eLpNorm a 2 μ * eLpNorm v 2 μ := (mul_assoc _ _ _).symm
  have hFin : HasFiniteIntegral (fun x => Bfun (a x) (v x)) μ :=
    hLint.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha.eLpNorm_lt_top)
      hv.eLpNorm_lt_top)
  exact ⟨⟨hMeas, hFin⟩, (enorm_integral_le_lintegral_enorm _).trans hLint⟩

private lemma continuous_memLp_ball
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E4 → D} (hf : Continuous f) (q : ℝ≥0∞) : MemLp f q μ := by
  have : IsFiniteMeasure μ := finite_volume
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hK x (Metric.ball_subset_closedBall hx)

private lemma bilinear_integral_eq_zero_of_smooth_approx
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : ℝ} (hp₂ : 2 < p) (ep : ℝ≥0∞) (hep : ep = ENNReal.ofReal p)
    {Bfun : D → D → D} (hB_cont : Continuous (fun q : D × D => Bfun q.1 q.2))
    (hB_sub : ∀ x y₁ y₂ : D, Bfun x y₁ - Bfun x y₂ = Bfun x (y₁ - y₂))
    {M : ℝ} (hM_nn : 0 ≤ M) (hB_bound : ∀ x y : D, ‖Bfun x y‖ ≤ M * ‖x‖ * ‖y‖)
    (c : Fin 4 → Lp D 4 μ) (g : Fin 4 → Lp D ep μ)
    (h : ℕ → Fin 4 → E4 → D) (hh_cont : ∀ n i, Continuous (h n i))
    (hh_lim : ∀ i : Fin 4, Tendsto (fun n => eLpNorm (fun x => h n i x - g i x) ep μ) atTop (𝓝 0))
    (hZero : ∀ n : ℕ, (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (h n i x)) ∂μ) = 0) :
    (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (g i x)) ∂μ) = 0 := by
  have : IsFiniteMeasure μ := finite_volume
  subst hep
  have hp_pos : 0 < p := by linarith
  have h2_le_4 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  have h2_le_ep : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp₂.le
  have hc2 : ∀ i : Fin 4, MemLp (c i) 2 μ := fun i => (Lp.memLp (c i)).mono_exponent h2_le_4
  have hg2 : ∀ i : Fin 4, MemLp (g i) 2 μ := fun i => (Lp.memLp (g i)).mono_exponent h2_le_ep
  have hh2 : ∀ n i, MemLp (h n i) 2 μ := fun n i => continuous_memLp_ball (hh_cont n i) 2
  have hInt_h : ∀ n i, Integrable (fun x => Bfun (c i x) (h n i x)) μ := fun n i =>
    (bilinear_L2_integrable_and_enorm_integral_le hB_cont hM_nn hB_bound (hc2 i) (hh2 n i)).1
  have hInt_g : ∀ i, Integrable (fun x => Bfun (c i x) (g i x)) μ := fun i =>
    (bilinear_L2_integrable_and_enorm_integral_le hB_cont hM_nn hB_bound (hc2 i) (hg2 i)).1
  have hDiff : ∀ n i,
      ‖∫ x : E4, Bfun (c i x) (h n i x - g i x) ∂μ‖ₑ ≤
        ENNReal.ofReal M * eLpNorm (c i) 2 μ * eLpNorm (fun x => h n i x - g i x) 2 μ := fun n i =>
    (bilinear_L2_integrable_and_enorm_integral_le hB_cont hM_nn hB_bound (hc2 i)
      ((hh2 n i).sub (hg2 i))).2
  have hIntEq : ∀ n : ℕ,
      -(∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (g i x)) ∂μ) =
        ∑ i : Fin 4, ∫ x : E4, Bfun (c i x) (h n i x - g i x) ∂μ := by
    intro n
    have h1 : (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (h n i x)) ∂μ) =
        ∑ i : Fin 4, ∫ x : E4, Bfun (c i x) (h n i x) ∂μ :=
      integral_finsetSum Finset.univ fun i _ => hInt_h n i
    have h2 : (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (g i x)) ∂μ) =
        ∑ i : Fin 4, ∫ x : E4, Bfun (c i x) (g i x) ∂μ :=
      integral_finsetSum Finset.univ fun i _ => hInt_g i
    calc
      -(∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (g i x)) ∂μ)
          = (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (h n i x)) ∂μ) -
            (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (g i x)) ∂μ) := by rw [hZero n, zero_sub]
      _ = ∑ i : Fin 4, ((∫ x : E4, Bfun (c i x) (h n i x) ∂μ) -
            (∫ x : E4, Bfun (c i x) (g i x) ∂μ)) := by
            rw [h1, h2, Finset.sum_sub_distrib]
      _ = ∑ i : Fin 4, ∫ x : E4, Bfun (c i x) (h n i x - g i x) ∂μ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← integral_sub (hInt_h n i) (hInt_g i)]
            exact integral_congr_ae (Eventually.of_forall fun x => hB_sub (c i x) (h n i x) (g i x))
  let volPow : ℝ≥0∞ := μ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal)
  have hExp_nn : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp_pos.le]
    have h1 : 1 / p ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hp₂.le
    linarith
  have hVolPow_ne_top : volPow ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hExp_nn (measure_ne_top μ Set.univ)
  have hEnormLe : ∀ n : ℕ,
      ‖∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (g i x)) ∂μ‖ₑ ≤
        ∑ i : Fin 4, ENNReal.ofReal M * eLpNorm (c i) 2 μ *
          (eLpNorm (fun x => h n i x - g i x) (ENNReal.ofReal p) μ * volPow) := by
    intro n
    calc
      ‖∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (g i x)) ∂μ‖ₑ
          = ‖-(∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (g i x)) ∂μ)‖ₑ := (enorm_neg _).symm
      _ = ‖∑ i : Fin 4, ∫ x : E4, Bfun (c i x) (h n i x - g i x) ∂μ‖ₑ := by rw [hIntEq n]
      _ ≤ ∑ i : Fin 4, ‖∫ x : E4, Bfun (c i x) (h n i x - g i x) ∂μ‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ i : Fin 4, ENNReal.ofReal M * eLpNorm (c i) 2 μ *
            eLpNorm (fun x => h n i x - g i x) 2 μ :=
            Finset.sum_le_sum fun i _ => hDiff n i
      _ ≤ ∑ i : Fin 4, ENNReal.ofReal M * eLpNorm (c i) 2 μ *
            (eLpNorm (fun x => h n i x - g i x) (ENNReal.ofReal p) μ * volPow) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ bot_le
            exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2_le_ep
              ((hh2 n i).sub (hg2 i)).aestronglyMeasurable
  have hRHS_lim :
      Tendsto (fun n : ℕ =>
        ∑ i : Fin 4, ENNReal.ofReal M * eLpNorm (c i) 2 μ *
          (eLpNorm (fun x => h n i x - g i x) (ENNReal.ofReal p) μ * volPow)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ _i : Fin 4, (0 : ℝ≥0∞) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have hCoeff : ENNReal.ofReal M * eLpNorm (c i) 2 μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hc2 i).eLpNorm_lt_top.ne
    have hInner :
        Tendsto (fun n => eLpNorm (fun x => h n i x - g i x) (ENNReal.ofReal p) μ * volPow)
          atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const (hh_lim i) (Or.inr hVolPow_ne_top)
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hInner (Or.inr hCoeff)
  have hLeZero : ‖∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (g i x)) ∂μ‖ₑ ≤ 0 :=
    ge_of_tendsto hRHS_lim (Eventually.of_forall hEnormLe)
  exact enorm_eq_zero.mp (le_antisymm hLeZero bot_le)

private lemma neumann_perturbation_linear
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →ₗ[ℝ] W) (hK : ∀ x : W, ‖K x‖ ≤ (1 / 2) * ‖x‖) :
    ∃ NLin : W →ₗ[ℝ] W,
      (∀ x : W, NLin (x + K x) = x) ∧
      (∀ x : W, NLin x + K (NLin x) = x) ∧
      (∀ x : W, ‖NLin x‖ ≤ 2 * ‖x‖) := by
  let iter : ℕ → W → W := fun n => Nat.iterate (fun z => -(K z)) n
  have hIter0 : ∀ x : W, iter 0 x = x := fun _ => rfl
  have hIterSucc : ∀ (n : ℕ) (x : W), iter (n + 1) x = -(K (iter n x)) := fun n x =>
    Function.iterate_succ_apply' (fun z => -(K z)) n x
  have hIterAdd : ∀ (n : ℕ) (x y : W), iter n (x + y) = iter n x + iter n y := by
    intro n
    induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      rw [hIterSucc, hIterSucc, hIterSucc, ih, map_add, neg_add]
  have hIterSmul : ∀ (n : ℕ) (r : ℝ) (x : W), iter n (r • x) = r • iter n x := by
    intro n
    induction n with
    | zero => intro r x; rfl
    | succ n ih =>
      intro r x
      rw [hIterSucc, hIterSucc, ih, map_smul, smul_neg]
  have hIterK : ∀ (n : ℕ) (x : W), iter n (K x) = -(iter (n + 1) x) := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [hIter0, hIterSucc, hIter0, neg_neg]
    | succ n ih =>
      intro x
      rw [hIterSucc n (K x), ih, map_neg, neg_neg, hIterSucc (n + 1) x, neg_neg]
  have hIterNorm : ∀ (x : W) (n : ℕ), ‖iter n x‖ ≤ (1 / 2 : ℝ) ^ n * ‖x‖ := by
    intro x n
    induction n with
    | zero => simp [hIter0]
    | succ n ih =>
      rw [hIterSucc, norm_neg, pow_succ']
      calc
        ‖K (iter n x)‖ ≤ (1 / 2) * ‖iter n x‖ := hK (iter n x)
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * ‖x‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * ‖x‖ := (mul_assoc _ _ _).symm
  have hGeom : ∀ x : W, HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖x‖) (2 * ‖x‖) := by
    intro x
    have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right ‖x‖
    have h2 : (1 - (1 / 2 : ℝ))⁻¹ * ‖x‖ = 2 * ‖x‖ := by norm_num
    rwa [h2] at h1
  have hSummable : ∀ x : W, Summable (fun n : ℕ => iter n x) := fun x =>
    Summable.of_norm_bounded (hGeom x).summable (hIterNorm x)
  have hKCont : Continuous (fun x : W => K x) :=
    AddMonoidHomClass.continuous_of_bound K (1 / 2) hK
  let NLin : W →ₗ[ℝ] W :=
    { toFun := fun x => ∑' n : ℕ, iter n x
      map_add' := fun x y => by
        have h1 := ((hSummable x).hasSum.add (hSummable y).hasSum).tsum_eq
        rw [← h1]
        exact tsum_congr fun n => hIterAdd n x y
      map_smul' := fun r x => by
        change (∑' n : ℕ, iter n (r • x)) = r • ∑' n : ℕ, iter n x
        have h1 := ((hSummable x).hasSum.const_smul r).tsum_eq
        rw [← h1]
        exact tsum_congr fun n => hIterSmul n r x }
  have hNorm : ∀ x : W, ‖NLin x‖ ≤ 2 * ‖x‖ := fun x =>
    tsum_of_norm_bounded (hGeom x) (hIterNorm x)
  have hNR : ∀ x : W, NLin x + K (NLin x) = x := by
    intro x
    have hMap : K (NLin x) = ∑' n : ℕ, K (iter n x) :=
      ((hSummable x).hasSum.map K.toAddMonoidHom hKCont).tsum_eq.symm
    have hShift : (∑' n : ℕ, K (iter n x)) = -(∑' n : ℕ, iter (n + 1) x) := by
      have hNeg : ∀ n : ℕ, K (iter n x) = -(iter (n + 1) x) := fun n => by
        rw [hIterSucc, neg_neg]
      rw [tsum_congr hNeg, tsum_neg]
    have hSplit : NLin x = x + ∑' n : ℕ, iter (n + 1) x := by
      change (∑' n : ℕ, iter n x) = x + ∑' n : ℕ, iter (n + 1) x
      simpa only [hIter0] using (hSummable x).tsum_eq_zero_add
    rw [hMap, hShift, hSplit, add_assoc, add_neg_cancel, add_zero]
  have hNL : ∀ x : W, NLin (x + K x) = x := by
    intro x
    rw [map_add]
    have hNK : NLin (K x) = -(∑' n : ℕ, iter (n + 1) x) := by
      change (∑' n : ℕ, iter n (K x)) = -(∑' n : ℕ, iter (n + 1) x)
      rw [tsum_congr fun n => hIterK n x, tsum_neg]
    have hSplit : NLin x = x + ∑' n : ℕ, iter (n + 1) x := by
      change (∑' n : ℕ, iter n x) = x + ∑' n : ℕ, iter (n + 1) x
      simpa only [hIter0] using (hSummable x).tsum_eq_zero_add
    rw [hNK, hSplit, add_assoc, add_neg_cancel, add_zero]
  exact ⟨NLin, hNL, hNR, hNorm⟩

private lemma submodule_continuous_of_bound
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Submodule ℝ E) (T : Submodule ℝ F)
    (f : S →ₗ[ℝ] T) (C : ℝ) (hC : ∀ x : S, ‖f x‖ ≤ C * ‖x‖) :
    Continuous (fun x : S => f x) :=
  AddMonoidHomClass.continuous_of_bound f C hC

private lemma neumann_perturbation_submodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S]
    (K : S →ₗ[ℝ] S) (hK : ∀ x : S, ‖K x‖ ≤ (1 / 2) * ‖x‖) :
    ∃ NLin : S →ₗ[ℝ] S,
      (∀ x : S, NLin (x + K x) = x) ∧
      (∀ x : S, NLin x + K (NLin x) = x) ∧
      (∀ x : S, ‖NLin x‖ ≤ 2 * ‖x‖) :=
  neumann_perturbation_linear K hK

private lemma toLp_sum_bilinear_add
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ep : ℝ≥0∞}
    {Bfun : D → D → D} (hB_add : ∀ x y₁ y₂ : D, Bfun x (y₁ + y₂) = Bfun x y₁ + Bfun x y₂)
    (c : Fin 4 → Lp D 4 μ) (g₁₂ g₁ g₂ : Fin 4 → Lp D ep μ)
    (hg : ∀ i : Fin 4, g₁₂ i = g₁ i + g₂ i)
    (h12 : MemLp (fun x => ∑ i : Fin 4, Bfun (c i x) (g₁₂ i x)) ep μ)
    (h1 : MemLp (fun x => ∑ i : Fin 4, Bfun (c i x) (g₁ i x)) ep μ)
    (h2 : MemLp (fun x => ∑ i : Fin 4, Bfun (c i x) (g₂ i x)) ep μ) :
    h12.toLp (fun x => ∑ i : Fin 4, Bfun (c i x) (g₁₂ i x)) =
      h1.toLp (fun x => ∑ i : Fin 4, Bfun (c i x) (g₁ i x)) +
      h2.toLp (fun x => ∑ i : Fin 4, Bfun (c i x) (g₂ i x)) := by
  apply Lp.ext
  have hStep : ∀ i : Fin 4, (fun x : E4 => g₁₂ i x) =ᵐ[μ] fun x : E4 => g₁ i x + g₂ i x := fun i => by
    rw [hg i]
    exact Lp.coeFn_add (g₁ i) (g₂ i)
  filter_upwards [h12.coeFn_toLp, h1.coeFn_toLp, h2.coeFn_toLp,
    Lp.coeFn_add (h1.toLp _) (h2.toLp _), ae_all_iff.mpr hStep] with x hx12 hx1 hx2 hadd hcomp
  simp only [Pi.add_apply] at hadd
  rw [hx12, hadd, hx1, hx2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hcomp i, hB_add]

private lemma toLp_sum_bilinear_smul
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ep : ℝ≥0∞}
    {Bfun : D → D → D} (hB_smul : ∀ (r : ℝ) (x y : D), Bfun x (r • y) = r • Bfun x y)
    (c : Fin 4 → Lp D 4 μ) (r : ℝ) (gr g : Fin 4 → Lp D ep μ)
    (hg : ∀ i : Fin 4, gr i = r • g i)
    (hr : MemLp (fun x => ∑ i : Fin 4, Bfun (c i x) (gr i x)) ep μ)
    (h1 : MemLp (fun x => ∑ i : Fin 4, Bfun (c i x) (g i x)) ep μ) :
    hr.toLp (fun x => ∑ i : Fin 4, Bfun (c i x) (gr i x)) =
      r • h1.toLp (fun x => ∑ i : Fin 4, Bfun (c i x) (g i x)) := by
  apply Lp.ext
  have hStep : ∀ i : Fin 4, (fun x : E4 => gr i x) =ᵐ[μ] fun x : E4 => r • g i x := fun i => by
    rw [hg i]
    exact Lp.coeFn_smul r (g i)
  filter_upwards [hr.coeFn_toLp, h1.coeFn_toLp,
    Lp.coeFn_smul r (h1.toLp _), ae_all_iff.mpr hStep] with x hxr hx1 hsm hcomp
  simp only [Pi.smul_apply] at hsm
  rw [hxr, hsm, hx1, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hcomp i, hB_smul]

private def linear_into_ker_inl
    {X U T Z : Type*}
    [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (defect : (U × T) →L[ℝ] Z)
    (g : X →ₗ[ℝ] U)
    (hZero : ∀ x : X, defect (g x, (0 : T)) = 0) :
    X →ₗ[ℝ] LinearMap.ker defect.toLinearMap where
  toFun x := ⟨(g x, 0), hZero x⟩
  map_add' x y := by
    apply Subtype.ext
    change (g (x + y), (0 : T)) = (g x, (0 : T)) + (g y, (0 : T))
    simp [map_add]
  map_smul' r x := by
    apply Subtype.ext
    change (g (r • x), (0 : T)) = r • (g x, (0 : T))
    simp [map_smul]

private lemma ker_sub_fst
    {U T Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (defect : (U × T) →L[ℝ] Z) (x y : LinearMap.ker defect.toLinearMap) :
    (x - y).val.1 = x.val.1 - y.val.1 := rfl

private lemma ker_sub_snd
    {U T Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (defect : (U × T) →L[ℝ] Z) (x y : LinearMap.ker defect.toLinearMap) :
    (x - y).val.2 = x.val.2 - y.val.2 := rfl

private lemma norm_prod_zero_right
    {U T : Type*} [SeminormedAddCommGroup U] [SeminormedAddCommGroup T] (u : U) :
    ‖(u, (0 : T))‖ = ‖u‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u)]

private lemma small_composition_bound {K C s : ℝ} (hK : 0 ≤ K) (hC : 0 < C)
    (hs : 0 ≤ s) (hSmall : s < (2 * (K + 1) * C)⁻¹) :
    K * (C * s) ≤ 1 / 2 := by
  have hDen : 0 < 2 * (K + 1) * C := by positivity
  have hProduct : s * (2 * (K + 1) * C) < 1 :=
    (lt_div_iff₀ hDen).mp (by simpa only [one_div] using hSmall)
  have hHalf : (K + 1) * (C * s) < 1 / 2 := by
    have hEq : 2 * ((K + 1) * (C * s)) = s * (2 * (K + 1) * C) := by ring
    linarith only [hEq, hProduct]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg hC.le hs)).trans hHalf.le

private lemma fixed_point_of_neumann_clm
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Submodule ℝ E) (T : Submodule ℝ F)
    (J : S →L[ℝ] T) (Pa : T → S) (N : T → T)
    (hNL : ∀ x : T, N (x + J (Pa x)) = x)
    (hNR : ∀ x : T, N x + J (Pa (N x)) = x)
    (y : S) :
    N (J y) = J (y - Pa (N (J y))) ∧
      ∀ a' : T, a' = J (y - Pa a') → a' = N (J y) := by
  have hJSub : ∀ u v : S, J (u - v) = J u - J v := by
    intro u v
    change J.toLinearMap (u - v) = J.toLinearMap u - J.toLinearMap v
    rw [sub_eq_add_neg, J.toLinearMap.map_add, ← neg_one_smul ℝ v,
      J.toLinearMap.map_smul, neg_one_smul, ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [hJSub]
    exact eq_sub_of_add_eq (hNR (J y))
  · intro a' ha'
    rw [hJSub] at ha'
    have hAdd : a' + J (Pa a') = J y := eq_sub_iff_add_eq.mp ha'
    exact (hNL a').symm.trans (congrArg N hAdd)

set_option linter.unusedTactic false in
set_option maxHeartbeats 8000000 in
private lemma small_bracket_perturbation
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {VTest : Type*}
    (pair : D → D → ℝ)
    (valTest : VTest → E4 → D) (gradTest : VTest → Fin 4 → E4 → D) (traceTest : VTest → S → D)
    {p : ℝ} (hp₂ : 2 < p) (ep : ℝ≥0∞) (hep : ep = ENNReal.ofReal p) [Fact (1 ≤ ep)]
    (Trace : Submodule ℝ (Lp D ep σ × Lp D ep (σ.prod σ)))
    (W : Submodule ℝ (Lp D ep μ × ((Fin 4 → Lp D ep μ) × (Fin 4 → Fin 4 → Lp D ep μ))))
    (hWFirst : ∀ (a : W) (i : Fin 4) (ψ : E4 → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        (∫ x : E4, ψ x • a.val.2.1 i x ∂μ) = -(∫ x : E4, fderiv ℝ ψ x (b i) • a.val.1 x ∂μ))
    (defect : (Lp D ep μ × Trace) →L[ℝ] D)
    (avgV : W →L[ℝ] D)
    (lapV : W →L[ℝ] Lp D ep μ)
    (hDefect : ∀ y : Lp D ep μ × Trace, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ))
    [instComplete : CompleteSpace (LinearMap.ker avgV.toLinearMap)]
    (J : LinearMap.ker defect.toLinearMap →L[ℝ] LinearMap.ker avgV.toLinearMap)
    {KJ : ℝ} (hKJ_nn : 0 ≤ KJ)
    (hJNorm : ∀ y : LinearMap.ker defect.toLinearMap, ‖(J y).val.val‖ ≤ KJ * ‖y.val‖)
    (hJLap : ∀ y : LinearMap.ker defect.toLinearMap, lapV (J y).val = y.val.1)
    (hJWeak : ∀ (y : LinearMap.ker defect.toLinearMap) (v : VTest),
      (∑ i : Fin 4, ∫ x : E4, pair ((J y).val.val.2.1 i x) (gradTest v i x) ∂μ) =
        -(∫ θ : S, pair (y.val.2.val.1 θ) (traceTest v θ) ∂σ) -
        (∫ x : E4, pair (y.val.1 x) (valTest v x) ∂μ))
    (Bfun : D → D → D)
    (hB_cont : Continuous (fun q : D × D => Bfun q.1 q.2))
    (hB_sub : ∀ x y₁ y₂ : D, Bfun x y₁ - Bfun x y₂ = Bfun x (y₁ - y₂))
    (hB_add : ∀ x y₁ y₂ : D, Bfun x (y₁ + y₂) = Bfun x y₁ + Bfun x y₂)
    (hB_smul : ∀ (r : ℝ) (x y : D), Bfun x (r • y) = r • Bfun x y)
    {Mbr : ℝ} (hMbr_nn : 0 ≤ Mbr) (hB_bound : ∀ x y : D, ‖Bfun x y‖ ≤ Mbr * ‖x‖ * ‖y‖)
    {Cbr : ℝ} (hCbr_pos : 0 < Cbr)
    (hCbr : ∀ (a : W) (c : Fin 4 → Lp D 4 μ),
      MemLp (fun x : E4 => ∑ i : Fin 4, Bfun (c i x) (a.val.2.1 i x)) ep μ ∧
      (eLpNorm (fun x : E4 => ∑ i : Fin 4, Bfun (c i x) (a.val.2.1 i x)) ep μ).toReal ≤
        Cbr * (∑ i : Fin 4, ‖c i‖) * ‖a.val‖)
    (hFirstApprox : ∀ (u : Lp D ep μ) (g : Fin 4 → Lp D ep μ),
      (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • g i x ∂μ) = -(∫ x : E4, fderiv ℝ ψ x (b i) • u x ∂μ)) →
      ∃ f : ℕ → E4 → D,
        (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
        ∀ i : Fin 4,
          Tendsto (fun n => eLpNorm (fun x : E4 => fderiv ℝ (f n) x (b i) - g i x) ep μ)
            atTop (𝓝 0)) :
    let Ya := LinearMap.ker defect.toLinearMap
    let Wa := LinearMap.ker avgV.toLinearMap
    let R := fun (c : Fin 4 → Lp D 4 μ) (a : Wa) (x : E4) =>
      ∑ i : Fin 4, Bfun (c i x) (a.val.val.2.1 i x)
    let NoFlux := fun (c : Fin 4 → Lp D 4 μ) =>
      ∀ u : E4 → D, ContDiff ℝ ∞ u → HasCompactSupport u →
        (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (fderiv ℝ u x (b i))) ∂μ) = 0
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ c : Fin 4 → Lp D 4 μ, NoFlux c →
        ∃ Pa : Wa →L[ℝ] Ya,
          (∀ a : Wa, MemLp (R c a) ep μ ∧ Integrable (R c a) μ ∧
            (∫ x : E4, R c a x ∂μ) = 0 ∧
            (fun x : E4 => (Pa a).val.1 x) =ᵐ[μ] R c a ∧
            (Pa a).val.2 = 0) ∧
          (∀ x : Wa, ‖(Pa x).val‖ ≤ C * (∑ i : Fin 4, ‖c i‖) * ‖x.val.val‖) ∧
          ((∑ i : Fin 4, ‖c i‖) < ε →
            ∃ (N : Wa →L[ℝ] Wa) (Ja : Ya →L[ℝ] Wa),
              (∀ x : Wa, N (x + J (Pa x)) = x ∧ N x + J (Pa (N x)) = x) ∧
              (∀ x : Wa, ‖(N x).val.val‖ ≤ 2 * ‖x.val.val‖) ∧
              Ja = N.comp J ∧
              (∀ y : Ya, ‖(Ja y).val.val‖ ≤ (2 * KJ) * ‖y.val‖) ∧
              ∀ y : Ya,
                let a := Ja y
                a = J (y - Pa a) ∧
                lapV a.val + (Pa a).val.1 = y.val.1 ∧
                (∀ a' : Wa, a' = J (y - Pa a') → a' = a) ∧
                ∀ v : VTest,
                  (∑ i : Fin 4, ∫ x : E4, pair (a.val.val.2.1 i x) (gradTest v i x) ∂μ) =
                    -(∫ θ : S, pair (y.val.2.val.1 θ) (traceTest v θ) ∂σ) -
                    (∫ x : E4, pair (y.val.1 x - R c a x) (valTest v x) ∂μ)) := by
  have : IsFiniteMeasure μ := finite_volume
  intro Ya Wa R NoFlux
  have hep1 : (1 : ℝ≥0∞) ≤ ep := Fact.out
  let ε : ℝ := (2 * (KJ + 1) * Cbr)⁻¹
  have hε_pos : 0 < ε := by positivity
  refine ⟨Cbr, hCbr_pos, ε, hε_pos, fun c hNoFlux => ?_⟩
  have hRMem : ∀ a : Wa, MemLp (R c a) ep μ := fun a => (hCbr a.val c).1
  have hREst : ∀ a : Wa, (eLpNorm (R c a) ep μ).toReal ≤ Cbr * (∑ i : Fin 4, ‖c i‖) * ‖a.val.val‖ :=
    fun a => (hCbr a.val c).2
  have hRInt : ∀ a : Wa, Integrable (R c a) μ := fun a =>
    memLp_one_iff_integrable.mp ((hRMem a).mono_exponent hep1)
  have hRZero : ∀ a : Wa, (∫ x : E4, R c a x ∂μ) = 0 := by
    intro a
    obtain ⟨f, hf_smooth, hdf_lim⟩ :=
      hFirstApprox a.val.val.1 a.val.val.2.1 (fun ψ hcd hcs hts i => hWFirst a.val i ψ hcd hcs hts)
    exact bilinear_integral_eq_zero_of_smooth_approx hp₂ ep hep
      hB_cont hB_sub hMbr_nn hB_bound c a.val.val.2.1
      (fun n i x => fderiv ℝ (f n) x (b i))
      (fun n i => (((hf_smooth n).1.continuous_fderiv (by simp)).clm_apply continuous_const))
      hdf_lim
      (fun n => hNoFlux (f n) (hf_smooth n).1 (hf_smooth n).2)
  have hDefectZero : ∀ a : Wa, defect ((hRMem a).toLp (R c a), (0 : Trace)) = 0 := by
    intro a
    rw [hDefect]
    have h1 : (∫ x : E4, ((hRMem a).toLp (R c a)) x ∂μ) = 0 :=
      (integral_congr_ae (hRMem a).coeFn_toLp).trans (hRZero a)
    have h2 : (∫ θ : S, ((0 : Trace).val.1 : Lp D ep σ) θ ∂σ) = 0 := by
      have hz : ((0 : Trace).val.1 : Lp D ep σ) = 0 := rfl
      rw [hz]
      have h0 : (fun θ : S => ((0 : Lp D ep σ) : S → D) θ) =ᵐ[σ] fun _ => (0 : D) :=
        Lp.coeFn_zero D ep σ
      exact (integral_congr_ae h0).trans (integral_zero S D)
    rw [h1, h2, add_zero]
  let readGrad : Wa →ₗ[ℝ] (Fin 4 → Lp D ep μ) :=
    ((LinearMap.fst ℝ (Fin 4 → Lp D ep μ) (Fin 4 → Fin 4 → Lp D ep μ)).comp
      (LinearMap.snd ℝ (Lp D ep μ) ((Fin 4 → Lp D ep μ) × (Fin 4 → Fin 4 → Lp D ep μ)))).comp
      (W.subtype.comp Wa.subtype)
  let observe1 : Wa →ₗ[ℝ] Lp D ep μ :=
    { toFun := fun a => (hRMem a).toLp (R c a)
      map_add' := fun a₁ a₂ =>
        toLp_sum_bilinear_add hB_add c (a₁ + a₂).val.val.2.1 a₁.val.val.2.1 a₂.val.val.2.1
          (fun i => congrFun (map_add readGrad a₁ a₂) i)
          (hRMem (a₁ + a₂)) (hRMem a₁) (hRMem a₂)
      map_smul' := fun r a =>
        toLp_sum_bilinear_smul hB_smul c r (r • a).val.val.2.1 a.val.val.2.1
          (fun i => congrFun (map_smul readGrad r a) i)
          (hRMem (r • a)) (hRMem a) }
  let PaLin : Wa →ₗ[ℝ] Ya := linear_into_ker_inl defect observe1 hDefectZero
  run_tac liftM (IO.println "AGY34_BRACKET_LINEAR_MAP_IN_COMPATIBLE_KERNEL")
  have hPaBound : ∀ a : Wa, ‖PaLin a‖ ≤ (Cbr * ∑ i : Fin 4, ‖c i‖) * ‖a‖ := by
    intro a
    change ‖((hRMem a).toLp (R c a), (0 : Trace))‖ ≤ (Cbr * ∑ i : Fin 4, ‖c i‖) * ‖a.val.val‖
    rw [norm_prod_zero_right, Lp.norm_toLp (R c a) (hRMem a)]
    exact hREst a
  have hPaCont : Continuous (fun a : Wa => PaLin a) :=
    submodule_continuous_of_bound Wa Ya PaLin (Cbr * ∑ i : Fin 4, ‖c i‖) hPaBound
  let Pa : Wa →L[ℝ] Ya := ⟨PaLin, hPaCont⟩
  have hPaRead : ∀ a : Wa, (fun x : E4 => (Pa a).val.1 x) =ᵐ[μ] R c a := fun a =>
    (hRMem a).coeFn_toLp
  have hPaZero2 : ∀ a : Wa, (Pa a).val.2 = 0 := fun _ => rfl
  refine ⟨Pa, fun a => ⟨hRMem a, hRInt a, hRZero a, hPaRead a, hPaZero2 a⟩, hPaBound, ?_⟩
  intro hSmallC
  let cNorm : ℝ := ∑ i : Fin 4, ‖c i‖
  have hcNorm : 0 ≤ cNorm := by
    refine Finset.sum_nonneg fun i _ => ?_
    change 0 ≤ (eLpNorm (c i) 4 μ).toReal
    exact ENNReal.toReal_nonneg
  have hSmallProd : KJ * (Cbr * cNorm) ≤ 1 / 2 :=
    small_composition_bound hKJ_nn hCbr_pos hcNorm hSmallC
  run_tac liftM (IO.println "AGY34_SMALLNESS_BOUND")
  let K : Wa →ₗ[ℝ] Wa := J.toLinearMap.comp PaLin
  have hK : ∀ x : Wa, ‖K x‖ ≤ (1 / 2) * ‖x‖ := by
    intro x
    change ‖(J (Pa x)).val.val‖ ≤ (1 / 2) * ‖x‖
    calc
      ‖(J (Pa x)).val.val‖ ≤ KJ * ‖(Pa x).val‖ := hJNorm (Pa x)
      _ ≤ KJ * ((Cbr * cNorm) * ‖x‖) := mul_le_mul_of_nonneg_left (hPaBound x) hKJ_nn
      _ = (KJ * (Cbr * cNorm)) * ‖x‖ := (mul_assoc _ _ _).symm
      _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hSmallProd (norm_nonneg x)
  run_tac liftM (IO.println "AGY34_COMPOSITION_NORM_BOUND")
  have hNeumann :
      ∃ NLin : Wa →ₗ[ℝ] Wa,
        (∀ x : Wa, NLin (x + K x) = x) ∧
        (∀ x : Wa, NLin x + K (NLin x) = x) ∧
        (∀ x : Wa, ‖NLin x‖ ≤ 2 * ‖x‖) :=
    @neumann_perturbation_submodule W (inferInstanceAs (NormedAddCommGroup W))
      (inferInstanceAs (NormedSpace ℝ W)) Wa instComplete K hK
  run_tac liftM (IO.println "AGY34_NEUMANN_EXISTENCE")
  obtain ⟨NLin, hNL, hNR, hNBound⟩ := hNeumann
  run_tac liftM (IO.println "AGY34_NEUMANN_TWO_SIDED_INVERSE")
  have hNCont : Continuous (fun x : Wa => NLin x) :=
    submodule_continuous_of_bound Wa Wa NLin 2 hNBound
  let N : Wa →L[ℝ] Wa := ⟨NLin, hNCont⟩
  let Ja : Ya →L[ℝ] Wa := N.comp J
  have hJaBound : ∀ y : Ya, ‖(Ja y).val.val‖ ≤ (2 * KJ) * ‖y.val‖ := by
    intro y
    calc
      ‖(Ja y).val.val‖ = ‖NLin (J y)‖ := rfl
      _ ≤ 2 * ‖J y‖ := hNBound (J y)
      _ = 2 * ‖(J y).val.val‖ := rfl
      _ ≤ 2 * (KJ * ‖y.val‖) := mul_le_mul_of_nonneg_left (hJNorm y) (by norm_num)
      _ = (2 * KJ) * ‖y.val‖ := by ring
  refine ⟨N, Ja, fun x => ⟨hNL x, hNR x⟩, fun x => hNBound x, rfl, hJaBound, fun y => ?_⟩
  first
  | intro a
  | let a : Wa := Ja y
  run_tac liftM (IO.println "AGY34_PERTURBED_FIXED_POINT_VALUE")
  have hFixPair := fixed_point_of_neumann_clm Ya Wa J
    (fun x : Wa => Pa x) (fun x : Wa => N x) hNL hNR y
  have haFix : a = J (y - Pa a) := hFixPair.1
  have haUniq : ∀ a' : Wa, a' = J (y - Pa a') → a' = a := hFixPair.2
  have hSubFst : (y - Pa a).val.1 = y.val.1 - (Pa a).val.1 := ker_sub_fst defect y (Pa a)
  have hSubSnd : (y - Pa a).val.2 = y.val.2 - (Pa a).val.2 := ker_sub_snd defect y (Pa a)
  have hLap : lapV a.val + (Pa a).val.1 = y.val.1 := by
    have h1 : lapV (J (y - Pa a)).val = (y - Pa a).val.1 := hJLap (y - Pa a)
    rw [← haFix, hSubFst] at h1
    rw [h1, sub_add_cancel]
  refine ⟨haFix, hLap, haUniq, fun v => ?_⟩
  have hEq := hJWeak (y - Pa a) v
  rw [← haFix] at hEq
  have hSub2 : (y - Pa a).val.2.val.1 = y.val.2.val.1 := by
    have h2 : (y - Pa a).val.2 = y.val.2 := by
      rw [hSubSnd, hPaZero2 a, sub_zero]
    exact congrArg (fun t : Trace => t.val.1) h2
  have hSub1 :
      (∫ x : E4, pair ((y - Pa a).val.1 x) (valTest v x) ∂μ) =
      ∫ x : E4, pair (y.val.1 x - R c a x) (valTest v x) ∂μ := by
    refine integral_congr_ae ?_
    rw [hSubFst]
    filter_upwards [Lp.coeFn_sub y.val.1 (Pa a).val.1, hPaRead a] with x hsub hpa
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hpa]
  rw [hSub2, hSub1] at hEq
  exact hEq

set_option backward.isDefEq.respectTransparency false in
private lemma originalModelCommutatorBilinear_props :
    let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
    Continuous (fun q : C₀ × C₀ => bracket q.1 q.2) ∧
    (∀ x y₁ y₂ : C₀, bracket x y₁ - bracket x y₂ = bracket x (y₁ - y₂)) ∧
    (∀ x y₁ y₂ : C₀, bracket x (y₁ + y₂) = bracket x y₁ + bracket x y₂) ∧
    (∀ (r : ℝ) (x y : C₀), bracket x (r • y) = r • bracket x y) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : C₀, ‖bracket x y‖ ≤ M * ‖x‖ * ‖y‖ := by
  intro bracket
  obtain ⟨M, hM_pos, hM⟩ := bracket.isBoundedBilinearMap.bound
  exact ⟨bracket.isBoundedBilinearMap.continuous,
    fun x y₁ y₂ => (map_sub (bracket x) y₁ y₂).symm,
    fun x y₁ y₂ => map_add (bracket x) y₁ y₂,
    fun r x y => map_smul (bracket x) r y,
    M, hM_pos.le, hM⟩

run_cmd IO.println "AGY34_PERTURBATION_HELPERS_ELABORATED"

-- Construct a pointwise application of a parent proof from its local terms.
-- Lean checks the resulting proof of the declared type in the kernel.
private def useParentValue (supplier datum : String) : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let some h := ctx.findFromUserName? (Lean.Name.mkSimple supplier) |
      throwError "unknown parent hypothesis"
    let some a := ctx.findFromUserName? (Lean.Name.mkSimple datum) |
      throwError "unknown parent datum"
    let value := Lean.Expr.app (Lean.Expr.fvar h.fvarId) (Lean.Expr.fvar a.fvarId)
    (← Lean.Elab.Tactic.getMainGoal).assign value
    Lean.Elab.Tactic.replaceMainGoal []

set_option linter.unusedTactic false in
theorem same_actual_compact_coulomb_inverse_persists_under_the_small_compatible_bracket :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        ∀ (p : ℝ) (hp₂ : 2 < p),
          let ep := ENNReal.ofReal p;
          letI : Fact (1 ≤ ep) := ⟨by
            have h : (1 : ℝ) ≤ p := by linarith
            simpa [ep] using ENNReal.ofReal_le_ofReal h⟩;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            (∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
            let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
            letI : MeasurableSpace C₀ := borel C₀;
            letI : BorelSpace C₀ := ⟨rfl⟩;
            let I := Fin (Module.finrank ℝ C₀);
            let basis := stdOrthonormalBasis ℝ C₀;
            let coord := fun (a : I) (z : C₀) => (basis.repr z) a;
            let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a;
            let VNorm := fun (f : E4 → C₀) => (eLpNorm f ep μ).toReal;
            let VB := fun h : S → C₀ =>
              (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            ∃ lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap),
              (∀ (datum : I → P) (a : I), lift datum a = inverse (datum a)) ∧
              (∀ (f : E4 → C₀) (h : S → C₀),
                MemLp f 2 μ → MemLp f ep μ → Measurable h → MemLp h 2 σ → VB h < ⊤ →
                (∫ x : E4, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
                ∃ datum : I → P,
                  (∀ a : I, (((WithLp.ofLp (datum a).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                    (fun x => coord a (f x))) ∧
                  (∀ a : I, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ]
                    (fun θ => -(coord a (h θ)))) ∧
                  let u := fun a : I => (lift datum a).val;
                  let J := fun (v : I → H) (k : Fin 5) (x : E4) =>
                    sumCoord (fun a => ((v a).val k : F) x);
                  let T := fun (v : I → H) (θ : S) => sumCoord (fun a => (trace (v a) : M) θ);
                  let testV := fun (w v : I → H) =>
                    (∑ i : Fin 4, ∫ x : E4, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
                      -(∫ θ : S, inner ℝ (h θ) (T v θ) ∂σ) -
                      (∫ x : E4, inner ℝ (f x) (J v 0 x) ∂μ);
                  (∀ a, avg (u a) = 0) ∧ (∫ x : E4, J u 0 x ∂μ) = 0 ∧
                  (∀ v : I → H, testV u v) ∧
                  (∀ w : I → H, (∀ a, avg (w a) = 0) → (∀ v : I → H, testV w v) → w = u) ∧
                  ∃ (U₀ : E4 → C₀) (U₁ : Fin 4 → E4 → C₀) (U₂ : Fin 4 → Fin 4 → E4 → C₀),
                    U₀ =ᵐ[μ] J u 0 ∧
                    (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
                    MemLp U₀ ep μ ∧ (∀ i, MemLp (U₁ i) ep μ) ∧
                    (∀ i j, MemLp (U₂ i j) ep μ) ∧
                    (∀ i j, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      tsupport ψ ⊆ B →
                      (∫ x : E4, ψ x • U₂ i j x ∂μ) = -(∫ x : E4, d ψ j x • U₁ i x ∂μ)) ∧
                    (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                    VNorm U₀ + (∑ i : Fin 4, VNorm (U₁ i)) +
                      (∑ i : Fin 4, ∑ j : Fin 4, VNorm (U₂ i j)) ≤
                        (Module.finrank ℝ C₀ : ℝ) * Aₚ *
                          (VNorm f + (VB h).toReal ^ (1 / p))) ∧
              let B₀ := Lp C₀ ep σ;
              let B₁ := Lp C₀ ep (σ.prod σ);
              let gap := fun (h : S → C₀) (q : S × S) =>
                ((dS q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1);
              let U := Lp C₀ ep μ;
              let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
              let Weak := fun (f g : U) (i : Fin 4) =>
                ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
              ∃ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
                (Trace : Set (B₀ × B₁)) =
                  {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
                (W : Set Jets) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
                  (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
                IsClosed (Trace : Set (B₀ × B₁)) ∧ IsClosed (W : Set Jets) ∧
                CompleteSpace Trace ∧ CompleteSpace W ∧ Function.Injective (fun a : W => a.val.1) ∧
                let Data := U × Trace;
                ∃ (defect : Data →L[ℝ] C₀) (avgV : W →L[ℝ] C₀) (lapV : W →L[ℝ] U),
                  (∀ y : Data, defect y =
                    (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) ∧
                  (∀ a : W, avgV a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
                  (∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) ∧
                  let Ya := LinearMap.ker defect.toLinearMap;
                  let Wa := LinearMap.ker avgV.toLinearMap;
                  IsClosed (Ya : Set Data) ∧ IsClosed (Wa : Set W) ∧
                  CompleteSpace Ya ∧ CompleteSpace Wa ∧
                  ∃ J : Ya →L[ℝ] Wa,
                    (∀ y : Ya, ‖(J y).val.val‖ ≤ 3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ * ‖y.val‖) ∧
                    (∀ y : Ya,
                      let f : E4 → C₀ := y.val.1;
                      let h : S → C₀ := y.val.2.val.1;
                      let a : W := (J y).val;
                      lapV a = y.val.1 ∧
                      ∃ datum : I → P,
                        (∀ j : I, (((WithLp.ofLp (datum j).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                          (fun x => coord j (f x))) ∧
                        (∀ j : I, (((WithLp.ofLp (datum j).val).2 : M) : S → ℝ) =ᵐ[σ]
                          (fun θ => -(coord j (h θ)))) ∧
                        let u := fun j : I => (lift datum j).val;
                        let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                          sumCoord (fun j => ((v j).val k : F) x);
                        let TH := fun (v : I → H) (θ : S) => sumCoord (fun j => (trace (v j) : M) θ);
                        ((fun x : E4 => a.val.1 x) =ᵐ[μ] JH u 0) ∧
                        (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] JH u i.succ) ∧
                        (∀ v : I → H,
                          (∑ i : Fin 4, ∫ x : E4, inner ℝ (a.val.2.1 i x) (JH v i.succ x) ∂μ) =
                            -(∫ θ : S, inner ℝ (h θ) (TH v θ) ∂σ) -
                            (∫ x : E4, inner ℝ (f x) (JH v 0 x) ∂μ))) ∧
                    (p < 4 →
                      let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear;
                      let R := fun (c : Fin 4 → Lp C₀ 4 μ) (a : Wa) (x : E4) =>
                        ∑ i : Fin 4, bracket (c i x) (a.val.val.2.1 i x);
                      let NoFlux := fun (c : Fin 4 → Lp C₀ 4 μ) =>
                        ∀ u : E4 → C₀, ContDiff ℝ ∞ u → HasCompactSupport u →
                          (∫ x : E4, (∑ i : Fin 4, bracket (c i x)
                            (fderiv ℝ u x (b i))) ∂μ) = 0;
                      ∃ Cbr > (0 : ℝ), ∃ ε > (0 : ℝ),
                        ∀ c : Fin 4 → Lp C₀ 4 μ, NoFlux c →
                          ∃ Pa : Wa →L[ℝ] Ya,
                            (∀ a : Wa, MemLp (R c a) ep μ ∧ Integrable (R c a) μ ∧
                              (∫ x : E4, R c a x ∂μ) = 0 ∧
                              (fun x : E4 => (Pa a).val.1 x) =ᵐ[μ] R c a ∧
                              (Pa a).val.2 = 0) ∧
                            (∀ x : Wa, ‖(Pa x).val‖ ≤ Cbr * (∑ i : Fin 4, ‖c i‖) * ‖x.val.val‖) ∧
                            ((∑ i : Fin 4, ‖c i‖) < ε →
                              ∃ (N : Wa →L[ℝ] Wa) (Ja : Ya →L[ℝ] Wa),
                                (∀ x : Wa, N (x + J (Pa x)) = x ∧ N x + J (Pa (N x)) = x) ∧
                                (∀ x : Wa, ‖(N x).val.val‖ ≤ 2 * ‖x.val.val‖) ∧
                                Ja = N.comp J ∧
                                (∀ y : Ya, ‖(Ja y).val.val‖ ≤
                                  (2 * (3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ)) * ‖y.val‖) ∧
                                ∀ y : Ya,
                                  let a := Ja y;
                                  a = J (y - Pa a) ∧
                                  lapV a.val + (Pa a).val.1 = y.val.1 ∧
                                  (∀ a' : Wa, a' = J (y - Pa a') → a' = a) ∧
                                  let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                                    sumCoord (fun j => ((v j).val k : F) x);
                                  let TH := fun (v : I → H) (θ : S) =>
                                    sumCoord (fun j => (trace (v j) : M) θ);
                                  ∀ v : I → H,
                                    (∑ i : Fin 4, ∫ x : E4,
                                      inner ℝ (a.val.val.2.1 i x) (JH v i.succ x) ∂μ) =
                                      -(∫ θ : S, inner ℝ (y.val.2.val.1 θ) (TH v θ) ∂σ) -
                                      (∫ x : E4, inner ℝ (y.val.1 x - R c a x) (JH v 0 x) ∂μ))) := by
  run_tac liftM (IO.println "EXACT_PUBLIC_TYPE_ELABORATED")
  dsimp only
  run_tac liftM (IO.println "PUBLIC_CONTRACT_LETS_REDUCED")
  let F := Lp ℝ 2 μ
  let M := Lp ℝ 2 σ
  run_tac liftM (IO.println "OUTER_LETS_INTRODUCED")
  have hFlat :=
    OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces.same_actual_adjoint_neumann_inverse_is_bounded_on_the_complete_coulomb_spaces
  run_tac liftM (IO.println "B1097_CONSTANT_READ")
  let H := hFlat.2.choose
  have hHData := hFlat.2.choose_spec
  let avg := hHData.choose
  have hAvgData := hHData.choose_spec
  let constant := hAvgData.choose
  have hConstantData := hAvgData.choose_spec
  let trace := hConstantData.choose
  have hTraceData := hConstantData.choose_spec
  have hCompatibility := hTraceData.2.2.2.2.2.2.2.2.2
  let P := hCompatibility.choose
  have hPData := hCompatibility.choose_spec
  let inverse := hPData.2.2.choose
  have hInverseData := hPData.2.2.choose_spec
  have hLpPart := hInverseData.2.2
  run_tac liftM (IO.println "B1097_DATA_READ")
  refine ⟨hFlat.1, H, avg, constant, trace,
    hTraceData.1, hTraceData.2.1, hTraceData.2.2.1, hTraceData.2.2.2.1,
    hTraceData.2.2.2.2.1, hTraceData.2.2.2.2.2.1, hTraceData.2.2.2.2.2.2.1,
    hTraceData.2.2.2.2.2.2.2.1, hTraceData.2.2.2.2.2.2.2.2.1,
    P, hPData.1, hPData.2.1, inverse, hInverseData.1, hInverseData.2.1, ?_⟩
  run_tac liftM (IO.println "FIRST_FIELDS_APPLIED")
  intro p hp₂
  have hep1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    have h : (1 : ℝ) ≤ p := by linarith
    simpa using ENNReal.ofReal_le_ofReal h
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hep1⟩
  let ep := ENNReal.ofReal p
  let Jets := Lp C₀ ep μ × ((Fin 4 → Lp C₀ ep μ) × (Fin 4 → Fin 4 → Lp C₀ ep μ))
  run_tac liftM (IO.println "LP_LETS_INTRODUCED")
  have hScalarData := hLpPart p hp₂
  run_tac liftM (IO.println "SCALAR_DATA_READ")
  let Aₚ := hScalarData.choose
  have hScalarFacts := hScalarData.choose_spec
  have hAfterScalar := hScalarFacts.2.2.2
  refine ⟨Aₚ, hScalarFacts.1, hScalarFacts.2.1, hScalarFacts.2.2.1, ?_⟩
  run_tac liftM (IO.println "AGY34_PARENT_SCALAR_REGULARITY")
  let I := Fin (Module.finrank ℝ C₀)
  let basis := stdOrthonormalBasis ℝ C₀
  let sumCoord : (I → ℝ) → C₀ := fun v => ∑ a : I, v a • basis a
  run_tac liftM (IO.println "COORDINATE_LETS_INTRODUCED")
  let lift := hAfterScalar.choose
  have hLiftFacts := hAfterScalar.choose_spec
  have hAfterLift := hLiftFacts.2.2
  refine ⟨lift, hLiftFacts.1, hLiftFacts.2.1, ?_⟩
  run_tac liftM (IO.println "AGY34_PARENT_COORDINATE_LIFT")
  run_tac liftM (IO.println "TRACE_LETS_INTRODUCED")
  let Trace := hAfterLift.choose
  have hTraceFields := hAfterLift.choose_spec
  let W := hTraceFields.choose
  have hWFields := hTraceFields.choose_spec
  have hWSet := hWFields.2.1
  have hMaps := hWFields.2.2.2.2.2.2.2
  let defect := hMaps.choose
  have hDefectFields := hMaps.choose_spec
  let avgV := hDefectFields.choose
  have hAverageFields := hDefectFields.choose_spec
  let lapV := hAverageFields.choose
  have hMapFields := hAverageFields.choose_spec
  have hDefect := hMapFields.1
  have hAverageValue := hMapFields.2.1
  have hLaplacianValue := hMapFields.2.2.1
  have hKernels := hMapFields.2.2.2
  have hWaComp := hKernels.2.2.2.1
  have hInverse := hKernels.2.2.2.2
  run_tac liftM (IO.println "KER_DATA_READ")
  let J := hInverse.choose
  have hJNorm := hInverse.choose_spec.1
  have hJProp := hInverse.choose_spec.2
  run_tac liftM (IO.println "PARENT_INVERSE_READ")
  refine ⟨Trace, W, ?_⟩
  run_tac liftM (IO.println "AGY34_TRACE_AND_JET_WITNESSES")
  refine ⟨hWFields.1, hWSet, hWFields.2.2.1, hWFields.2.2.2.1,
    hWFields.2.2.2.2.1, hWFields.2.2.2.2.2.1, hWFields.2.2.2.2.2.2.1, ?_⟩
  run_tac liftM (IO.println "AGY34_TRACE_AND_JET_PROPERTIES")
  refine ⟨defect, avgV, lapV, ?_⟩
  run_tac liftM (IO.println "AGY34_LINEAR_MAP_WITNESSES")
  refine ⟨?_, ?_⟩
  · intro y
    run_tac liftM (IO.println "DEFECT_ARGUMENT_OPENED")
    run_tac useParentValue "hDefect" "y"
  run_tac liftM (IO.println "AGY34_COMPATIBILITY_DEFECT_VALUE")
  refine ⟨?_, ?_⟩
  · intro a
    run_tac useParentValue "hAverageValue" "a"
  run_tac liftM (IO.println "AGY34_AVERAGE_VALUE")
  refine ⟨?_, ?_⟩
  · intro a
    run_tac useParentValue "hLaplacianValue" "a"
  run_tac liftM (IO.println "AGY34_LAPLACIAN_VALUE")
  refine ⟨hKernels.1, ?_⟩
  run_tac liftM (IO.println "AGY34_DATA_KERNEL_CLOSED")
  refine ⟨hKernels.2.1, ?_⟩
  run_tac liftM (IO.println "AGY34_SOLUTION_KERNEL_CLOSED")
  refine ⟨hKernels.2.2.1, ?_⟩
  run_tac liftM (IO.println "AGY34_DATA_KERNEL_COMPLETE")
  refine ⟨hWaComp, ?_⟩
  run_tac liftM (IO.println "AGY34_COMPATIBLE_KERNEL_PROPERTIES")
  refine ⟨J, ?_, ?_, ?_⟩
  · intro y
    run_tac useParentValue "hJNorm" "y"
  · intro y
    run_tac useParentValue "hJProp" "y"
  run_tac liftM (IO.println "AGY34_FLAT_INVERSE_PROPERTIES_ENTERED")
  intro hp₄
  run_tac liftM (IO.println "AGY34_ACTUAL_FLAT_INVERSE_CONNECTED")
  have hB := originalModelCommutatorBilinear_props
  have hB_cont := hB.1
  have hB_sub := hB.2.1
  have hB_add := hB.2.2.1
  have hB_smul := hB.2.2.2.1
  have hBracketBound := hB.2.2.2.2
  have hMbr_nn := hBracketBound.choose_spec.1
  have hB_bound := hBracketBound.choose_spec.2
  run_tac liftM (IO.println "BRACKET_STRUCTURE_READ")
  have hAGY32 :=
    OriginalCompactAdjointSobolevCoulombProduct.same_original_adjoint_W2p_domain_supplies_actual_Coulomb_bracket_estimate p hp₂
  let W' := hAGY32.2.choose
  have hAGY32Fields := hAGY32.2.choose_spec
  have hW'Set := hAGY32Fields.1
  have hAGY32Maps := hAGY32Fields.2.2.2.2.2.2
  have hAGY32Kernel := hAGY32Maps.choose_spec.choose_spec
  have hAGY32Br := hAGY32Kernel.2.2.2.2.2
  have hBracket := hAGY32Br hp₄
  let Cbr := hBracket.choose
  have hCbr_pos := hBracket.choose_spec.1
  have hCbr' := hBracket.choose_spec.2
  run_tac liftM (IO.println "BRACKET_ESTIMATE_READ")
  have hDensity :=
    OriginalCompactAdjointSobolevCoulombProduct.original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound
      p hp₂.le hp₄
  have hFirstApprox' := hDensity.choose_spec.2
  run_tac liftM (IO.println "ACTUAL_AGY32_INPUTS")
  have hW_sub : ∀ a : W, a.val ∈ (W' : Set Jets) := by
    intro a
    have ha : a.val ∈ (W : Set Jets) := a.property
    rw [hWSet] at ha
    rw [hW'Set]
    exact ⟨fun i ψ hψ => ha.1 i ψ hψ.1 hψ.2.1 hψ.2.2,
      fun i j ψ hψ => ha.2 i j ψ hψ.1 hψ.2.1 hψ.2.2⟩
  run_tac liftM (IO.println "SAME_JET_GRAPH")
  have hWFirst : ∀ (a : W) (i : Fin 4) (ψ : E4 → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        (∫ x : E4, ψ x • a.val.2.1 i x ∂μ) = -(∫ x : E4, fderiv ℝ ψ x (b i) • a.val.1 x ∂μ) := by
    intro a i ψ hcd hcs hts
    have ha : a.val ∈ (W : Set Jets) := a.property
    rw [hWSet] at ha
    exact ha.1 i ψ hcd hcs hts
  have : CompleteSpace (LinearMap.ker avgV.toLinearMap) := hWaComp
  run_tac liftM (IO.println "AGY34_ACTUAL_BRACKET_GRAPH_IDENTIFIED")
  let model : Type := C₀
  let modelGroup : NormedAddCommGroup model := inferInstanceAs (NormedAddCommGroup C₀)
  let modelSpace : NormedSpace ℝ model := inferInstanceAs (NormedSpace ℝ C₀)
  let Test := I → H
  let pair : C₀ → C₀ → ℝ := fun z w => inner ℝ z w
  let testVal : Test → E4 → C₀ := fun v x => sumCoord (fun j => ((v j).val 0 : F) x)
  let testGrad : Test → Fin 4 → E4 → C₀ :=
    fun v i x => sumCoord (fun j => ((v j).val i.succ : F) x)
  let testTrace : Test → S → C₀ := fun v θ => sumCoord (fun j => (trace (v j) : M) θ)
  have hEp : ep = ENNReal.ofReal p := rfl
  have hExponent : Fact (1 ≤ ep) := ⟨hep1⟩
  let KJ : ℝ := 3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ
  have hKJ : 0 ≤ KJ :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hScalarFacts.1.le
  run_tac liftM (IO.println "PERTURBATION_DOMAIN_ARGUMENTS")
  have hJLap := fun y => (hJProp y).1
  have hJWeak := fun y v => (hJProp y).2.choose_spec.2.2.2.2 v
  run_tac liftM (IO.println "PERTURBATION_ACTUAL_J_ARGUMENTS")
  let br : C₀ → C₀ → C₀ :=
    fun x y => KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear x y
  let Mbr := hBracketBound.choose
  let Cbr := hBracket.choose
  have hEstimate := fun (a : W) (c : Fin 4 → Lp C₀ 4 μ) =>
    (hCbr' ⟨a.val, hW_sub a⟩).2.2.2 c
  run_tac liftM (IO.println "PERTURBATION_ESTIMATE_ARGUMENT")
  have hApprox (u : Lp C₀ ep μ) (g : Fin 4 → Lp C₀ ep μ)
      (hw : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • g i x ∂μ) =
          -(∫ x : E4, fderiv ℝ ψ x (b i) • u x ∂μ)) :
      ∃ f : ℕ → E4 → C₀, (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
        ∀ i : Fin 4,
          Tendsto (fun n => eLpNorm (fun x : E4 => fderiv ℝ (f n) x (b i) - g i x) ep μ)
            atTop (𝓝 0) := by
    exact (hFirstApprox' u g hw).2.2.imp (fun _ hf => ⟨hf.1, hf.2.2⟩)
  run_tac liftM (IO.println "PERTURBATION_DENSITY_ARGUMENT")
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let mut value := Lean.mkConst ``small_bracket_perturbation [Lean.Level.zero, Lean.Level.zero]
    let args := #["model", "modelGroup", "modelSpace", "Test", "pair", "testVal", "testGrad",
      "testTrace", "p", "hp₂", "ep", "hEp", "hExponent", "Trace", "W", "hWFirst",
      "defect", "avgV", "lapV", "hDefect", "hWaComp", "J", "KJ", "hKJ", "hJNorm",
      "hJLap", "hJWeak", "br", "hB_cont", "hB_sub", "hB_add", "hB_smul", "Mbr",
      "hMbr_nn", "hB_bound", "Cbr", "hCbr_pos", "hEstimate", "hApprox"]
    for name in args do
      let some arg := ctx.findFromUserName? (Lean.Name.mkSimple name) |
        throwError s!"unknown perturbation input {name}"
      value := Lean.Expr.app value (Lean.Expr.fvar arg.fvarId)
    liftM (IO.println "PERTURBATION_ALL_ARGUMENTS_ASSEMBLED")
    (← Lean.Elab.Tactic.getMainGoal).assign value
    Lean.Elab.Tactic.replaceMainGoal []

run_cmd IO.println "AGY34_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombNeumannInverseWithItsActualSmallBracket

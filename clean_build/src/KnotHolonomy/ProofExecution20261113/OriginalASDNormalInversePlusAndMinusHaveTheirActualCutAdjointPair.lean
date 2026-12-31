import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsFullCylinderOppositeDriftGreenFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalInversePlusAndMinusHaveTheirActualCutAdjointPair

universe u

private abbrev TimeLp (V : Type u) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 (volume : Measure ℝ)

private def bumpShape (t : ℝ) : ℝ :=
  Real.smoothTransition (2 + t) * Real.smoothTransition (2 - t)

private lemma bumpShape_contDiff : ContDiff ℝ ∞ bumpShape :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma bumpShape_nonneg (t : ℝ) : 0 ≤ bumpShape t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bumpShape_le_one (t : ℝ) : bumpShape t ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (2 + t)
  have h2 := Real.smoothTransition.le_one (2 + t)
  have h3 := Real.smoothTransition.nonneg (2 - t)
  have h4 := Real.smoothTransition.le_one (2 - t)
  dsimp [bumpShape]
  nlinarith

private lemma bumpShape_support_subset : Function.support bumpShape ⊆ Set.Icc (-2 : ℝ) 2 := by
  intro t ht
  simp only [Function.mem_support, ne_eq] at ht
  constructor
  · exact not_lt.mp fun hlt => ht <| by
      simp [bumpShape, Real.smoothTransition.zero_of_nonpos (show 2 + t ≤ 0 by linarith)]
  · exact not_lt.mp fun hlt => ht <| by
      simp [bumpShape, Real.smoothTransition.zero_of_nonpos (show 2 - t ≤ 0 by linarith)]

private lemma bumpShape_scaled_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (fun t : ℝ => bumpShape (t / ((n : ℝ) + 1))) :=
  bumpShape_contDiff.comp (contDiff_id.div_const ((n : ℝ) + 1))

private lemma bumpShape_scaled_hasCompactSupport (n : ℕ) :
    HasCompactSupport (fun t : ℝ => bumpShape (t / ((n : ℝ) + 1))) := by
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -2 * ((n : ℝ) + 1)) (b := 2 * ((n : ℝ) + 1))) ?_
  intro t ht
  have hmem : t / ((n : ℝ) + 1) ∈ Set.Icc (-2 : ℝ) 2 := bumpShape_support_subset ht
  exact ⟨(le_div_iff₀ ha).mp hmem.1, (div_le_iff₀ ha).mp hmem.2⟩

private lemma conj_normalSymbol (δ : ℝ) (freq : Bool → ℕ → ℝ) (e : Bool) (a : ℝ × ℕ) :
    (starRingEnd ℂ) (normalSymbol δ freq e a) = normalSymbol (-δ) freq e a := by
  have hShift : normalShift (-δ) e = -normalShift δ e := by
    cases e <;> simp [normalShift]
  dsimp only [normalSymbol]
  rw [hShift]
  simp only [map_sub, map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  ring

private lemma fourier_operator_unique {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    {A C : TimeLp V →L[ℂ] TimeLp V} {m : ℝ × ℕ → ℂ}
    (hA : ∀ f : TimeLp V, (fun a => scalarFourierModes b (A f) a) =ᵐ[ScalarModeMeasure]
      fun a => m a * scalarFourierModes b f a)
    (hC : ∀ f : TimeLp V, (fun a => scalarFourierModes b (C f) a) =ᵐ[ScalarModeMeasure]
      fun a => m a * scalarFourierModes b f a) :
    A = C := by
  ext f : 1
  exact (scalarFourierModes b).injective (Lp.ext ((hA f).trans (hC f).symm))

private lemma opNorm_le_of_ae_real_smul {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    {M : TimeLp V →L[ℂ] TimeLp V} {φ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ f, (fun t : ℝ => M f t) =ᵐ[(volume : Measure ℝ)] fun t => (φ t : ℂ) • f t)
    (hφ : ∀ t : ℝ, |φ t| ≤ K) :
    ‖M‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound M hK (fun f => ?_)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hM f] with t ht
  rw [ht, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hφ t) (norm_nonneg _)

private lemma real_mul_self_adjoint {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    {M : TimeLp V →L[ℂ] TimeLp V} {φ : ℝ → ℝ}
    (hM : ∀ f, (fun t : ℝ => M f t) =ᵐ[(volume : Measure ℝ)] fun t => (φ t : ℂ) • f t) :
    M.adjoint = M := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff M M).mpr
  intro x y
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hM x, hM y] with t hx hy
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

private lemma strong_sandwich_tendsto {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ → E →L[ℂ] E} (hM_norm : ∀ n, ‖M n‖ ≤ 1)
    (hM_strong : ∀ x : E, Tendsto (fun n => M n x) atTop (𝓝 x))
    (R : E →L[ℂ] E) (f : E) :
    Tendsto (fun n => (M n).comp (R.comp (M n)) f) atTop (𝓝 (R f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => ‖R‖ * ‖M n f - f‖) atTop (𝓝 0) := by
    have hf := tendsto_iff_norm_sub_tendsto_zero.mp (hM_strong f)
    simpa using (tendsto_const_nhds (x := ‖R‖)).mul hf
  have h2 : Tendsto (fun n => ‖M n (R f) - R f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hM_strong (R f))
  have hsum : Tendsto (fun n => ‖R‖ * ‖M n f - f‖ + ‖M n (R f) - R f‖) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hsum
  have hsplit : (M n).comp (R.comp (M n)) f - R f =
      M n (R (M n f - f)) + (M n (R f) - R f) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [hsplit]
  have hterm : ‖M n (R (M n f - f))‖ ≤ ‖R‖ * ‖M n f - f‖ := by
    calc
      ‖M n (R (M n f - f))‖ ≤ ‖M n‖ * ‖R (M n f - f)‖ :=
        ContinuousLinearMap.le_opNorm (M n) _
      _ ≤ 1 * ‖R (M n f - f)‖ :=
        mul_le_mul_of_nonneg_right (hM_norm n) (norm_nonneg _)
      _ = ‖R (M n f - f)‖ := one_mul _
      _ ≤ ‖R‖ * ‖M n f - f‖ := ContinuousLinearMap.le_opNorm R _
  exact (norm_add_le _ _).trans (add_le_add hterm le_rfl)

run_cmd IO.println "AGY38_HELPERS_CHECKED"

/-- Construct the actual ±δ normal inverses, their adjoint relation, and compact double-cutoffs. -/
theorem the_same_original_rc_normal_inverse_gives_the_actual_opposite_weight_and_compact_cut_adjoint :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
    (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (δ : ℝ) (T0 Tt Ttt Tww B : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
      let κ := normalShift δ e;
      let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
      let ψ : ℝ → ℝ := fun t => Real.smoothTransition (2 + t) * Real.smoothTransition (2 - t);
      let χ := fun (n : ℕ) (t : ℝ) => ψ (t / ((n : ℝ) + 1));
      ∀ γ : ℝ, 0 < δ → δ < γ →
        (∀ j : ℕ, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) →
        let σp := normalSymbol δ freq e;
        let σm := normalSymbol (-δ) freq e;
        ∃ C > (0 : ℝ), (∀ a, q a ≤ C * ‖σp a‖ ∧ q a ≤ C * ‖σm a‖) ∧
        ∃ (Ip Im : L →L[ℂ] L),
          Ip.comp B = ContinuousLinearMap.id ℂ L ∧ B.comp Ip = ContinuousLinearMap.id ℂ L ∧
          Im.comp Bo = ContinuousLinearMap.id ℂ L ∧ Bo.comp Im = ContinuousLinearMap.id ℂ L ∧
          Ip.adjoint = Im ∧ ‖Ip‖ ≤ C ∧ ‖Im‖ ≤ C ∧
          (∀ f : L, (fun a => F (Ip f) a) =ᵐ[ScalarModeMeasure]
            fun a => ((q a : ℂ) / σp a) * F f a) ∧
          (∀ f : L, (fun a => F (Im f) a) =ᵐ[ScalarModeMeasure]
            fun a => ((q a : ℂ) / σm a) * F f a) ∧
          let Rp := T0.comp Ip;
          let Rm := T0.comp Im;
          (∀ f : L, (fun a => F (Rp f) a) =ᵐ[ScalarModeMeasure]
            fun a => (σp a)⁻¹ * F f a) ∧
          (∀ f : L, (fun a => F (Rm f) a) =ᵐ[ScalarModeMeasure]
            fun a => (σm a)⁻¹ * F f a) ∧
          Rp.adjoint = Rm ∧ ‖Rp‖ ≤ C * ‖T0‖ ∧ ‖Rm‖ ≤ C * ‖T0‖ ∧
          ∃ M : ℕ → L →L[ℂ] L,
            (∀ n f, (fun t : ℝ => M n f t) =ᵐ[dt] fun t => (χ n t : ℂ) • f t) ∧
            (∀ n, (M n).adjoint = M n ∧ ‖M n‖ ≤ 1 ∧ IsCompactOperator ((M n).comp T0)) ∧
            let Cp := fun n => (M n).comp (Rp.comp (M n));
            let Cm := fun n => (M n).comp (Rm.comp (M n));
            (∀ n, (Cp n).adjoint = Cm n ∧ IsCompactOperator (Cp n) ∧ IsCompactOperator (Cm n)) ∧
            ∀ f : L,
              Tendsto (fun n => Cp n f) atTop (𝓝 (Rp f)) ∧
              Tendsto (fun n => Cm n f) atTop (𝓝 (Rm f)) := by
  intro V _ _ _ b freq e TB hTB hFreq hFinite dt L F q τ ang δ T0 Tt Ttt Tww B h0 ht htt hww hB
    κ Bo ψ χ γ hδ hδγ hGap σp σm
  obtain ⟨M, _, _, hM_val, _, _, _, _, hM_strong, hT0_adj, hB_adj, _⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsFullCylinderOppositeDriftGreenFormula.same_actual_normal_inverse_has_full_cylinder_green_and_opposite_drift_adjoint
      V b freq e TB hTB hFreq hFinite δ T0 Tt Ttt Tww B h0 ht htt hww hB
  have hBo : ∀ g : L, (fun a => F (Bo g) a) =ᵐ[ScalarModeMeasure]
      fun a => (σm a / (q a : ℂ)) * F g a :=
    (KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualCutoffOppositeDriftGreenFormula.same_actual_normal_inverse_has_cutoff_Green_identity_with_opposite_drift_and_compact_defect
      V b freq e TB hTB hFreq hFinite δ T0 Tt Ttt Tww B h0 ht htt hww hB).1
  have hτ_meas : Measurable τ := measurable_const.mul measurable_fst
  have hang_meas : Measurable ang :=
    measurable_from_prod_countable_left fun _ => by
      dsimp only [ang]
      exact measurable_const
  obtain ⟨_, C, hC, hCp, Ip, hIpB, hBIp, hIp_val, hIp_norm_raw⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient.original_rc_shifted_scalar_symbol_gives_the_literal_two_sided_normal_inverse
      (ℝ × ℕ) ScalarModeMeasure L L e τ ang γ δ hτ_meas hang_meas hδ hδγ
      (fun a => hGap a.2) F F B hB
  have hIp_val' : ∀ f : L, (fun a => F (Ip f) a) =ᵐ[ScalarModeMeasure]
      fun a => ((q a : ℂ) / σp a) * F f a := hIp_val
  have hB_adj' : B.adjoint = Bo := hB_adj
  have hNorm_sym (a : ℝ × ℕ) : ‖σm a‖ = ‖σp a‖ := by
    rw [show σm a = (starRingEnd ℂ) (σp a) from (conj_normalSymbol δ freq e a).symm,
      RCLike.norm_conj]
  have hC_both (a : ℝ × ℕ) : q a ≤ C * ‖σp a‖ ∧ q a ≤ C * ‖σm a‖ := by
    refine ⟨hCp a, ?_⟩
    rw [hNorm_sym a]
    exact hCp a
  let U := (Lp.fourierTransformₗᵢ ℝ V).trans (jointModeEquiv b)
  have hFn : ‖F.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact (U.norm_map x).le
  have hFsn : ‖F.symm.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      rw [one_mul]
      exact (U.symm.norm_map y).le
  have hIp_norm : ‖Ip‖ ≤ C := by
    have hFn_nn := ContinuousLinearMap.opNorm_nonneg F.toContinuousLinearMap
    calc
      ‖Ip‖ ≤ ‖F.symm.toContinuousLinearMap‖ * C * ‖F.toContinuousLinearMap‖ := hIp_norm_raw
      _ ≤ 1 * C * ‖F.toContinuousLinearMap‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFsn hC.le) hFn_nn
      _ = C * ‖F.toContinuousLinearMap‖ := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hFn hC.le
      _ = C := mul_one C
  let Im : L →L[ℂ] L := Ip.adjoint
  have hIp_adj : Ip.adjoint = Im := rfl
  have hIm_norm : ‖Im‖ ≤ C := by
    dsimp only [Im]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hIp_norm
  have hImBo : Im.comp Bo = ContinuousLinearMap.id ℂ L := by
    dsimp only [Im]
    rw [← hB_adj', ← ContinuousLinearMap.adjoint_comp, hBIp, ContinuousLinearMap.adjoint_id]
  have hBoIm : Bo.comp Im = ContinuousLinearMap.id ℂ L := by
    dsimp only [Im]
    rw [← hB_adj', ← ContinuousLinearMap.adjoint_comp, hIpB, ContinuousLinearMap.adjoint_id]
  have hq_ne (a : ℝ × ℕ) : (q a : ℂ) ≠ 0 := by
    exact_mod_cast (normalWeight_pos freq e a).ne'
  have hσm_ne (a : ℝ × ℕ) : σm a ≠ 0 := by
    intro hz
    have hle := (hC_both a).2
    rw [hz, norm_zero, mul_zero] at hle
    exact not_le.mpr (normalWeight_pos freq e a) hle
  have hIm_val (f : L) :
      (fun a => F (Im f) a) =ᵐ[ScalarModeMeasure] fun a => ((q a : ℂ) / σm a) * F f a := by
    have hBoIm_f : Bo (Im f) = f := congrArg (fun A : L →L[ℂ] L => A f) hBoIm
    filter_upwards [hBo (Im f)] with a ha
    rw [hBoIm_f] at ha
    have hmul := congrArg (fun z : ℂ => ((q a : ℂ) / σm a) * z) ha
    have hcancel : ((q a : ℂ) / σm a) * (σm a / (q a : ℂ) * F (Im f) a) = F (Im f) a := by
      field_simp [hσm_ne a, hq_ne a]
    rw [hcancel] at hmul
    exact hmul.symm
  refine ⟨C, hC, hC_both, Ip, Im, hIpB, hBIp, hImBo, hBoIm, hIp_adj, hIp_norm, hIm_norm,
    hIp_val', hIm_val, ?_⟩
  intro Rp Rm
  have hRp_val (f : L) :
      (fun a => F (Rp f) a) =ᵐ[ScalarModeMeasure] fun a => (σp a)⁻¹ * F f a := by
    filter_upwards [h0 (Ip f), hIp_val' f] with a h0a hIpa
    change F (T0 (Ip f)) a = _
    rw [h0a, hIpa, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hq_ne a), one_mul]
  have hRm_val (f : L) :
      (fun a => F (Rm f) a) =ᵐ[ScalarModeMeasure] fun a => (σm a)⁻¹ * F f a := by
    filter_upwards [h0 (Im f), hIm_val f] with a h0a hIma
    change F (T0 (Im f)) a = _
    rw [h0a, hIma, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hq_ne a), one_mul]
  have hComm_Im_T0 : Im.comp T0 = T0.comp Im := by
    apply fourier_operator_unique b (m := fun a => (σm a)⁻¹)
    · intro f
      filter_upwards [hIm_val (T0 f), h0 f] with a hIma h0a
      change F (Im (T0 f)) a = _
      rw [hIma, h0a, div_eq_mul_inv, ← mul_assoc]
      have h1 : (q a : ℂ) * (σm a)⁻¹ * (q a : ℂ)⁻¹ = (σm a)⁻¹ := by
        rw [mul_comm (q a : ℂ), mul_assoc, mul_inv_cancel₀ (hq_ne a), mul_one]
      rw [h1]
    · exact hRm_val
  have hRp_adj : Rp.adjoint = Rm := by
    dsimp only [Rp, Rm]
    rw [ContinuousLinearMap.adjoint_comp, hT0_adj, hIp_adj, hComm_Im_T0]
  have hRp_norm : ‖Rp‖ ≤ C * ‖T0‖ := by
    have h1 := ContinuousLinearMap.opNorm_comp_le T0 Ip
    have h2 := ContinuousLinearMap.opNorm_nonneg T0
    nlinarith [h1, h2, hIp_norm]
  have hRm_norm : ‖Rm‖ ≤ C * ‖T0‖ := by
    have h1 := ContinuousLinearMap.opNorm_comp_le T0 Im
    have h2 := ContinuousLinearMap.opNorm_nonneg T0
    nlinarith [h1, h2, hIm_norm]
  obtain ⟨D0, _, _, _, hD0, _, _, hCutB1134⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets.the_same_modal_normal_domain_has_compact_localized_order_zero_and_one_time_jets
      V b freq e hFinite
  have hD0_eq : T0 = D0 := fourier_operator_unique b h0 hD0
  have hM_props (n : ℕ) :
      (M n).adjoint = M n ∧ ‖M n‖ ≤ 1 ∧ IsCompactOperator ((M n).comp T0) := by
    refine ⟨real_mul_self_adjoint (hM_val n), ?_, ?_⟩
    · refine opNorm_le_of_ae_real_smul zero_le_one (hM_val n) (fun t => ?_)
      change |bumpShape (t / ((n : ℝ) + 1))| ≤ 1
      rw [abs_of_nonneg (bumpShape_nonneg _)]
      exact bumpShape_le_one _
    · obtain ⟨M', hM'_val, hM'_comp, _⟩ :=
        hCutB1134 (χ n) (bumpShape_scaled_contDiff n) (bumpShape_scaled_hasCompactSupport n)
      have hM_eq : M n = M' := by
        ext f : 1
        exact Lp.ext ((hM_val n f).trans (hM'_val f).symm)
      rw [hM_eq, hD0_eq]
      exact hM'_comp
  refine ⟨hRp_val, hRm_val, hRp_adj, hRp_norm, hRm_norm, M, hM_val, hM_props, ?_⟩
  intro Cp Cm
  refine ⟨fun n => ⟨?_, ?_, ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · dsimp only [Cp, Cm]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      (hM_props n).1, hRp_adj, ContinuousLinearMap.comp_assoc]
  · have hEq : Cp n = ((M n).comp T0).comp (Ip.comp (M n)) := by
      ext x : 1
      rfl
    rw [hEq]
    exact (hM_props n).2.2.comp_clm (Ip.comp (M n))
  · have hEq : Cm n = ((M n).comp T0).comp (Im.comp (M n)) := by
      ext x : 1
      rfl
    rw [hEq]
    exact (hM_props n).2.2.comp_clm (Im.comp (M n))
  · exact strong_sandwich_tendsto (fun n => (hM_props n).2.1) hM_strong Rp f
  · exact strong_sandwich_tendsto (fun n => (hM_props n).2.1) hM_strong Rm f

run_cmd IO.println "AGY38_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalInversePlusAndMinusHaveTheirActualCutAdjointPair

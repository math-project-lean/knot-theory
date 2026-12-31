import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualCutoffOppositeDriftGreenFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsFullCylinderOppositeDriftGreenFormula

universe u

private abbrev TimeLp (V : Type u) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 (volume : Measure ℝ)

private def bumpShape (t : ℝ) : ℝ :=
  Real.smoothTransition (2 + t) * Real.smoothTransition (2 - t)

private lemma smooth_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (deriv φ) :=
  (contDiff_succ_iff_deriv.1 (show ContDiff ℝ ((∞ : ℕ∞ω) + 1) φ by simpa using hφ)).2.2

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

private lemma bumpShape_eq_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : bumpShape t = 1 := by
  have h1 : 1 ≤ 2 + t := by linarith [(abs_le.mp ht).1]
  have h2 : 1 ≤ 2 - t := by linarith [(abs_le.mp ht).2]
  simp [bumpShape, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

private lemma bumpShape_support_subset : Function.support bumpShape ⊆ Set.Icc (-2 : ℝ) 2 := by
  intro t ht
  simp only [Function.mem_support, ne_eq] at ht
  constructor
  · exact not_lt.mp fun hlt => ht <| by
      simp [bumpShape, Real.smoothTransition.zero_of_nonpos (show 2 + t ≤ 0 by linarith)]
  · exact not_lt.mp fun hlt => ht <| by
      simp [bumpShape, Real.smoothTransition.zero_of_nonpos (show 2 - t ≤ 0 by linarith)]

private lemma bumpShape_hasCompactSupport : HasCompactSupport bumpShape :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc bumpShape_support_subset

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

private lemma deriv_bumpShape_scaled (n : ℕ) (t : ℝ) :
    deriv (fun s : ℝ => bumpShape (s / ((n : ℝ) + 1))) t =
      deriv bumpShape (t / ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
  have hlin : HasDerivAt (fun s : ℝ => s / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) t :=
    (hasDerivAt_id t).div_const ((n : ℝ) + 1)
  have hd : HasDerivAt bumpShape (deriv bumpShape (t / ((n : ℝ) + 1))) (t / ((n : ℝ) + 1)) :=
    (bumpShape_contDiff.differentiable (by simp) (t / ((n : ℝ) + 1))).hasDerivAt
  have hcomp : HasDerivAt (bumpShape ∘ fun s : ℝ => s / ((n : ℝ) + 1))
      (deriv bumpShape (t / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1))) t :=
    HasDerivAt.comp t hd hlin
  change deriv (bumpShape ∘ fun s : ℝ => s / ((n : ℝ) + 1)) t = _
  rw [hcomp.deriv, mul_one_div]

private lemma deriv2_bumpShape_scaled (n : ℕ) (t : ℝ) :
    deriv (deriv (fun s : ℝ => bumpShape (s / ((n : ℝ) + 1)))) t =
      deriv (deriv bumpShape) (t / ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2 := by
  have hfun : deriv (fun s : ℝ => bumpShape (s / ((n : ℝ) + 1))) =
      fun s => deriv bumpShape (s / ((n : ℝ) + 1)) / ((n : ℝ) + 1) :=
    funext (deriv_bumpShape_scaled n)
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ => s / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) t :=
    (hasDerivAt_id t).div_const ((n : ℝ) + 1)
  have hψ1 : ContDiff ℝ ∞ (deriv bumpShape) := smooth_deriv bumpShape_contDiff
  have hd : HasDerivAt (deriv bumpShape)
      (deriv (deriv bumpShape) (t / ((n : ℝ) + 1))) (t / ((n : ℝ) + 1)) :=
    (hψ1.differentiable (by simp) (t / ((n : ℝ) + 1))).hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => deriv bumpShape (s / ((n : ℝ) + 1)) / ((n : ℝ) + 1))
      ((deriv (deriv bumpShape) (t / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1))) / ((n : ℝ) + 1)) t :=
    (hd.comp t hlin).div_const ((n : ℝ) + 1)
  rw [hcomp.deriv, mul_one_div, div_div, ← sq]

private lemma bumpShape_scaled_eventually_one (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, bumpShape (t / ((n : ℝ) + 1)) = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : |t| ≤ (n : ℝ) + 1 := by
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  apply bumpShape_eq_one_of_abs_le_one
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact hle

private lemma exists_nonneg_bound_of_compact_continuous {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hcomp : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |φ s| ≤ C := by
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuous hcont
  refine ⟨max C0 0, le_max_right _ _, fun s => ?_⟩
  have hs : |φ s| ≤ C0 := by simpa [Real.norm_eq_abs] using hC0 s
  exact hs.trans (le_max_left _ _)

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

private lemma lp_norm_sq_eq_integral_norm_sq {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (x : TimeLp V) :
    ‖x‖ ^ 2 = ∫ t : ℝ, ‖x t‖ ^ 2 ∂(volume : Measure ℝ) := by
  have hre (z : ℝ) : Complex.reCLM (z : ℂ) = z := Complex.ofReal_re z
  have hself : Complex.reCLM (inner ℂ x x) = ‖x‖ ^ 2 := by
    have h1 : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      simp
    rw [h1, hre]
  rw [← hself, L2.inner_def,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) x x)]
  congr 1
  funext t
  have ht : inner ℂ (x t) (x t) = ((‖x t‖ ^ 2 : ℝ) : ℂ) := by
    simp
  rw [ht, hre]

private lemma tendsto_cutoff_strong {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    {M0 : ℕ → TimeLp V →L[ℂ] TimeLp V}
    (hM0 : ∀ n f, (fun t : ℝ => M0 n f t) =ᵐ[(volume : Measure ℝ)]
      fun t => (bumpShape (t / ((n : ℝ) + 1)) : ℂ) • f t)
    (f : TimeLp V) :
    Tendsto (fun n => M0 n f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let G : ℕ → ℝ → ℝ := fun n t => (1 - bumpShape (t / ((n : ℝ) + 1))) ^ 2 * ‖f t‖ ^ 2
  have hEq (n : ℕ) : ‖M0 n f - f‖ ^ 2 = ∫ t : ℝ, G n t ∂(volume : Measure ℝ) := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (M0 n f) f, hM0 n f] with t hsub hm
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hm]
    have hsmul : (bumpShape (t / ((n : ℝ) + 1)) : ℂ) • f t - f t =
        ((bumpShape (t / ((n : ℝ) + 1)) - 1 : ℝ) : ℂ) • f t := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [G]
    ring
  have hBoundInt : Integrable (fun t : ℝ => ‖f t‖ ^ 2) (volume : Measure ℝ) :=
    (Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hMeas (n : ℕ) : AEStronglyMeasurable (G n) (volume : Measure ℝ) := by
    have hcont : Continuous (fun t : ℝ => (1 - bumpShape (t / ((n : ℝ) + 1))) ^ 2) :=
      (continuous_const.sub (bumpShape_scaled_contDiff n).continuous).pow 2
    exact hcont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).norm.pow 2)
  have hDom (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), ‖G n t‖ ≤ ‖f t‖ ^ 2 := by
    refine Eventually.of_forall fun t => ?_
    have h0 : 0 ≤ bumpShape (t / ((n : ℝ) + 1)) := bumpShape_nonneg _
    have h1 : bumpShape (t / ((n : ℝ) + 1)) ≤ 1 := bumpShape_le_one _
    have hsq0 : 0 ≤ (1 - bumpShape (t / ((n : ℝ) + 1))) ^ 2 := sq_nonneg _
    have hsq1 : (1 - bumpShape (t / ((n : ℝ) + 1))) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsq0 (sq_nonneg _))]
    nlinarith [sq_nonneg ‖f t‖]
  have hLim : ∀ᵐ t ∂(volume : Measure ℝ), Tendsto (fun n => G n t) atTop (𝓝 0) := by
    refine Eventually.of_forall fun t => ?_
    have hev : ∀ᶠ n : ℕ in atTop, G n t = 0 := by
      filter_upwards [bumpShape_scaled_eventually_one t] with n hn
      simp [G, hn]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hIntZero : Tendsto (fun n => ∫ t : ℝ, G n t ∂(volume : Measure ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun t => ‖f t‖ ^ 2)
      hMeas hBoundInt hDom hLim
  have hSqZero : Tendsto (fun n => ‖M0 n f - f‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hEq] using hIntZero
  have hSqrt : Tendsto (fun n => Real.sqrt (‖M0 n f - f‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hSqZero
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hSqrt

private lemma fourier_adjoint_eq {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (b : HilbertBasis ℕ ℂ V)
    {A A' : TimeLp V →L[ℂ] TimeLp V} {m : ℝ × ℕ → ℂ}
    (hA : ∀ f, (fun a => scalarFourierModes b (A f) a) =ᵐ[ScalarModeMeasure]
      fun a => m a * scalarFourierModes b f a)
    (hA' : ∀ f, (fun a => scalarFourierModes b (A' f) a) =ᵐ[ScalarModeMeasure]
      fun a => (starRingEnd ℂ) (m a) * scalarFourierModes b f a) :
    A.adjoint = A' := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff A' A).mpr
  intro x y
  let U := (Lp.fourierTransformₗᵢ ℝ V).trans (jointModeEquiv b)
  have hU (u v : TimeLp V) :
      inner ℂ (scalarFourierModes b u) (scalarFourierModes b v) = inner ℂ u v :=
    U.inner_map_map u v
  rw [← hU (A' x) y, ← hU x (A y), L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA' x, hA y] with a ha' ha
  rw [ha', ha, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, Complex.conj_conj]
  ring

private lemma conj_normalSymbol (δ : ℝ) (freq : Bool → ℕ → ℝ) (e : Bool) (a : ℝ × ℕ) :
    (starRingEnd ℂ) (normalSymbol δ freq e a) = normalSymbol (-δ) freq e a := by
  have hShift : normalShift (-δ) e = -normalShift δ e := by
    cases e <;> simp [normalShift]
  dsimp only [normalSymbol]
  rw [hShift]
  simp only [map_sub, map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  ring

run_cmd IO.println "AGY37_CUTOFF_AND_FOURIER_ADJOINT_HELPERS"

/-- Exhaust the cutoff Green formula of AGY36 over the full cylinder and identify the adjoints. -/
theorem same_actual_normal_inverse_has_full_cylinder_green_and_opposite_drift_adjoint :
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
      ∃ (M0 M1 M2 : ℕ → L →L[ℂ] L),
        (∀ n f, (fun t : ℝ => M0 n f t) =ᵐ[dt] fun t => (χ n t : ℂ) • f t) ∧
        (∀ n f, (fun t : ℝ => M1 n f t) =ᵐ[dt] fun t => ((deriv (χ n) t : ℝ) : ℂ) • f t) ∧
        (∀ n f, (fun t : ℝ => M2 n f t) =ᵐ[dt] fun t => ((deriv (deriv (χ n)) t : ℝ) : ℂ) • f t) ∧
        let Comm := fun n => -((2 : ℂ) • (M1 n).comp Tt) +
          ((2 * κ : ℝ) : ℂ) • (M1 n).comp T0 - (M2 n).comp T0;
        (∀ n, IsCompactOperator (Comm n)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖Comm n‖ ≤ C / ((n : ℝ) + 1)) ∧
        (∀ f : L, Tendsto (fun n => M0 n f) atTop (𝓝 f)) ∧
        T0.adjoint = T0 ∧ B.adjoint = Bo ∧
        (∀ f g : L,
          Integrable (fun t => inner ℂ (B f t) (T0 g t)) dt ∧
          Integrable (fun t => inner ℂ (T0 f t) (Bo g t)) dt ∧
          (∫ t : ℝ, inner ℂ (B f t) (T0 g t) ∂dt) =
            ∫ t : ℝ, inner ℂ (T0 f t) (Bo g t) ∂dt) := by
  intro V _ _ _ b freq e TB hTB hFreq hFinite dt L F q τ ang δ T0 Tt Ttt Tww B h0 ht htt hww hB
    κ Bo ψ χ
  obtain ⟨hBo, hCutAll⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualCutoffOppositeDriftGreenFormula.same_actual_normal_inverse_has_cutoff_Green_identity_with_opposite_drift_and_compact_defect
      V b freq e TB hTB hFreq hFinite δ T0 Tt Ttt Tww B h0 ht htt hww hB
  have hEach : ∀ n : ℕ, ∃ (M0 M1 M2 : L →L[ℂ] L),
      (∀ f : L, (fun t : ℝ => M0 f t) =ᵐ[dt] fun t => (χ n t : ℂ) • f t) ∧
      (∀ f : L, (fun t : ℝ => M1 f t) =ᵐ[dt] fun t => ((deriv (χ n) t : ℝ) : ℂ) • f t) ∧
      (∀ f : L, (fun t : ℝ => M2 f t) =ᵐ[dt] fun t => ((deriv (deriv (χ n)) t : ℝ) : ℂ) • f t) ∧
      let Comm := -((2 : ℂ) • M1.comp Tt) + ((2 * κ : ℝ) : ℂ) • M1.comp T0 - M2.comp T0;
      IsCompactOperator Comm ∧
      ∀ f g : L,
        Integrable (fun t => inner ℂ (B f t) ((M0.comp T0) g t)) dt ∧
        Integrable (fun t => inner ℂ (T0 f t) ((M0.comp Bo + Comm) g t)) dt ∧
        (∫ t : ℝ, inner ℂ (B f t) ((M0.comp T0) g t) ∂dt) =
          ∫ t : ℝ, inner ℂ (T0 f t) ((M0.comp Bo + Comm) g t) ∂dt := by
    intro n
    obtain ⟨M0n, M1n, M2n, h0n, h1n, h2n, hCompn, _, _, hGreenn⟩ :=
      hCutAll (χ n) (bumpShape_scaled_contDiff n) (bumpShape_scaled_hasCompactSupport n)
    exact ⟨M0n, M1n, M2n, h0n, h1n, h2n, hCompn, hGreenn⟩
  choose M0 M1 M2 hM0 hM1 hM2 hComp hGreenCut using hEach
  refine ⟨M0, M1, M2, hM0, hM1, hM2, ?_⟩
  intro Comm
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_nonneg_bound_of_compact_continuous
    (smooth_deriv bumpShape_contDiff).continuous bumpShape_hasCompactSupport.deriv
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_nonneg_bound_of_compact_continuous
    (smooth_deriv (smooth_deriv bumpShape_contDiff)).continuous
    bumpShape_hasCompactSupport.deriv.deriv
  have hM1_norm (n : ℕ) : ‖M1 n‖ ≤ C1 / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine opNorm_le_of_ae_real_smul (div_nonneg hC1_nn hpos.le) (hM1 n) (fun t => ?_)
    change |deriv (fun s : ℝ => bumpShape (s / ((n : ℝ) + 1))) t| ≤ C1 / ((n : ℝ) + 1)
    rw [deriv_bumpShape_scaled, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hC1 _) hpos.le
  have hM2_norm (n : ℕ) : ‖M2 n‖ ≤ C2 / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine opNorm_le_of_ae_real_smul (div_nonneg hC2_nn hpos.le) (hM2 n) (fun t => ?_)
    change |deriv (deriv (fun s : ℝ => bumpShape (s / ((n : ℝ) + 1)))) t| ≤ C2 / ((n : ℝ) + 1)
    rw [deriv2_bumpShape_scaled, abs_div, abs_of_pos (sq_pos_of_pos hpos)]
    calc
      |deriv (deriv bumpShape) (t / ((n : ℝ) + 1))| / ((n : ℝ) + 1) ^ 2
        ≤ C2 / ((n : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right (hC2 _) (sq_nonneg _)
      _ ≤ C2 / ((n : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left hC2_nn hpos
        nlinarith
  let C : ℝ := 2 * C1 * ‖Tt‖ + |2 * κ| * C1 * ‖T0‖ + C2 * ‖T0‖
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hComm_norm (n : ℕ) : ‖Comm n‖ ≤ C / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ContinuousLinearMap.opNorm_le_bound (Comm n) (div_nonneg hC_nn hpos.le) (fun f => ?_)
    have h1 : ‖-((2 : ℂ) • M1 n (Tt f))‖ ≤ 2 * (C1 / ((n : ℝ) + 1)) * ‖Tt‖ * ‖f‖ := by
      rw [norm_neg, norm_smul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      calc
        2 * ‖M1 n (Tt f)‖ ≤ 2 * (‖M1 n‖ * ‖Tt f‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (M1 n) (Tt f)) (by norm_num)
        _ ≤ 2 * ((C1 / ((n : ℝ) + 1)) * ‖Tt f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hM1_norm n) (norm_nonneg _)) (by norm_num)
        _ ≤ 2 * ((C1 / ((n : ℝ) + 1)) * (‖Tt‖ * ‖f‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm Tt f)
              (div_nonneg hC1_nn hpos.le)) (by norm_num)
        _ = 2 * (C1 / ((n : ℝ) + 1)) * ‖Tt‖ * ‖f‖ := by ring
    have h2 : ‖((2 * κ : ℝ) : ℂ) • M1 n (T0 f)‖ ≤
        |2 * κ| * (C1 / ((n : ℝ) + 1)) * ‖T0‖ * ‖f‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |2 * κ| * ‖M1 n (T0 f)‖ ≤ |2 * κ| * (‖M1 n‖ * ‖T0 f‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (M1 n) (T0 f)) (abs_nonneg _)
        _ ≤ |2 * κ| * ((C1 / ((n : ℝ) + 1)) * ‖T0 f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hM1_norm n) (norm_nonneg _)) (abs_nonneg _)
        _ ≤ |2 * κ| * ((C1 / ((n : ℝ) + 1)) * (‖T0‖ * ‖f‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T0 f)
              (div_nonneg hC1_nn hpos.le)) (abs_nonneg _)
        _ = |2 * κ| * (C1 / ((n : ℝ) + 1)) * ‖T0‖ * ‖f‖ := by ring
    have h3 : ‖M2 n (T0 f)‖ ≤ (C2 / ((n : ℝ) + 1)) * ‖T0‖ * ‖f‖ := by
      calc
        ‖M2 n (T0 f)‖ ≤ ‖M2 n‖ * ‖T0 f‖ := ContinuousLinearMap.le_opNorm (M2 n) (T0 f)
        _ ≤ (C2 / ((n : ℝ) + 1)) * ‖T0 f‖ :=
          mul_le_mul_of_nonneg_right (hM2_norm n) (norm_nonneg _)
        _ ≤ (C2 / ((n : ℝ) + 1)) * (‖T0‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T0 f) (div_nonneg hC2_nn hpos.le)
        _ = (C2 / ((n : ℝ) + 1)) * ‖T0‖ * ‖f‖ := by ring
    have hEval : Comm n f =
        -((2 : ℂ) • M1 n (Tt f)) + ((2 * κ : ℝ) : ℂ) • M1 n (T0 f) - M2 n (T0 f) := rfl
    rw [hEval]
    have htri1 := norm_sub_le
      (-((2 : ℂ) • M1 n (Tt f)) + ((2 * κ : ℝ) : ℂ) • M1 n (T0 f)) (M2 n (T0 f))
    have htri2 := norm_add_le
      (-((2 : ℂ) • M1 n (Tt f))) (((2 * κ : ℝ) : ℂ) • M1 n (T0 f))
    have hEqC : 2 * (C1 / ((n : ℝ) + 1)) * ‖Tt‖ * ‖f‖ +
        |2 * κ| * (C1 / ((n : ℝ) + 1)) * ‖T0‖ * ‖f‖ +
        (C2 / ((n : ℝ) + 1)) * ‖T0‖ * ‖f‖ =
        C / ((n : ℝ) + 1) * ‖f‖ := by
      dsimp only [C]
      ring
    linarith
  have hStrong : ∀ f : L, Tendsto (fun n => M0 n f) atTop (𝓝 f) :=
    tendsto_cutoff_strong hM0
  have hT0_adj : T0.adjoint = T0 := by
    refine fourier_adjoint_eq b (m := fun a => (q a : ℂ)⁻¹) h0 (fun f => ?_)
    filter_upwards [h0 f] with a ha
    simpa only [map_inv₀, Complex.conj_ofReal] using ha
  have hB_adj : B.adjoint = Bo := by
    refine fourier_adjoint_eq b (m := fun a => normalSymbol δ freq e a / (q a : ℂ)) hB (fun f => ?_)
    filter_upwards [hBo f] with a ha
    simpa only [map_div₀, Complex.conj_ofReal, conj_normalSymbol] using ha
  refine ⟨hComp, ⟨C, hC_nn, hComm_norm⟩, hStrong, hT0_adj, hB_adj, ?_⟩
  intro f g
  refine ⟨L2.integrable_inner (𝕜 := ℂ) (B f) (T0 g),
    L2.integrable_inner (𝕜 := ℂ) (T0 f) (Bo g), ?_⟩
  rw [← L2.inner_def (𝕜 := ℂ) (B f) (T0 g), ← L2.inner_def (𝕜 := ℂ) (T0 f) (Bo g)]
  have hStep (n : ℕ) :
      inner ℂ (B f) (M0 n (T0 g)) = inner ℂ (T0 f) (M0 n (Bo g) + Comm n g) := by
    rw [L2.inner_def, L2.inner_def]
    exact (hGreenCut n f g).2.2
  have hLHS : Tendsto (fun n => inner ℂ (B f) (M0 n (T0 g))) atTop (𝓝 (inner ℂ (B f) (T0 g))) :=
    ((continuous_const.inner continuous_id).tendsto (T0 g)).comp (hStrong (T0 g))
  have hCommZero : Tendsto (fun n => Comm n g) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdiv : Tendsto (fun n : ℕ => (C * ‖g‖) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hdiv
    calc
      ‖Comm n g‖ ≤ ‖Comm n‖ * ‖g‖ := ContinuousLinearMap.le_opNorm (Comm n) g
      _ ≤ (C / ((n : ℝ) + 1)) * ‖g‖ := mul_le_mul_of_nonneg_right (hComm_norm n) (norm_nonneg g)
      _ = (C * ‖g‖) / ((n : ℝ) + 1) := by ring
  have hArg : Tendsto (fun n => M0 n (Bo g) + Comm n g) atTop (𝓝 (Bo g)) := by
    simpa using (hStrong (Bo g)).add hCommZero
  have hRHS : Tendsto (fun n => inner ℂ (T0 f) (M0 n (Bo g) + Comm n g)) atTop
      (𝓝 (inner ℂ (T0 f) (Bo g))) :=
    ((continuous_const.inner continuous_id).tendsto (Bo g)).comp hArg
  exact tendsto_nhds_unique hLHS (by simpa only [← hStep] using hRHS)

run_cmd IO.println "AGY37_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsFullCylinderOppositeDriftGreenFormula

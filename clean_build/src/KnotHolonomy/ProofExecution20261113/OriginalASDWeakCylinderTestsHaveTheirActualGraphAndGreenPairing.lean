import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsFullCylinderOppositeDriftGreenFormula

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsFullCylinderOppositeDriftGreenFormula
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1224:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5301f41d089f_B1224_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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

      ∀ (u ut utt uww : L),
        let I := fun (v : L) (j : ℕ) (ψ : ℝ → ℝ) =>
          ∫ t : ℝ, b.repr (v t) j * (ψ t : ℂ) ∂dt;
        (∀ (j : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
          I ut j ψ = -I u j (deriv ψ)) →
        (∀ (j : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
          I utt j ψ = -I ut j (deriv ψ)) →
        (∀ᵐ t ∂dt, (u t,uww t) ∈ TB.graph) →
        let graphInput := u - utt + uww;
        let driftTest := uww - utt + ((2 * κ : ℝ) : ℂ) • ut - ((κ ^ 2 : ℝ) : ℂ) • u;
        (∀ᵐ a ∂ScalarModeMeasure, F graphInput a = (q a : ℂ) * F u a) ∧
        T0 graphInput = u ∧ Tt graphInput = ut ∧ Ttt graphInput = utt ∧
        Tww graphInput = uww ∧ Bo graphInput = driftTest ∧
        ‖graphInput‖ ≤ ‖u‖ + ‖utt‖ + ‖uww‖ ∧
        ∀ f : L,
          Integrable (fun t => inner ℂ (B f t) (u t)) dt ∧
          Integrable (fun t => inner ℂ (T0 f t) (driftTest t)) dt ∧
          (∫ t : ℝ, inner ℂ (B f t) (u t) ∂dt) =
            ∫ t : ℝ, inner ℂ (T0 f t) (driftTest t) ∂dt


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev TimeLp (V : Type u) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 (volume : Measure ℝ)

section TemporalTests
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private def realModePair (b : HilbertBasis ℕ ℂ V) (j : ℕ) (v : TimeLp V) (ψ : ℝ → ℝ) : ℂ :=
  ∫ t : ℝ, b.repr (v t) j * (ψ t : ℂ)

private def modePair (b : HilbertBasis ℕ ℂ V) (j : ℕ) (v : TimeLp V) (ψ : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ, b.repr (v t) j * (starRingEnd ℂ) (ψ t)

private def realWeakModeDerivative (b : HilbertBasis ℕ ℂ V) (v w : TimeLp V) : Prop :=
  ∀ (j : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    realModePair b j w ψ = -realModePair b j v (deriv ψ)

private theorem mode_memLp (b : HilbertBasis ℕ ℂ V) (j : ℕ) (v : TimeLp V) :
    MemLp (fun t : ℝ => b.repr (v t) j) 2 (volume : Measure ℝ) := by
  let L := innerSL ℂ (b j)
  let w := L.compLpL 2 (volume : Measure ℝ) v
  have hValue : (fun t : ℝ => w t) =ᵐ[(volume : Measure ℝ)]
      fun t => b.repr (v t) j := by
    filter_upwards [L.coeFn_compLpL (p := 2) v] with t ht
    simpa only [w, L, innerSL_apply_apply, HilbertBasis.repr_apply_apply] using ht
  exact (memLp_congr_ae hValue).mp (Lp.memLp w)

private theorem modePair_integrable (b : HilbertBasis ℕ ℂ V) (j : ℕ) (v : TimeLp V)
    {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 (volume : Measure ℝ)) :
    Integrable (fun t : ℝ => b.repr (v t) j * (starRingEnd ℂ) (ψ t)) volume :=
  (mode_memLp b j v).integrable_mul hψ.star

private theorem modePair_test_linear (b : HilbertBasis ℕ ℂ V) (j : ℕ) (v : TimeLp V)
    {ψ φ : ℝ → ℂ} (hψ : MemLp ψ 2 (volume : Measure ℝ)) (hφ : MemLp φ 2 (volume : Measure ℝ))
    (a c : ℂ) :
    modePair b j v (fun t => a * ψ t + c * φ t) =
      (starRingEnd ℂ) a * modePair b j v ψ + (starRingEnd ℂ) c * modePair b j v φ := by
  unfold modePair
  calc
    _ = ∫ t : ℝ, (starRingEnd ℂ) a * (b.repr (v t) j * (starRingEnd ℂ) (ψ t)) +
        (starRingEnd ℂ) c * (b.repr (v t) j * (starRingEnd ℂ) (φ t)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        simp only [map_add, map_mul]
        ring
    _ = _ := by
      rw [integral_add ((modePair_integrable b j v hψ).const_mul _)
        ((modePair_integrable b j v hφ).const_mul _), integral_const_mul, integral_const_mul]

private theorem modePair_value_sub (b : HilbertBasis ℕ ℂ V) (j : ℕ)
    {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 (volume : Measure ℝ)) (v w : TimeLp V) :
    modePair b j (v - w) ψ = modePair b j v ψ - modePair b j w ψ := by
  unfold modePair
  rw [← integral_sub (modePair_integrable b j v hψ) (modePair_integrable b j w hψ)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v w] with t ht
  simp only [ht, Pi.sub_apply, map_sub, lp.coeFn_sub, sub_mul]

private theorem modePair_value_smul (b : HilbertBasis ℕ ℂ V) (j : ℕ)
    (c : ℂ) (v : TimeLp V) (ψ : ℝ → ℂ) :
    modePair b j (c • v) ψ = c * modePair b j v ψ := by
  unfold modePair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c v] with t ht
  simp only [ht, lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul, mul_assoc]

private theorem smooth_time_deriv {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2

private theorem modePair_split (b : HilbertBasis ℕ ℂ V) (j : ℕ) (v : TimeLp V)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hSupp : HasCompactSupport ψ) :
    modePair b j v ψ =
      realModePair b j v (fun t => (ψ t).re) -
        Complex.I * realModePair b j v (fun t => (ψ t).im) := by
  let φr : ℝ → ℂ := fun t => ((ψ t).re : ℂ)
  let φi : ℝ → ℂ := fun t => ((ψ t).im : ℂ)
  have hr : Continuous φr := Complex.continuous_ofReal.comp (Complex.continuous_re.comp hψ)
  have hi : Continuous φi := Complex.continuous_ofReal.comp (Complex.continuous_im.comp hψ)
  have hrS : HasCompactSupport φr := hSupp.comp_left (g := fun z : ℂ => (z.re : ℂ)) (by simp)
  have hiS : HasCompactSupport φi := hSupp.comp_left (g := fun z : ℂ => (z.im : ℂ)) (by simp)
  have he : ψ = fun t => (1 : ℂ) * φr t + Complex.I * φi t := by
    funext t
    apply Complex.ext <;> simp [φr, φi, Complex.mul_re, Complex.mul_im]
  calc
    _ = modePair b j v (fun t => (1 : ℂ) * φr t + Complex.I * φi t) := congrArg _ he
    _ = _ := by
      rw [modePair_test_linear b j v (hr.memLp_of_hasCompactSupport hrS)
        (hi.memLp_of_hasCompactSupport hiS)]
      simp only [modePair, realModePair, φr, φi, map_one, one_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, sub_eq_add_neg]

private theorem weakModeDerivative_complex (b : HilbertBasis ℕ ℂ V) {v w : TimeLp V}
    (h : realWeakModeDerivative b v w) (j : ℕ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hSupp : HasCompactSupport ψ) :
    modePair b j w ψ = -modePair b j v (deriv ψ) := by
  let reψ := fun t => (ψ t).re
  let imψ := fun t => (ψ t).im
  have hr : ContDiff ℝ 1 reψ := Complex.reCLM.contDiff.comp (hψ.of_le (by simp))
  have hi : ContDiff ℝ 1 imψ := Complex.imCLM.contDiff.comp (hψ.of_le (by simp))
  have hrS : HasCompactSupport reψ := hSupp.comp_left Complex.zero_re
  have hiS : HasCompactSupport imψ := hSupp.comp_left Complex.zero_im
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hDr : deriv reψ = fun t => (deriv ψ t).re := by
    funext t
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt).deriv
  have hDi : deriv imψ = fun t => (deriv ψ t).im := by
    funext t
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt).deriv
  have ehr := h j reψ hr hrS
  have ehi := h j imψ hi hiS
  rw [hDr] at ehr
  rw [hDi] at ehi
  rw [modePair_split b j w hψ.continuous hSupp,
    modePair_split b j v (smooth_time_deriv hψ).continuous hSupp.deriv]
  change realModePair b j w reψ - Complex.I * realModePair b j w imψ = _
  rw [ehr, ehi]
  ring

run_cmd recordBoundary "ACTUAL_COMPLEX_WEAK_TIME_TESTS"

private theorem modePair_adjoint (b : HilbertBasis ℕ ℂ V) (j : ℕ) (v : TimeLp V)
    (o k : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    modePair b j v (scalarNormalAdjoint o k ψ) =
      ((o ^ 2 - k ^ 2 : ℝ) : ℂ) * modePair b j v ψ +
        ((2 * k : ℝ) : ℂ) * modePair b j v (deriv ψ) -
        modePair b j v (deriv (deriv ψ)) := by
  let a : ℂ := ((o ^ 2 - k ^ 2 : ℝ) : ℂ)
  let d : ℂ := ((2 * k : ℝ) : ℂ)
  let χ := fun t => a * ψ t + d * deriv ψ t
  have hm : MemLp ψ 2 (volume : Measure ℝ) := hψ.continuous.memLp_of_hasCompactSupport hc
  have hm1 : MemLp (deriv ψ) 2 (volume : Measure ℝ) :=
    (smooth_time_deriv hψ).continuous.memLp_of_hasCompactSupport hc.deriv
  have hm2 : MemLp (deriv (deriv ψ)) 2 (volume : Measure ℝ) :=
    (smooth_time_deriv (smooth_time_deriv hψ)).continuous.memLp_of_hasCompactSupport hc.deriv.deriv
  have hmχ : MemLp χ 2 (volume : Measure ℝ) := (hm.const_mul a).add (hm1.const_mul d)
  have hVal : scalarNormalAdjoint o k ψ =
      fun t => (1 : ℂ) * χ t + (-1 : ℂ) * deriv (deriv ψ) t := by
    funext t
    simp [scalarNormalAdjoint, χ, a, d, Complex.real_smul, sub_eq_add_neg]
  rw [hVal, modePair_test_linear b j v hmχ hm2, modePair_test_linear b j v hm hm1]
  simp only [a, d, map_one, one_mul, map_neg, neg_one_mul, Complex.conj_ofReal, sub_eq_add_neg]

private theorem modal_equation_of_actual_jets (b : HilbertBasis ℕ ℂ V) (frequencies : ℕ → ℝ) (k : ℝ)
    (u ut utt uww : TimeLp V)
    (ht : realWeakModeDerivative b u ut) (htt : realWeakModeDerivative b ut utt)
    (hww : ∀ j : ℕ, (fun t : ℝ => b.repr (uww t) j) =ᵐ[(volume : Measure ℝ)]
      fun t => ((frequencies j : ℂ) ^ 2) * b.repr (u t) j) :
    modalCompactWeakNormal b frequencies k u
      (uww - utt - ((2 * k : ℝ) : ℂ) • ut - ((k ^ 2 : ℝ) : ℂ) • u) := by
  intro j ψ hψ hc
  change modePair b j _ ψ = modePair b j u (scalarNormalAdjoint (frequencies j) k ψ)
  have hm : MemLp ψ 2 (volume : Measure ℝ) := hψ.continuous.memLp_of_hasCompactSupport hc
  have hFirst := weakModeDerivative_complex b ht j hψ hc
  have hSecond := weakModeDerivative_complex b htt j hψ hc
  rw [weakModeDerivative_complex b ht j (smooth_time_deriv hψ) hc.deriv, neg_neg] at hSecond
  have ha : modePair b j uww ψ = (frequencies j : ℂ) ^ 2 * modePair b j u ψ := by
    unfold modePair
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hww j] with t hVal
    rw [hVal, mul_assoc]
  simp only [modePair_value_sub b j hm, modePair_value_smul b j]
  rw [ha, hFirst, hSecond, modePair_adjoint b j u (frequencies j) k hψ hc]
  push_cast
  ring

private theorem actual_symbol_expands (δ : ℝ) (frequencies : Bool → ℕ → ℝ) (e : Bool) (a : ℝ × ℕ) :
    normalSymbol δ frequencies e a =
      ((frequencies e a.2 : ℂ) ^ 2) + (normalTimeFrequency a : ℂ) ^ 2 -
        ((2 * normalShift δ e : ℝ) : ℂ) * (Complex.I * (normalTimeFrequency a : ℂ)) -
        ((normalShift δ e ^ 2 : ℝ) : ℂ) := by
  unfold normalSymbol
  push_cast
  calc
    _ = ((frequencies e a.2 : ℂ) ^ 2) - ((normalShift δ e : ℂ) ^ 2 +
        2 * (normalShift δ e : ℂ) * (Complex.I * (normalTimeFrequency a : ℂ)) +
        (Complex.I * Complex.I) * (normalTimeFrequency a : ℂ) ^ 2) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

variable [CompleteSpace V]

private theorem fourier_add (b : HilbertBasis ℕ ℂ V) (v w : TimeLp V) :
    (fun a => scalarFourierModes b (v + w) a) =ᵐ[ScalarModeMeasure]
      fun a => scalarFourierModes b v a + scalarFourierModes b w a := by
  rw [map_add]
  exact Lp.coeFn_add _ _

private theorem fourier_sub (b : HilbertBasis ℕ ℂ V) (v w : TimeLp V) :
    (fun a => scalarFourierModes b (v - w) a) =ᵐ[ScalarModeMeasure]
      fun a => scalarFourierModes b v a - scalarFourierModes b w a := by
  rw [map_sub]
  exact Lp.coeFn_sub _ _

private theorem fourier_neg (b : HilbertBasis ℕ ℂ V) (v : TimeLp V) :
    (fun a => scalarFourierModes b (-v) a) =ᵐ[ScalarModeMeasure]
      fun a => -scalarFourierModes b v a := by
  rw [map_neg]
  exact Lp.coeFn_neg _

private theorem fourier_smul (b : HilbertBasis ℕ ℂ V) (c : ℂ) (v : TimeLp V) :
    (fun a => scalarFourierModes b (c • v) a) =ᵐ[ScalarModeMeasure]
      fun a => c * scalarFourierModes b v a := by
  rw [map_smul]
  exact Lp.coeFn_smul _ _

run_cmd recordBoundary "ACTUAL_MODAL_WEAK_EQUATION_AND_SYMBOL"

private theorem angular_mode_cancellation {u utt uww a t : ℂ}
    (ht : utt = -t * u) (ha : uww - utt = (a + t) * u) : uww = a * u := by
  rw [ht] at ha
  linear_combination ha

private theorem drift_mode_cancellation {u ut utt uww a t it : ℂ}
    (ht : utt = -t * u) (hw : uww = a * u)
    (hd : uww - utt - (-2 : ℂ) * ut - 1 * u =
      (a + t - (-2 : ℂ) * it - 1) * u) : ut = it * u := by
  rw [ht, hw] at hd
  linear_combination (1 / 2 : ℂ) * hd

private theorem actual_temporal_and_angular_fourier_modes
    (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (u ut utt uww : TimeLp V)
    (ht : realWeakModeDerivative b u ut) (htt : realWeakModeDerivative b ut utt)
    (hAngular : ∀ j : ℕ, (fun t : ℝ => b.repr (uww t) j) =ᵐ[(volume : Measure ℝ)]
      fun t => ((freq e j : ℂ) ^ 2) * b.repr (u t) j) :
    (∀ᵐ a ∂ScalarModeMeasure, scalarFourierModes b utt a =
      -((normalTimeFrequency a : ℂ) ^ 2) * scalarFourierModes b u a) ∧
    (∀ᵐ a ∂ScalarModeMeasure, scalarFourierModes b uww a =
      ((freq e a.2 : ℂ) ^ 2) * scalarFourierModes b u a) ∧
    (∀ᵐ a ∂ScalarModeMeasure, scalarFourierModes b ut a =
      (Complex.I * (normalTimeFrequency a : ℂ)) * scalarFourierModes b u a) := by
  have hZero (j : ℕ) : (fun t : ℝ => b.repr ((0 : TimeLp V) t) j) =ᵐ[(volume : Measure ℝ)]
      fun t => ((0 : ℝ) : ℂ) ^ 2 * b.repr (u t) j := by
    have hTimeZero : (fun t : ℝ => (0 : TimeLp V) t) =ᵐ[(volume : Measure ℝ)] fun _ => 0 :=
      Lp.coeFn_zero V 2 (volume : Measure ℝ)
    filter_upwards [hTimeZero] with t ht'
    rw [ht']
    simp
  run_tac liftM (recordBoundary "ZERO_ANGULAR_LP_REPRESENTATIVE")
  have zeroLinear : ((2 * (0 : ℝ) : ℝ) : ℂ) = 0 := by norm_num
  have zeroSquare : (((0 : ℝ) ^ 2 : ℝ) : ℂ) = 0 := by norm_num
  have hWeak0 :
      modalCompactWeakNormal b (fun _ => 0) (normalShift 0 true) u (-utt) := by
    change modalCompactWeakNormal b (fun _ => 0) 0 u (-utt)
    simpa only [zeroLinear, zeroSquare, zero_sub, zero_smul, sub_zero] using
      (modal_equation_of_actual_jets b (fun _ => 0) 0 u ut utt 0 ht htt hZero)
  run_tac liftM (recordBoundary "ZERO_ANGULAR_MODAL_EQUATION_TYPED")
  have hFourier0 :=
    modalWeakNormal_implies_jointFourierGraph b 0 (fun _ _ => 0) true u (-utt) hWeak0
  run_tac liftM (recordBoundary "FOUNDATION_ZERO_ANGULAR_AND_ZERO_DRIFT")
  have hFTtt : ∀ᵐ a ∂ScalarModeMeasure, scalarFourierModes b utt a =
      -((normalTimeFrequency a : ℂ) ^ 2) * scalarFourierModes b u a := by
    filter_upwards [hFourier0, fourier_neg b utt] with a he hneg
    have hSym : normalSymbol 0 (fun _ _ => 0) true a = (normalTimeFrequency a : ℂ) ^ 2 := by
      rw [actual_symbol_expands]
      simp [normalShift]
    rw [hneg, hSym] at he
    exact ((neg_eq_iff_eq_neg).1 he).trans (neg_mul _ _).symm
  run_tac liftM (recordBoundary "ACTUAL_SECOND_TIME_FOURIER_SLOT")
  have hShift : normalShift 0 e = 0 := by
    cases e <;> simp [normalShift]
  have hWeakA : modalCompactWeakNormal b (freq e) (normalShift 0 e) u (uww - utt) := by
    rw [hShift]
    simpa only [zeroLinear, zeroSquare, zero_smul, sub_zero] using
      (modal_equation_of_actual_jets b (freq e) 0 u ut utt uww ht htt hAngular)
  run_tac liftM (recordBoundary "ACTUAL_ANGULAR_MODAL_EQUATION_TYPED")
  have hFourierA := modalWeakNormal_implies_jointFourierGraph b 0 freq e u (uww - utt) hWeakA
  run_tac liftM (recordBoundary "FOUNDATION_ACTUAL_ANGULAR_AND_ZERO_DRIFT")
  have hFTww : ∀ᵐ a ∂ScalarModeMeasure, scalarFourierModes b uww a =
      ((freq e a.2 : ℂ) ^ 2) * scalarFourierModes b u a := by
    filter_upwards [hFourierA, fourier_sub b uww utt, hFTtt] with a he hsub hj
    have hSym : normalSymbol 0 freq e a =
        (freq e a.2 : ℂ) ^ 2 + (normalTimeFrequency a : ℂ) ^ 2 := by
      rw [actual_symbol_expands]
      simp [hShift]
    rw [hsub, hSym] at he
    exact angular_mode_cancellation hj he
  run_tac liftM (recordBoundary "ACTUAL_ANGULAR_FOURIER_SLOT")
  let frequencies : Bool → ℕ → ℝ := fun _ j => freq e j
  let k := normalShift 1 false
  let c₁ : ℂ := ((2 * k : ℝ) : ℂ)
  let c₀ : ℂ := ((k ^ 2 : ℝ) : ℂ)
  let y := uww - utt - c₁ • ut - c₀ • u
  have hAngularD (j : ℕ) : (fun t : ℝ => b.repr (uww t) j) =ᵐ[(volume : Measure ℝ)]
      fun t => ((frequencies false j : ℂ) ^ 2) * b.repr (u t) j := hAngular j
  have hWeakD := modal_equation_of_actual_jets b (frequencies false) k u ut utt uww ht htt hAngularD
  run_tac liftM (recordBoundary "DRIFT_MODAL_EQUATION_TYPED_WITH_LITERAL_NORMALSHIFT")
  have hFourierD := modalWeakNormal_implies_jointFourierGraph b 1 frequencies false u y hWeakD
  run_tac liftM (recordBoundary "FOUNDATION_ACTUAL_ANGULAR_AND_NEGATIVE_UNIT_DRIFT")
  have hc₁ : c₁ = (-2 : ℂ) := by norm_num [c₁, k, normalShift]
  have hc₀ : c₀ = (1 : ℂ) := by norm_num [c₀, k, normalShift]
  refine ⟨hFTtt, hFTww, ?_⟩
  filter_upwards [hFourierD, fourier_sub b (uww - utt - c₁ • ut) (c₀ • u),
    fourier_sub b (uww - utt) (c₁ • ut), fourier_sub b uww utt,
    fourier_smul b c₁ ut, fourier_smul b c₀ u, hFTtt, hFTww] with a he hy h₁ h₂ h₃ h₄ hj hk
  have hSym : normalSymbol 1 frequencies false a =
      (freq e a.2 : ℂ) ^ 2 + (normalTimeFrequency a : ℂ) ^ 2 -
        c₁ * (Complex.I * (normalTimeFrequency a : ℂ)) - c₀ :=
    actual_symbol_expands 1 frequencies false a
  change scalarFourierModes b y a = _ at hy
  rw [hy, h₁, h₂, h₃, h₄, hSym, hc₁, hc₀] at he
  exact drift_mode_cancellation hj hk he

private theorem graph_slot_from_fourier (b : HilbertBasis ℕ ℂ V)
    (q : ℝ × ℕ → ℝ) (hq : ∀ a, (q a : ℂ) ≠ 0) (m : ℝ × ℕ → ℂ)
    (T : TimeLp V →L[ℂ] TimeLp V) (g u out : TimeLp V)
    (hg : ∀ᵐ a ∂ScalarModeMeasure, scalarFourierModes b g a = (q a : ℂ) * scalarFourierModes b u a)
    (hout : ∀ᵐ a ∂ScalarModeMeasure, scalarFourierModes b out a = m a * scalarFourierModes b u a)
    (hT : ∀ᵐ a ∂ScalarModeMeasure, scalarFourierModes b (T g) a =
      (m a / (q a : ℂ)) * scalarFourierModes b g a) :
    T g = out := by
  apply (scalarFourierModes b).injective
  apply Lp.ext
  filter_upwards [hg, hout, hT] with a ha ho ht
  rw [ht, ho, ha, ← mul_assoc, div_mul_cancel₀ _ (hq a)]

run_cmd recordBoundary "SAME_THREE_MODAL_EQUATIONS_AND_FOURIER_JETS"
end TemporalTests

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_weak_time_and_angular_test_is_an_actual_whole_cylinder_graph_value : literalOriginalJudgment.{u} := by
  intro V _ _ _ b freq e TB hTB hFreq hFinite dt L F q τ ang δ T0 Tt Ttt Tww B
    hT0 hTt hTtt hTww hB κ Bo u ut utt uww I ht htt hGraph graphInput driftTest
  have hAngular (j : ℕ) : (fun t : ℝ => b.repr (uww t) j) =ᵐ[dt]
      fun t => ((freq e j : ℂ) ^ 2) * b.repr (u t) j := by
    filter_upwards [hGraph] with t h
    exact (hTB (u t) (uww t)).mp h j
  obtain ⟨hFTtt, hFTww, hFTt⟩ :=
    actual_temporal_and_angular_fourier_modes b freq e u ut utt uww ht htt hAngular
  run_tac liftM (recordBoundary "ACTUAL_ANGULAR_GRAPH_AND_WEAK_TIME_JETS_MAPPED")
  have hIn : ∀ᵐ a ∂ScalarModeMeasure, F graphInput a = (q a : ℂ) * F u a := by
    filter_upwards [fourier_add b (u - utt) uww, fourier_sub b u utt, hFTtt, hFTww]
      with a hAdd hSub hSecond hAng
    change scalarFourierModes b (u - utt + uww) a = ((normalWeight freq e a : ℝ) : ℂ) *
      scalarFourierModes b u a
    rw [hAdd, hSub, hSecond, hAng]
    unfold normalWeight
    push_cast
    ring
  have hq (a : ℝ × ℕ) : (q a : ℂ) ≠ 0 := by
    have hr : q a ≠ 0 := (normalWeight_pos freq e a).ne'
    exact_mod_cast hr
  have hSlot0 : ∀ᵐ a ∂ScalarModeMeasure, F (T0 graphInput) a =
      (1 / (q a : ℂ)) * F graphInput a := by
    filter_upwards [hT0 graphInput] with a ha
    rw [one_div]
    exact ha
  have e0 : T0 graphInput = u :=
    graph_slot_from_fourier b q hq (fun _ => 1) T0 graphInput u u hIn
      (Eventually.of_forall fun a => (one_mul (F u a)).symm) hSlot0
  have et : Tt graphInput = ut :=
    graph_slot_from_fourier b q hq (fun a => Complex.I * (τ a : ℂ))
      Tt graphInput u ut hIn hFTt (hTt graphInput)
  have ett : Ttt graphInput = utt :=
    graph_slot_from_fourier b q hq (fun a => -((τ a : ℂ)^2))
      Ttt graphInput u utt hIn hFTtt (hTtt graphInput)
  have eww : Tww graphInput = uww :=
    graph_slot_from_fourier b q hq (fun a => (ang a : ℂ)^2)
      Tww graphInput u uww hIn hFTww (hTww graphInput)
  have eBo : Bo graphInput = driftTest := by
    change ((Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0) graphInput) =
      uww - utt + ((2 * κ : ℝ) : ℂ) • ut - ((κ ^ 2 : ℝ) : ℂ) • u
    simp only [sub_apply, add_apply, smul_apply, e0, et, ett, eww]
  have hNorm : ‖graphInput‖ ≤ ‖u‖ + ‖utt‖ + ‖uww‖ :=
    (norm_add_le (u - utt) uww).trans (add_le_add (norm_sub_le u utt) le_rfl)
  run_tac liftM (recordBoundary "IDENTICAL_FOUR_ACTUAL_GRAPH_SLOTS_AND_DRIFT_TEST")
  obtain ⟨_M0, _M1, _M2, _h0, _h1, _h2, _hComp, _hBound, _hConv, _hSelf, _hAdj, hGreen⟩ :=
    same_actual_normal_inverse_has_full_cylinder_green_and_opposite_drift_adjoint
      V b freq e TB hTB hFreq hFinite δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB
  refine ⟨hIn, e0, et, ett, eww, eBo, hNorm, ?_⟩
  intro f
  have h := hGreen f graphInput
  change Integrable (fun t => inner ℂ (B f t) (T0 graphInput t)) dt ∧
    Integrable (fun t => inner ℂ (T0 f t) (Bo graphInput t)) dt ∧
    (∫ t : ℝ, inner ℂ (B f t) (T0 graphInput t) ∂dt) =
      ∫ t : ℝ, inner ℂ (T0 f t) (Bo graphInput t) ∂dt at h
  rw [e0, eBo] at h
  exact h

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_weak_time_and_angular_test_is_an_actual_whole_cylinder_graph_value

end KnotHolonomy.ProofExecution20261113.OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing

import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndDataSuppliesTheSameNormalizedCartanSliceInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 13000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1139:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2d6e7debc91e_B1139_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open Set Function
open scoped FourierTransform BigOperators
open private boundedScalarMultiplier from
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

private abbrev TimeL2 (V : Type*) [NormedAddCommGroup V] := Lp (α := ℝ) V 2 volume

private abbrev ModeL2 := Lp ℂ 2 ScalarModeMeasure

private theorem bounded_physical_multiplier {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (b : HilbertBasis ℕ ℂ V) (m : ℝ × ℕ → ℂ) (hm : Measurable m)
    (hb : ∀ a, ‖m a‖ ≤ 1) :
    ∃ T : TimeL2 V →L[ℂ] TimeL2 V, ‖T‖ ≤ 1 ∧
      ∀ f, (fun a => scalarFourierModes b (T f) a) =ᵐ[ScalarModeMeasure]
        fun a => m a * scalarFourierModes b f a := by
  let F := scalarFourierModes b
  have hNorm (f : TimeL2 V) : ‖F f‖ = ‖f‖ :=
    ((Lp.fourierTransformₗᵢ ℝ V).trans (jointModeEquiv b)).norm_map f
  obtain ⟨M,hM,hAction⟩ := boundedScalarMultiplier m hm 1 zero_le_one hb
  let T := F.symm.toContinuousLinearMap.comp (M.comp F.toContinuousLinearMap)
  have hRead (f : TimeL2 V) : F (T f) = M (F f) := F.apply_symm_apply _
  refine ⟨T,ContinuousLinearMap.opNorm_le_bound T zero_le_one ?_,?_⟩
  · intro f
    calc
      ‖T f‖ = ‖F (T f)‖ := (hNorm (T f)).symm
      _ = ‖M (F f)‖ := congrArg norm (hRead f)
      _ ≤ ‖M‖ * ‖F f‖ := M.le_opNorm _
      _ ≤ 1 * ‖f‖ := by
        rw [hNorm]
        exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  · intro f
    change (fun a => F (T f) a) =ᵐ[ScalarModeMeasure] fun a => m a * F f a
    rw [hRead]
    exact hAction _

private theorem five_symbol_bounds (t w : ℝ) :
    let q : ℝ := 1 + t^2 + w^2
    ‖Complex.I * (t : ℂ) / (q : ℂ)‖ ≤ 1 ∧
    ‖(-((t : ℂ)^2)) / (q : ℂ)‖ ≤ 1 ∧
    ‖(w : ℂ) / (q : ℂ)‖ ≤ 1 ∧
    ‖Complex.I * (t : ℂ) * (w : ℂ) / (q : ℂ)‖ ≤ 1 ∧
    ‖(w : ℂ)^2 / (q : ℂ)‖ ≤ 1 := by
  intro q
  have hq : 0 < q := by dsimp [q]; positivity
  have ht : |t| ≤ q := by
    dsimp [q]
    nlinarith only [sq_nonneg (|t|-1),sq_abs t,abs_nonneg t,sq_nonneg w]
  have hw : |w| ≤ q := by
    dsimp [q]
    nlinarith only [sq_nonneg (|w|-1),sq_abs w,abs_nonneg w,sq_nonneg t]
  have ht' : t^2 ≤ q := by dsimp [q]; nlinarith only [sq_nonneg w]
  have hw' : w^2 ≤ q := by dsimp [q]; nlinarith only [sq_nonneg t]
  have htw : |t| * |w| ≤ q := by
    dsimp [q]
    nlinarith only [sq_nonneg (|t|-|w|),sq_abs t,sq_abs w,mul_nonneg (abs_nonneg t) (abs_nonneg w)]
  simp only [norm_div,norm_mul,Complex.norm_I,one_mul,norm_neg,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hq,sq_abs,div_le_one hq]
  exact ⟨ht,ht',hw,htw,hw'⟩

run_cmd recordBoundary "FIVE_EXACT_BOUNDED_PHYSICAL_MULTIPLIERS"

section Slices

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private abbrev modeSlice (b : HilbertBasis ℕ ℂ V) (j : ℕ) (f : TimeL2 V) : TimeL2 ℂ :=
  (innerSL ℂ (b j)).compLpL 2 volume f

private theorem fourier_slice_relation (b : HilbertBasis ℕ ℂ V) {f g : TimeL2 V}
    (a : ℝ × ℕ → ℂ)
    (h : (fun r => scalarFourierModes b g r) =ᵐ[ScalarModeMeasure]
      fun r => a r * scalarFourierModes b f r) (j : ℕ) :
    (fun t : ℝ => (Lp.fourierTransformₗᵢ ℝ ℂ) (modeSlice b j g) t) =ᵐ[volume]
      fun t => a (t,j) * (Lp.fourierTransformₗᵢ ℝ ℂ) (modeSlice b j f) t := by
  filter_upwards [Measure.ae_ae_of_ae_prod h,scalarFourierModes_slice_scalar b g j,
    scalarFourierModes_slice_scalar b f j] with t ht hg hf
  have hAt := Measure.ae_count_iff.mp ht j
  rw [hg,hf] at hAt
  exact hAt

omit [CompleteSpace V] in
private theorem modeSlice_read (b : HilbertBasis ℕ ℂ V) (j : ℕ) (f : TimeL2 V) :
    (fun t => modeSlice b j f t) =ᵐ[volume] fun t => b.repr (f t) j := by
  filter_upwards [(innerSL ℂ (b j)).coeFn_compLpL (p := 2) f] with t ht
  simpa only [modeSlice,innerSL_apply_apply,HilbertBasis.repr_apply_apply] using ht

private theorem angular_slices_follow_constant_multiplier (b : HilbertBasis ℕ ℂ V)
    {f g : TimeL2 V} (a : ℕ → ℂ)
    (h : (fun r => scalarFourierModes b g r) =ᵐ[ScalarModeMeasure]
      fun r => a r.2 * scalarFourierModes b f r) (j : ℕ) :
    (fun t => b.repr (g t) j) =ᵐ[volume] fun t => a j * b.repr (f t) j := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  have hFourier := fourier_slice_relation b (fun r => a r.2) h j
  have he : modeSlice b j g = a j • modeSlice b j f := by
    apply F.injective
    rw [map_smul]
    apply Lp.ext
    filter_upwards [hFourier,Lp.coeFn_smul (a j) (F (modeSlice b j f))] with t ht hs
    exact ht.trans hs.symm
  filter_upwards [modeSlice_read b j g,modeSlice_read b j f,
    Lp.coeFn_smul (a j) (modeSlice b j f)] with t hg hf hs
  rw [← hg,he,hs,Pi.smul_apply,smul_eq_mul,hf]

private theorem scalar_weak_first_derivative {f g : TimeL2 ℂ}
    (h : (fun t : ℝ => (Lp.fourierTransformₗᵢ ℝ ℂ) g t) =ᵐ[volume]
      fun t => (Complex.I * (((2 * Real.pi) * t : ℝ) : ℂ)) *
        (Lp.fourierTransformₗᵢ ℝ ℂ) f t)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ t : ℝ, g t * (φ t : ℂ)) = -(∫ t : ℝ, f t * ((deriv φ t : ℝ) : ℂ)) := by
  let φC : ℝ → ℂ := fun t => (φ t : ℂ)
  have hφC : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp hφ
  have hcC : HasCompactSupport φC := hc.comp_left Complex.ofReal_zero
  let s := hcC.toSchwartzMap hφC
  let ds := SchwartzMap.derivCLM ℂ ℂ s
  have hs (t : ℝ) : s t = (φ t : ℂ) := rfl
  have hds (t : ℝ) : ds t = ((deriv φ t : ℝ) : ℂ) := by
    have he := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hφ.differentiable (by simp) t).hasDerivAt)
    exact he.deriv
  have hPair : scalarSchwartzPair g s = -(scalarSchwartzPair f ds) := by
    rw [scalarSchwartzPair_plancherel g s,scalarSchwartzPair_plancherel f ds]
    unfold scalarSchwartzPair
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [h] with t ht
    have hd : 𝓕 ds t = (Complex.I * (((2 * Real.pi) * t : ℝ) : ℂ)) * 𝓕 s t := by
      change 𝓕 (SchwartzMap.derivCLM ℂ ℂ s) t = _
      rw [schwartz_fourier_deriv_apply]
      push_cast
      ring
    rw [ht,hd]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  simp only [scalarSchwartzPair,hs,hds,Complex.conj_ofReal] at hPair
  exact hPair

private theorem modal_weak_first_derivative (b : HilbertBasis ℕ ℂ V) {f g : TimeL2 V}
    (h : (fun a => scalarFourierModes b g a) =ᵐ[ScalarModeMeasure]
      fun a => (Complex.I * (normalTimeFrequency a : ℂ)) * scalarFourierModes b f a)
    (j : ℕ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ t : ℝ, b.repr (g t) j * (φ t : ℂ)) =
      -(∫ t : ℝ, b.repr (f t) j * ((deriv φ t : ℝ) : ℂ)) := by
  have hg : (∫ t : ℝ, b.repr (g t) j * (φ t : ℂ)) =
      ∫ t : ℝ, modeSlice b j g t * (φ t : ℂ) :=
    integral_congr_ae ((modeSlice_read b j g).symm.mono fun t ht =>
      congrArg (fun z : ℂ => z * (φ t : ℂ)) ht)
  have hf : (∫ t : ℝ, b.repr (f t) j * ((deriv φ t : ℝ) : ℂ)) =
      ∫ t : ℝ, modeSlice b j f t * ((deriv φ t : ℝ) : ℂ) :=
    integral_congr_ae ((modeSlice_read b j f).symm.mono fun t ht =>
      congrArg (fun z : ℂ => z * ((deriv φ t : ℝ) : ℂ)) ht)
  rw [hg,hf]
  exact scalar_weak_first_derivative (fourier_slice_relation b
    (fun a => Complex.I * (normalTimeFrequency a : ℂ)) h j) φ hφ hc

end Slices

private theorem mode_combination_read (z₁ z₂ z₃ z₄ : ModeL2) (c d : ℂ) :
    (fun a => (z₁ - z₂ - c • z₃ - d • z₄) a) =ᵐ[ScalarModeMeasure]
      fun a => z₁ a - z₂ a - c * z₃ a - d * z₄ a := by
  filter_upwards [Lp.coeFn_sub (z₁ - z₂ - c • z₃) (d • z₄),
    Lp.coeFn_sub (z₁ - z₂) (c • z₃),Lp.coeFn_sub z₁ z₂,Lp.coeFn_smul c z₃,Lp.coeFn_smul d z₄]
    with a h₁ h₂ h₃ hc hd
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h₁ h₂ h₃ hc hd
  rw [h₁,h₂,h₃,hc,hd]

private theorem normal_symbol_as_sum (δ : ℝ) (freq : Bool → ℕ → ℝ) (e : Bool) (a : ℝ × ℕ) :
    let κ := normalShift δ e
    let t := normalTimeFrequency a
    normalSymbol δ freq e a =
      ((freq e a.2 : ℂ)^2) - (-((t : ℂ)^2)) -
        ((2 * κ : ℝ) : ℂ) * (Complex.I * (t : ℂ)) - ((κ^2 : ℝ) : ℂ) := by
  intro κ t
  change ((freq e a.2 : ℂ)^2) - ((κ : ℂ) + Complex.I * (t : ℂ))^2 = _
  push_cast
  ring_nf
  norm_num [Complex.I_sq]

run_cmd recordBoundary "ACTUAL_ANGULAR_SLICE_INVERSE_AND_PLANCHEREL"

set_option linter.unusedTactic false in
theorem the_same_normal_inverse_source_has_exact_angular_square_and_mixed_time_jets :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
    let L := Lp (α := ℝ) V 2 (volume : Measure ℝ);
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (T₀ : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T₀ f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      ∃ Tt Ttt Tw Ttw Tww : L →L[ℂ] L,
        ‖Tt‖ ≤ 1 ∧ ‖Ttt‖ ≤ 1 ∧ ‖Tw‖ ≤ 1 ∧ ‖Ttw‖ ≤ 1 ∧ ‖Tww‖ ≤ 1 ∧
        (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
          fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
          fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Tw f) a) =ᵐ[ScalarModeMeasure]
          fun a => ((ang a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Ttw f) a) =ᵐ[ScalarModeMeasure]
          fun a => (Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
          fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) ∧
        (∀ f : L, ∀ᵐ t ∂(volume : Measure ℝ),
          (T₀ f t, Tww f t) ∈ TB.graph ∧
          (∀ j : ℕ, b.repr (Tw f t) j = (freq e j : ℂ) * b.repr (T₀ f t) j) ∧
          (∀ j : ℕ, b.repr (Ttw f t) j = (freq e j : ℂ) * b.repr (Tt f t) j)) ∧
        (∀ f : L, ∀ (j : ℕ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          let I := fun (g : L) (ψ : ℝ → ℝ) =>
            ∫ t : ℝ, b.repr (g t) j * (ψ t : ℂ) ∂(volume : Measure ℝ);
          I (Tt f) φ = -I (T₀ f) (deriv φ) ∧
          I (Ttt f) φ = -I (Tt f) (deriv φ) ∧
          I (Ttw f) φ = -I (Tw f) (deriv φ)) ∧
        ∀ (δ : ℝ) (B : L →L[ℂ] L),
          (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
            fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
          let κ := normalShift δ e;
          B = Tww - Ttt - ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T₀

    := by
  intro V vNorm vInner vComplete b freq e TB hGraph _hNonneg L F q τ ang T₀ hT₀
  have hq : Measurable q := normalWeight_measurable freq e
  have hτ : Measurable τ := by
    change Measurable normalTimeFrequency
    unfold normalTimeFrequency
    fun_prop
  have hAng : Measurable ang := (measurable_of_countable (freq e)).comp measurable_snd
  let mT : ℝ × ℕ → ℂ := fun a => Complex.I * (τ a : ℂ) / (q a : ℂ)
  let mTT : ℝ × ℕ → ℂ := fun a => -((τ a : ℂ)^2) / (q a : ℂ)
  let mW : ℝ × ℕ → ℂ := fun a => (ang a : ℂ) / (q a : ℂ)
  let mTW : ℝ × ℕ → ℂ := fun a => Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)
  let mWW : ℝ × ℕ → ℂ := fun a => (ang a : ℂ)^2 / (q a : ℂ)
  have hBounds (a : ℝ × ℕ) :
      ‖mT a‖ ≤ 1 ∧ ‖mTT a‖ ≤ 1 ∧ ‖mW a‖ ≤ 1 ∧ ‖mTW a‖ ≤ 1 ∧ ‖mWW a‖ ≤ 1 :=
    five_symbol_bounds (τ a) (ang a)
  obtain ⟨Tt,hTtNorm,hTt⟩ := bounded_physical_multiplier b mT
    ((measurable_const.mul hτ.complex_ofReal).div hq.complex_ofReal) (fun a => (hBounds a).1)
  obtain ⟨Ttt,hTttNorm,hTtt⟩ := bounded_physical_multiplier b mTT
    ((hτ.complex_ofReal.pow_const 2).neg.div hq.complex_ofReal) (fun a => (hBounds a).2.1)
  obtain ⟨Tw,hTwNorm,hTw⟩ := bounded_physical_multiplier b mW
    (hAng.complex_ofReal.div hq.complex_ofReal) (fun a => (hBounds a).2.2.1)
  obtain ⟨Ttw,hTtwNorm,hTtw⟩ := bounded_physical_multiplier b mTW
    (((measurable_const.mul hτ.complex_ofReal).mul hAng.complex_ofReal).div hq.complex_ofReal)
    (fun a => (hBounds a).2.2.2.1)
  obtain ⟨Tww,hTwwNorm,hTww⟩ := bounded_physical_multiplier b mWW
    ((hAng.complex_ofReal.pow_const 2).div hq.complex_ofReal) (fun a => (hBounds a).2.2.2.2)
  have hFactor (A : L →L[ℂ] L) (m : ℝ × ℕ → ℂ)
      (hA : ∀ f : L, (fun a => F (A f) a) =ᵐ[ScalarModeMeasure]
        fun a => (m a / (q a : ℂ)) * F f a) (f : L) :
      (fun a => F (A f) a) =ᵐ[ScalarModeMeasure] fun a => m a * F (T₀ f) a := by
    filter_upwards [hA f,hT₀ f] with a ha h₀
    simp only [ha,h₀,div_eq_mul_inv,mul_assoc]
  have hAngular (f : L) :
      (fun a => F (Tw f) a) =ᵐ[ScalarModeMeasure] fun a => (ang a : ℂ) * F (T₀ f) a :=
    hFactor Tw (fun a => (ang a : ℂ)) hTw f
  have hAngularSquare (f : L) :
      (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure] fun a => (ang a : ℂ)^2 * F (T₀ f) a :=
    hFactor Tww (fun a => (ang a : ℂ)^2) hTww f
  have hMixedAngular (f : L) :
      (fun a => F (Ttw f) a) =ᵐ[ScalarModeMeasure] fun a => (ang a : ℂ) * F (Tt f) a := by
    filter_upwards [hTtw f,hTt f] with a hm ht
    rw [hm,ht]
    simp only [mTW,mT,div_eq_mul_inv]
    ring
  refine ⟨Tt,Ttt,Tw,Ttw,Tww,hTtNorm,hTttNorm,hTwNorm,hTtwNorm,hTwwNorm,
    hTt,hTtt,hTw,hTtw,hTww,?_,?_,?_⟩
  run_tac liftM (recordBoundary "SAME_NORMAL_FOURIER_MAP_AND_FIVE_CLMS")
  · intro f
    have hSquare (j : ℕ) := angular_slices_follow_constant_multiplier b
      (fun j => (freq e j : ℂ)^2) (hAngularSquare f) j
    have hFirst (j : ℕ) := angular_slices_follow_constant_multiplier b
      (fun j => (freq e j : ℂ)) (hAngular f) j
    have hMixed (j : ℕ) := angular_slices_follow_constant_multiplier b
      (fun j => (freq e j : ℂ)) (hMixedAngular f) j
    filter_upwards [ae_all_iff.2 hSquare,ae_all_iff.2 hFirst,ae_all_iff.2 hMixed]
      with t hs hw hm
    exact ⟨(hGraph (T₀ f t) (Tww f t)).2 hs,hw,hm⟩
  · intro f j φ hφ hc I
    have hFirst : (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ)) * F (T₀ f) a :=
      hFactor Tt (fun a => Complex.I * (τ a : ℂ)) hTt f
    have hSecond : (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ)) * F (Tt f) a := by
      filter_upwards [hTtt f,hTt f] with a htt ht
      have hI : (Complex.I * (τ a : ℂ))^2 = -((τ a : ℂ)^2) := by
        rw [mul_pow,Complex.I_sq,neg_one_mul]
      rw [htt,ht]
      change (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a =
        (Complex.I * (τ a : ℂ)) * ((Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a)
      rw [← hI]
      simp only [div_eq_mul_inv]
      ring
    have hMixed : (fun a => F (Ttw f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ)) * F (Tw f) a := by
      filter_upwards [hTtw f,hTw f] with a htw hw
      rw [htw,hw]
      change (Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)) * F f a =
        (Complex.I * (τ a : ℂ)) * (((ang a : ℂ) / (q a : ℂ)) * F f a)
      simp only [div_eq_mul_inv,mul_assoc]
    exact ⟨modal_weak_first_derivative b hFirst j φ hφ hc,
      modal_weak_first_derivative b hSecond j φ hφ hc,
      modal_weak_first_derivative b hMixed j φ hφ hc⟩
  · intro δ B hB κ
    apply ContinuousLinearMap.ext
    intro f
    apply F.injective
    change F (B f) = F (Tww f - Ttt f - ((2 * κ : ℝ) : ℂ) • Tt f - ((κ^2 : ℝ) : ℂ) • T₀ f)
    simp only [map_sub,map_smul]
    apply Lp.ext
    filter_upwards [hB f,hTww f,hTtt f,hTt f,hT₀ f,
      mode_combination_read (F (Tww f)) (F (Ttt f)) (F (Tt f)) (F (T₀ f))
        ((2 * κ : ℝ) : ℂ) ((κ^2 : ℝ) : ℂ)] with a hb hww htt ht h₀ hSum
    rw [hb,hSum,hww,htt,ht,h₀,normal_symbol_as_sum δ freq e a]
    simp only [mWW,mTT,mT,ang,τ,κ,div_eq_mul_inv]
    ring

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets

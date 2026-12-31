import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundaryCartanDataUsesTheSamePhysicalCutoffInverse

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalWeakEquationTestsWithItsEntireActualAngularGraph

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
open scoped ComplexConjugate

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1161:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_02d87253d972_B1161_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev timeVolume := (volume : Measure ℝ)
private abbrev TimeLp (V : Type*) [NormedAddCommGroup V] := Lp V 2 timeVolume

private def modeEval {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (j : ℕ) : V →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap

private theorem modeEval_value {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (j : ℕ) (x : V) : modeEval b j x = b.repr x j := rfl

private theorem mode_memLp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (j : ℕ) {f : ℝ → V} (hf : MemLp f 2 timeVolume) :
    MemLp (fun t => b.repr (f t) j) 2 timeVolume :=
  hf.continuousLinearMap_comp (modeEval b j)

private theorem time_pair_integrable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {f g : ℝ → V} (hf : MemLp f 2 timeVolume) (hg : MemLp g 2 timeVolume) :
    Integrable (fun t => inner ℂ (f t) (g t)) timeVolume :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun t => norm_inner_le_norm (f t) (g t))

private def finiteModes {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (n : ℕ) : V →L[ℂ] V :=
  ∑ j ∈ Finset.range n, (modeEval b j).smulRight (b j)

private theorem finiteModes_value {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (n : ℕ) (x : V) :
    finiteModes b n x = ∑ j ∈ Finset.range n, b.repr x j • b j := by
  simp only [finiteModes,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,modeEval_value]

private theorem finiteModes_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (n : ℕ) (x : V) : ‖finiteModes b n x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have h : ‖finiteModes b n x‖ ^ 2 = ∑ j ∈ Finset.range n, ‖b.repr x j‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),finiteModes_value,b.orthonormal.inner_sum]
    simp only [map_sum,RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]
  rw [h]
  simpa only [b.repr_apply_apply] using
    b.orthonormal.sum_inner_products_le (s := Finset.range n) x

private theorem finite_modes_pairing_limit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (b : HilbertBasis ℕ ℂ V) (g : TimeLp V) {v : ℝ → V}
    (hv : MemLp v 2 timeVolume) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      ∫ t, conj (b.repr (g t) j) * b.repr (v t) j ∂timeVolume)
      atTop (nhds (∫ t, inner ℂ (g t) (v t) ∂timeVolume)) := by
  let G (n : ℕ) (t : ℝ) := inner ℂ (g t) (finiteModes b n (v t))
  let bound (t : ℝ) := ‖g t‖ * ‖v t‖
  have hB : Integrable bound timeVolume := (Lp.memLp g).norm.integrable_mul hv.norm
  have hM (n : ℕ) : AEStronglyMeasurable (G n) timeVolume :=
    (Lp.aestronglyMeasurable g).inner
      ((hv.continuousLinearMap_comp (finiteModes b n)).aestronglyMeasurable)
  have hBound (n : ℕ) : ∀ᵐ t ∂timeVolume, ‖G n t‖ ≤ bound t := by
    filter_upwards with t
    exact (norm_inner_le_norm (g t) (finiteModes b n (v t))).trans
      (mul_le_mul_of_nonneg_left (finiteModes_norm b n (v t)) (norm_nonneg _))
  have hPt (t : ℝ) : Tendsto (fun n => G n t) atTop (nhds (inner ℂ (g t) (v t))) := by
    have hV : Tendsto (fun n => finiteModes b n (v t)) atTop (nhds (v t)) := by
      simpa only [finiteModes_value] using (b.hasSum_repr (v t)).tendsto_sum_nat
    exact (((innerSL ℂ (g t)).continuous).tendsto (v t)).comp hV
  have hLim := tendsto_integral_of_dominated_convergence bound hM hB hBound (ae_of_all _ hPt)
  have hInt (j : ℕ) :
      Integrable (fun t => conj (b.repr (g t) j) * b.repr (v t) j) timeVolume :=
    (mode_memLp b j (Lp.memLp g)).star.integrable_mul (mode_memLp b j hv)
  have hRead (n : ℕ) : (∫ t, G n t ∂timeVolume) =
      ∑ j ∈ Finset.range n, ∫ t, conj (b.repr (g t) j) * b.repr (v t) j ∂timeVolume := by
    have ht (t : ℝ) : G n t =
        ∑ j ∈ Finset.range n, conj (b.repr (g t) j) * b.repr (v t) j := by
      simp only [G,finiteModes_value,inner_sum,inner_smul_right,b.repr_apply_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_conj_symm]
      exact mul_comm _ _
    simp_rw [ht]
    exact integral_finsetSum _ (fun j _ => hInt j)
  simpa only [hRead] using hLim

run_cmd recordBoundary "ACTUAL_FINITE_HILBERT_TESTS_CONVERGE_IN_PAIRING"

private theorem deriv_of_linear_read {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {f : ℝ → E}
    (hf : Differentiable ℝ f) :
    deriv (fun t => A (f t)) = fun t => A (deriv f t) := by
  funext t
  exact (A.hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt).deriv

private theorem split_complex_test_integral (g ψ : ℝ → ℂ)
    (hg : MemLp g 2 timeVolume) (hψ : MemLp ψ 2 timeVolume) :
    (∫ t, conj (g t) * ψ t ∂timeVolume) =
      (∫ t, conj (g t) * ((ψ t).re : ℂ) ∂timeVolume) +
        (∫ t, conj (g t) * ((ψ t).im : ℂ) ∂timeVolume) * Complex.I := by
  have hRe : MemLp (fun t => ((ψ t).re : ℂ)) 2 timeVolume :=
    hψ.continuousLinearMap_comp (Complex.ofRealCLM.comp Complex.reCLM)
  have hIm : MemLp (fun t => ((ψ t).im : ℂ)) 2 timeVolume :=
    hψ.continuousLinearMap_comp (Complex.ofRealCLM.comp Complex.imCLM)
  have hA : Integrable (fun t => conj (g t) * ((ψ t).re : ℂ)) timeVolume :=
    hg.star.integrable_mul hRe
  have hB : Integrable (fun t => conj (g t) * ((ψ t).im : ℂ)) timeVolume :=
    hg.star.integrable_mul hIm
  rw [← integral_mul_const,← integral_add hA (hB.mul_const Complex.I)]
  apply integral_congr_ae
  filter_upwards with t
  change conj (g t) * ψ t =
    conj (g t) * ((ψ t).re : ℂ) + (conj (g t) * ((ψ t).im : ℂ)) * Complex.I
  conv_lhs => rw [← Complex.re_add_im (ψ t),mul_add,← mul_assoc]

private theorem conjugated_real_weak_test (g g' : ℝ → ℂ) (φ : ℝ → ℝ)
    (h : (∫ t, g' t * (φ t : ℂ) ∂timeVolume) =
      -(∫ t, g t * ((deriv φ t : ℝ) : ℂ) ∂timeVolume)) :
    (∫ t, conj (g' t) * (φ t : ℂ) ∂timeVolume) =
      -(∫ t, conj (g t) * ((deriv φ t : ℝ) : ℂ) ∂timeVolume) := by
  simpa only [map_neg,← integral_conj,map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) h

private theorem complex_time_weak_test (g g' ψ : ℝ → ℂ)
    (hg : MemLp g 2 timeVolume) (hg' : MemLp g' 2 timeVolume)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hWeak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, g' t * (φ t : ℂ) ∂timeVolume) =
        -(∫ t, g t * ((deriv φ t : ℝ) : ℂ) ∂timeVolume)) :
    (∫ t, conj (g' t) * ψ t ∂timeVolume) =
      -(∫ t, conj (g t) * deriv ψ t ∂timeVolume) := by
  let ψR (t : ℝ) := (ψ t).re
  let ψI (t : ℝ) := (ψ t).im
  have hR : ContDiff ℝ ∞ ψR := Complex.reCLM.contDiff.comp hψ
  have hI : ContDiff ℝ ∞ ψI := Complex.imCLM.contDiff.comp hψ
  have hcR : HasCompactSupport ψR := hc.comp_left (g := Complex.reCLM) (map_zero _)
  have hcI : HasCompactSupport ψI := hc.comp_left (g := Complex.imCLM) (map_zero _)
  have h0 := conjugated_real_weak_test g g' ψR (hWeak ψR hR hcR)
  have h1 := conjugated_real_weak_test g g' ψI (hWeak ψI hI hcI)
  have hR' : deriv ψR = fun t => (deriv ψ t).re :=
    deriv_of_linear_read Complex.reCLM (hψ.differentiable (by simp))
  have hI' : deriv ψI = fun t => (deriv ψ t).im :=
    deriv_of_linear_read Complex.imCLM (hψ.differentiable (by simp))
  rw [hR'] at h0
  rw [hI'] at h1
  have hLp : MemLp ψ 2 timeVolume := hψ.continuous.memLp_of_hasCompactSupport hc
  have hDeriv : MemLp (deriv ψ) 2 timeVolume :=
    (hψ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
  rw [split_complex_test_integral g' ψ hg' hLp,
    split_complex_test_integral g (deriv ψ) hg hDeriv]
  change (∫ t, conj (g' t) * (ψR t : ℂ) ∂timeVolume) +
    (∫ t, conj (g' t) * (ψI t : ℂ) ∂timeVolume) * Complex.I = _
  rw [h0,h1]
  ring

private theorem weak_time_against_full_test {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    (g g' : TimeLp V) (φ : ℝ → V) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hWeak : ∀ (j : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ t, b.repr (g' t) j * (ψ t : ℂ) ∂timeVolume) =
        -(∫ t, b.repr (g t) j * ((deriv ψ t : ℝ) : ℂ) ∂timeVolume)) :
    (∫ t, inner ℂ (g' t) (φ t) ∂timeVolume) =
      -(∫ t, inner ℂ (g t) (deriv φ t) ∂timeVolume) := by
  have hMode (j : ℕ) : (∫ t, conj (b.repr (g' t) j) * b.repr (φ t) j ∂timeVolume) =
      -(∫ t, conj (b.repr (g t) j) * b.repr (deriv φ t) j ∂timeVolume) := by
    let A := (modeEval b j).restrictScalars ℝ
    let ψ (t : ℝ) := A (φ t)
    have hψ : ContDiff ℝ ∞ ψ := A.contDiff.comp hφ
    have hψc : HasCompactSupport ψ := hc.comp_left (g := A) (map_zero A)
    have hComp : deriv ψ = fun t => A (deriv φ t) :=
      deriv_of_linear_read A (hφ.differentiable (by simp))
    have h := complex_time_weak_test (fun t => b.repr (g t) j) (fun t => b.repr (g' t) j) ψ
      (mode_memLp b j (Lp.memLp g)) (mode_memLp b j (Lp.memLp g')) hψ hψc (hWeak j)
    rw [hComp] at h
    exact h
  have hPhi : MemLp φ 2 timeVolume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hPhi' : MemLp (deriv φ) 2 timeVolume :=
    (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
  have hLeft := finite_modes_pairing_limit b g' hPhi
  have hRight := (finite_modes_pairing_limit b g hPhi').neg
  have hEq : (fun n : ℕ => ∑ j ∈ Finset.range n,
        ∫ t, conj (b.repr (g' t) j) * b.repr (φ t) j ∂timeVolume) =
      (fun n : ℕ => -(∑ j ∈ Finset.range n,
        ∫ t, conj (b.repr (g t) j) * b.repr (deriv φ t) j ∂timeVolume)) := by
    funext n
    simp_rw [hMode]
    rw [Finset.sum_neg_distrib]
  rw [hEq] at hLeft
  exact tendsto_nhds_unique hLeft hRight

run_cmd recordBoundary "ACTUAL_TIME_WEAK_IDENTITIES_FOR_FULL_VECTOR_TESTS"

private theorem angular_modes_are_symmetric {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    (f : ℕ → ℝ) (x z v w : V)
    (hz : ∀ j, b.repr z j = ((f j : ℂ)^2) * b.repr x j)
    (hw : ∀ j, b.repr w j = ((f j : ℂ)^2) * b.repr v j) :
    inner ℂ z v = inner ℂ x w := by
  have hSum (x y : V) :
      HasSum (fun j => conj (b.repr x j) * b.repr y j) (inner ℂ x y) := by
    simpa only [b.repr_apply_apply,inner_conj_symm] using b.hasSum_inner_mul_inner x y
  have hTerm (j : ℕ) :
      conj (b.repr z j) * b.repr v j = conj (b.repr x j) * b.repr w j := by
    rw [hz j,hw j,map_mul,map_pow,Complex.conj_ofReal]
    ring
  have hl := hSum z v
  rw [funext hTerm] at hl
  exact hl.unique (hSum x w)

private theorem same_fourier_map {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    (S T : TimeLp V →L[ℂ] TimeLp V)
    (h : ∀ f : TimeLp V, (fun a => scalarFourierModes b (S f) a) =ᵐ[ScalarModeMeasure]
      fun a => scalarFourierModes b (T f) a) : S = T := by
  apply ContinuousLinearMap.ext
  intro f
  apply (scalarFourierModes b).injective
  exact Lp.ext (h f)

private theorem time_inner_from_ae {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (g p : TimeLp V) {v : ℝ → V}
    (h : (fun t => p t) =ᵐ[timeVolume] v) :
    inner ℂ g p = ∫ t, inner ℂ (g t) (v t) ∂timeVolume := by
  change (∫ t, inner ℂ (g t) (p t) ∂timeVolume) = _
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

private theorem normal_test_pairing_algebra {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x xt xtt xww v vt vtt w : E) (drift shift : ℝ)
    (hAngular : inner ℂ xww v = inner ℂ x w)
    (hFirst : inner ℂ xt v = -inner ℂ x vt)
    (hSecond : inner ℂ xtt v = inner ℂ x vtt) :
    inner ℂ (xww - xtt - (drift : ℂ) • xt - (shift : ℂ) • x) v =
      inner ℂ x (w - vtt + (drift : ℂ) • vt - (shift : ℂ) • v) := by
  simp only [inner_sub_left,inner_smul_left,inner_add_right,inner_sub_right,inner_smul_right,
    hAngular,hFirst,hSecond,Complex.conj_ofReal]
  ring
run_cmd recordBoundary "SAME_ANGULAR_GRAPH_SYMMETRY_AND_MODE_MAP_INJECTIVITY"

theorem the_same_weighted_normal_source_satisfies_the_full_angular_graph_test_identity :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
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
      ∀ (f : L) (phi : ℝ → V), ContDiff ℝ ∞ phi → HasCompactSupport phi →
        ∀ w : L, (∀ᵐ t ∂dt, (phi t,w t) ∈ TB.graph) →
        let adjTest := fun t => w t - deriv (deriv phi) t +
          ((2 * κ : ℝ) : ℂ) • deriv phi t - ((κ ^ 2 : ℝ) : ℂ) • phi t;
        Integrable (fun t => inner ℂ (B f t) (phi t)) dt ∧
        Integrable (fun t => inner ℂ (T0 f t) (adjTest t)) dt ∧
        (∫ t : ℝ, inner ℂ (B f t) (phi t) ∂dt) = ∫ t : ℝ, inner ℂ (T0 f t) (adjTest t) ∂dt
:= by
  intro V _ _ _ b freq e TB hTB hFreq dt L F q τ ang δ T0 Tt Ttt Tww B h0 ht htt hww hB κ
  obtain ⟨Pt,Ptt,Pw,Ptw,Pww,_,_,_,_,_,hPt,hPtt,_,_,hPww,hGraph,hWeak,hSymbol⟩ :=
    the_same_normal_inverse_source_has_exact_angular_square_and_mixed_time_jets
      V b freq e TB hTB hFreq T0 h0
  have heTt : Pt = Tt := same_fourier_map b Pt Tt (fun f => (hPt f).trans (ht f).symm)
  have heTtt : Ptt = Ttt := same_fourier_map b Ptt Ttt (fun f => (hPtt f).trans (htt f).symm)
  have heTww : Pww = Tww := same_fourier_map b Pww Tww (fun f => (hPww f).trans (hww f).symm)
  simp only [heTt,heTtt,heTww] at hGraph hWeak hSymbol
  have hLinear := hSymbol δ B hB
  intro f φ hφ hc w hw adjTest
  have hφ1 := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ2 := (contDiff_infty_iff_deriv.mp hφ1).2
  have hφLp : MemLp φ 2 timeVolume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hφ1Lp : MemLp (deriv φ) 2 timeVolume :=
    hφ1.continuous.memLp_of_hasCompactSupport hc.deriv
  have hφ2Lp : MemLp (deriv (deriv φ)) 2 timeVolume :=
    hφ2.continuous.memLp_of_hasCompactSupport hc.deriv.deriv
  have htWeak (ψ : ℝ → V) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
      (∫ t, inner ℂ (Tt f t) (ψ t) ∂timeVolume) =
        -(∫ t, inner ℂ (T0 f t) (deriv ψ t) ∂timeVolume) :=
    weak_time_against_full_test b (T0 f) (Tt f) ψ hψ hcψ
      (fun j χ hχ hcχ => (hWeak f j χ hχ hcχ).1)
  have httWeak : (∫ t, inner ℂ (Ttt f t) (φ t) ∂timeVolume) =
      ∫ t, inner ℂ (T0 f t) (deriv (deriv φ) t) ∂timeVolume := by
    rw [weak_time_against_full_test b (Tt f) (Ttt f) φ hφ hc
      (fun j χ hχ hcχ => (hWeak f j χ hχ hcχ).2.1),htWeak (deriv φ) hφ1 hc.deriv,neg_neg]
  have hAngular : (∫ t, inner ℂ (Tww f t) (φ t) ∂timeVolume) =
      ∫ t, inner ℂ (T0 f t) (w t) ∂timeVolume := by
    apply integral_congr_ae
    filter_upwards [hGraph f,hw] with t hgf hwf
    exact angular_modes_are_symmetric b (freq e) (T0 f t) (Tww f t) (φ t) (w t)
      ((hTB _ _).1 hgf.1) ((hTB _ _).1 hwf)
  let p0 := hφLp.toLp φ
  let p1 := hφ1Lp.toLp (deriv φ)
  let p2 := hφ2Lp.toLp (deriv (deriv φ))
  let c1 : ℂ := ((2 * κ : ℝ) : ℂ)
  let c2 : ℂ := ((κ ^ 2 : ℝ) : ℂ)
  let p := w - p2 + c1 • p1 - c2 • p0
  have hAEp : (fun t => p t) =ᵐ[timeVolume] adjTest := by
    filter_upwards [Lp.coeFn_sub (w - p2 + c1 • p1) (c2 • p0),
      Lp.coeFn_add (w-p2) (c1 • p1),Lp.coeFn_sub w p2,Lp.coeFn_smul c1 p1,Lp.coeFn_smul c2 p0,
      hφLp.coeFn_toLp,hφ1Lp.coeFn_toLp,hφ2Lp.coeFn_toLp] with t hp ha hs h1 h2 h0R h1R h2R
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply] at hp ha hs h1 h2
    change (w - p2 + c1 • p1 - c2 • p0) t =
      w t - deriv (deriv φ) t + c1 • deriv φ t - c2 • φ t
    rw [hp,ha,hs,h1,h2,h0R,h1R,h2R]
  have hPairA : inner ℂ (Tww f) p0 = inner ℂ (T0 f) w := by
    rw [time_inner_from_ae (Tww f) p0 hφLp.coeFn_toLp,
      time_inner_from_ae (T0 f) w (EventuallyEq.rfl)]
    exact hAngular
  have hPairT : inner ℂ (Tt f) p0 = -inner ℂ (T0 f) p1 := by
    rw [time_inner_from_ae (Tt f) p0 hφLp.coeFn_toLp,
      time_inner_from_ae (T0 f) p1 hφ1Lp.coeFn_toLp]
    exact htWeak φ hφ hc
  have hPairTT : inner ℂ (Ttt f) p0 = inner ℂ (T0 f) p2 := by
    rw [time_inner_from_ae (Ttt f) p0 hφLp.coeFn_toLp,
      time_inner_from_ae (T0 f) p2 hφ2Lp.coeFn_toLp]
    exact httWeak
  have hBf : B f = Tww f - Ttt f - c1 • Tt f - c2 • T0 f := by
    simpa only [_root_.sub_apply,_root_.smul_apply] using congrArg (fun A : L →L[ℂ] L => A f) hLinear
  refine ⟨time_pair_integrable (Lp.memLp (B f)) hφLp,
    time_pair_integrable (Lp.memLp (T0 f)) (MemLp.ae_eq hAEp (Lp.memLp p)),?_⟩
  rw [← time_inner_from_ae (B f) p0 hφLp.coeFn_toLp,← time_inner_from_ae (T0 f) p hAEp,hBf]
  change inner ℂ (Tww f - Ttt f - c1 • Tt f - c2 • T0 f) p0 =
    inner ℂ (T0 f) (w - p2 + c1 • p1 - c2 • p0)
  exact normal_test_pairing_algebra (T0 f) (Tt f) (Ttt f) (Tww f) p0 p1 p2 w
    (2 * κ) (κ ^ 2) hPairA hPairT hPairTT

run_cmd recordBoundary "EXACT_WEIGHTED_GRAPH_TEST_IDENTITY_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalWeakEquationTestsWithItsEntireActualAngularGraph

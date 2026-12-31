import KnotHolonomy.ProofExecution20261113.OriginalASDNormalModeTimeCutoffIsCompactByItsLiteralFourierKernel
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets

universe u

open Function _root_.Topology
open scoped FourierTransform BigOperators ComplexConjugate
open KnotHolonomy.ProofExecution20261113.OriginalASDNormalModeTimeCutoffIsCompactByItsLiteralFourierKernel

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1134:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2a6a79c6e692_B1134_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

universe v

private abbrev TimeL2 (V : Type u) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 (volume : Measure ℝ)

private theorem bounded_complex_mul
    {X : Type v} [MeasurableSpace X] (μ : Measure X)
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (m : X → ℂ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖m x‖ ≤ C) :
    ∃ T : Lp V 2 μ →L[ℂ] Lp V 2 μ, ‖T‖ ≤ C ∧
      ∀ f : Lp V 2 μ, (fun x => T f x) =ᵐ[μ] fun x => m x • f x := by
  have hMem (f : Lp V 2 μ) : MemLp (fun x => m x • f x) 2 μ :=
    (Lp.memLp f).of_le_mul (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _))
  let T (f : Lp V 2 μ) : Lp V 2 μ := (hMem f).toLp _
  have hValue (f : Lp V 2 μ) : (fun x => T f x) =ᵐ[μ] fun x => m x • f x :=
    (hMem f).coeFn_toLp
  let L : Lp V 2 μ →ₗ[ℂ] Lp V 2 μ :=
    { toFun := T
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hValue (f+g), hValue f, hValue g, Lp.coeFn_add f g,
          Lp.coeFn_add (T f) (T g)] with x hfg hf hg hsum hTsum
        simp only [Pi.add_apply] at hsum hTsum
        rw [hfg,hTsum,hsum,smul_add,hf,hg]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hValue (c • f), hValue f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (T f)] with x hcf hf hsmul hTsmul
        simp only [Pi.smul_apply] at hsmul hTsmul
        change T (c • f) x = (c • T f) x
        rw [hcf,hTsmul,hsmul,hf,smul_comm] }
  have hL (f : Lp V 2 μ) : ‖L f‖ ≤ C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hValue f] with x hx
    rw [show L f x = T f x from rfl,hx,norm_smul]
    exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)
  exact ⟨L.mkContinuous C hL,L.mkContinuous_norm_le hC hL,hValue⟩

section ModeCalculus

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private def timeSlice (b : HilbertBasis ℕ ℂ V) (j : ℕ) : TimeL2 V →L[ℂ] TimeL2 ℂ :=
  (innerSL ℂ (b j)).compLpL 2 (volume : Measure ℝ)

private theorem timeSlice_value (b : HilbertBasis ℕ ℂ V) (j : ℕ) (f : TimeL2 V) :
    (fun t => timeSlice b j f t) =ᵐ[(volume : Measure ℝ)] fun t => b.repr (f t) j := by
  simpa only [timeSlice,innerSL_apply_apply,HilbertBasis.repr_apply_apply] using
    (innerSL ℂ (b j)).coeFn_compLpL (p := 2) f

private def timeInsert (b : HilbertBasis ℕ ℂ V) (j : ℕ) : TimeL2 ℂ →L[ℂ] TimeL2 V :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (b j)).compLpL 2 (volume : Measure ℝ)

private theorem timeInsert_value (b : HilbertBasis ℕ ℂ V) (j : ℕ) (f : TimeL2 ℂ) :
    (fun t => timeInsert b j f t) =ᵐ[(volume : Measure ℝ)] fun t => (f t) • b j := by
  simpa only [timeInsert,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply] using
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (b j)).coeFn_compLpL (p := 2) f

private theorem timeSlice_insert (b : HilbertBasis ℕ ℂ V) (i j : ℕ) (f : TimeL2 ℂ) :
    timeSlice b i (timeInsert b j f) = if i = j then f else 0 := by
  apply Lp.ext
  filter_upwards [timeSlice_value b i (timeInsert b j f),timeInsert_value b j f,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with t hi hj hz
  rw [hi,hj,HilbertBasis.repr_apply_apply,inner_smul_right]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one i]
    simp
  · rw [ite_eq_right h,b.orthonormal.inner_eq_zero h,mul_zero]
    exact hz.symm

private theorem timeSlice_ext (b : HilbertBasis ℕ ℂ V) {f g : TimeL2 V}
    (h : ∀ j : ℕ, timeSlice b j f = timeSlice b j g) : f = g := by
  have hAE (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), b.repr (f t) j = b.repr (g t) j := by
    filter_upwards [timeSlice_value b j f,timeSlice_value b j g] with t hf hg
    rw [← hf, ← hg, h j]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hAE] with t ht
  apply b.repr.injective
  apply lp.ext
  funext j
  exact ht j

variable [CompleteSpace V]

private theorem modal_map_norm_le (b : HilbertBasis ℕ ℂ V)
    (T : TimeL2 V →L[ℂ] TimeL2 V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : TimeL2 V, ∀ᵐ a ∂ScalarModeMeasure,
      ‖scalarFourierModes b (T f) a‖ ≤ C * ‖scalarFourierModes b f a‖) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun f => ?_
  let FI := (Lp.fourierTransformₗᵢ ℝ V).trans (jointModeEquiv b)
  have hNorm (g : TimeL2 V) : ‖scalarFourierModes b g‖ = ‖g‖ := FI.norm_map g
  rw [← hNorm (T f), ← hNorm f]
  exact Lp.norm_le_mul_norm_of_ae_le_mul (h f)

private theorem modal_multiplier (b : HilbertBasis ℕ ℂ V)
    (m : ℝ × ℕ → ℂ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ a, ‖m a‖ ≤ C) :
    ∃ T : TimeL2 V →L[ℂ] TimeL2 V, ‖T‖ ≤ C ∧
      ∀ f : TimeL2 V, (fun a => scalarFourierModes b (T f) a) =ᵐ[ScalarModeMeasure]
        fun a => m a * scalarFourierModes b f a := by
  obtain ⟨S,_,hS⟩ := bounded_complex_mul ScalarModeMeasure ℂ m hm hC hBound
  let F := scalarFourierModes b
  let T := F.symm.toContinuousLinearMap.comp (S.comp F.toContinuousLinearMap)
  have hTF (f : TimeL2 V) :
      (fun a => F (T f) a) =ᵐ[ScalarModeMeasure] fun a => m a * F f a := by
    have hFT : F (T f) = S (F f) := F.apply_symm_apply _
    rw [hFT]
    exact hS (F f)
  refine ⟨T,modal_map_norm_le b T hC ?_,hTF⟩
  intro f
  filter_upwards [hTF f] with a ha
  change ‖F (T f) a‖ ≤ C * ‖F f a‖
  rw [ha,norm_mul]
  exact mul_le_mul_of_nonneg_right (hBound a) (norm_nonneg _)

private theorem ae_joint_slice {f g : ℝ × ℕ → ℂ}
    (h : f =ᵐ[ScalarModeMeasure] g) (j : ℕ) :
    (fun t => f (t,j)) =ᵐ[(volume : Measure ℝ)] fun t => g (t,j) :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ ht => Measure.ae_count_iff.mp ht j

private theorem ae_joint_of_slices {f g : ℝ × ℕ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ j : ℕ, (fun t => f (t,j)) =ᵐ[(volume : Measure ℝ)] fun t => g (t,j)) :
    f =ᵐ[ScalarModeMeasure] g := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg)).mpr
  filter_upwards [ae_all_iff.mpr h] with t ht
  exact Measure.ae_count_iff.mpr ht

end ModeCalculus

run_cmd recordBoundary "ORIGINAL_MODAL_MULTIPLIER_AND_MODE_READS_CHECKED"

private def normalizedValueWeight (freq : Bool → ℕ → ℝ) (e : Bool) (a : ℝ × ℕ) : ℂ :=
  (normalWeight freq e a : ℂ)⁻¹

private def normalizedDerivativeWeight (freq : Bool → ℕ → ℝ) (e : Bool) (a : ℝ × ℕ) : ℂ :=
  (Complex.I * (normalTimeFrequency a : ℂ)) / (normalWeight freq e a : ℂ)

private theorem normalized_weights_measurable (freq : Bool → ℕ → ℝ) (e : Bool) :
    Measurable (normalizedValueWeight freq e) ∧ Measurable (normalizedDerivativeWeight freq e) := by
  have ht : Measurable normalTimeFrequency := by unfold normalTimeFrequency; fun_prop
  have hq := (normalWeight_measurable freq e).complex_ofReal
  exact ⟨hq.inv, (measurable_const.mul ht.complex_ofReal).div hq⟩

private theorem normalized_derivative_norm (freq : Bool → ℕ → ℝ) (e : Bool) (a : ℝ × ℕ) :
    ‖normalizedDerivativeWeight freq e a‖ =
      |normalTimeFrequency a| / normalWeight freq e a := by
  simp only [normalizedDerivativeWeight,norm_div,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (normalWeight_pos freq e a)]

private theorem normalized_weights_bound (freq : Bool → ℕ → ℝ) (e : Bool) (a : ℝ × ℕ) :
    ‖normalizedValueWeight freq e a‖ ≤ 1 ∧ ‖normalizedDerivativeWeight freq e a‖ ≤ 1 := by
  refine ⟨?_,?_⟩
  · simpa only [normalizedValueWeight,one_div] using normalWeight_reciprocal_bound freq e a
  · rw [normalized_derivative_norm, div_le_iff₀ (normalWeight_pos freq e a), one_mul]
    unfold normalWeight
    nlinarith [sq_abs (normalTimeFrequency a),sq_nonneg (|normalTimeFrequency a|-1),
      sq_nonneg (freq e a.2)]

private theorem normalized_weights_tail (freq : Bool → ℕ → ℝ) (e : Bool) (a : ℝ × ℕ) (n : ℕ)
    (h : (n : ℝ) + 1 < freq e a.2) :
    ‖normalizedValueWeight freq e a‖ ≤ normalTestScale n ∧
      ‖normalizedDerivativeWeight freq e a‖ ≤ normalTestScale n := by
  let N := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hh : N < freq e a.2 := h
  have hω : 0 ≤ freq e a.2 := (hN.trans hh).le
  have hNq : N ≤ normalWeight freq e a := by
    have hsq : N ^ 2 ≤ freq e a.2 ^ 2 := (sq_le_sq₀ hN.le hω).2 hh.le
    unfold normalWeight
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hN1),sq_nonneg (normalTimeFrequency a)]
  have hProd : |normalTimeFrequency a| * N ≤ normalWeight freq e a := by
    calc
      |normalTimeFrequency a| * N ≤ |normalTimeFrequency a| * freq e a.2 :=
        mul_le_mul_of_nonneg_left hh.le (abs_nonneg _)
      _ ≤ normalWeight freq e a := by
        unfold normalWeight
        nlinarith [sq_abs (normalTimeFrequency a),sq_nonneg (|normalTimeFrequency a|-freq e a.2),
          mul_nonneg (abs_nonneg (normalTimeFrequency a)) hω]
  constructor
  · rw [normalizedValueWeight,norm_inv,Complex.norm_real,Real.norm_of_nonneg (normalWeight_pos freq e a).le]
    exact inv_anti₀ hN hNq
  · rw [normalized_derivative_norm]
    change |normalTimeFrequency a| / normalWeight freq e a ≤ N⁻¹
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ (normalWeight_pos freq e a) hN).2 (by simpa only [one_mul] using hProd)

private theorem scalar_weak_derivative_from_actual_fourier (x d : TimeL2 ℂ)
    (hF : (fun t => Lp.fourierTransformₗᵢ ℝ ℂ d t) =ᵐ[(volume : Measure ℝ)]
      fun t => (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) * Lp.fourierTransformₗᵢ ℝ ℂ x t) :
    ∀ (phi : ℝ → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
      (∫ t : ℝ, d t * (phi t : ℂ) ∂(volume : Measure ℝ)) =
        -(∫ t : ℝ, x t * ((deriv phi t : ℝ) : ℂ) ∂(volume : Measure ℝ)) := by
  intro phi hphi hphiCompact
  let c : ℝ → ℂ := fun t => (phi t : ℂ)
  have hC : HasCompactSupport c := hphiCompact.comp_left Complex.ofReal_zero
  have hc : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp hphi
  let s : SchwartzMap ℝ ℂ := hC.toSchwartzMap hc
  let ds := SchwartzMap.derivCLM ℂ ℂ s
  have hds (t : ℝ) : ds t = ((deriv phi t : ℝ) : ℂ) := by
    change deriv c t = ((deriv phi t : ℝ) : ℂ)
    have hd := ((hphi.differentiable (by simp)) t).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
  calc
    (∫ t : ℝ, d t * (phi t : ℂ)) = scalarSchwartzPair d s := by
      apply integral_congr_ae
      exact .of_forall fun t => by
        change d t * (phi t : ℂ) = d t * conj (phi t : ℂ)
        rw [Complex.conj_ofReal]
    _ = -scalarSchwartzPair x ds := by
      rw [scalarSchwartzPair_plancherel d s,scalarSchwartzPair_plancherel x ds]
      unfold scalarSchwartzPair
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hF] with t ht
      rw [ht,show 𝓕 ds t = (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) * 𝓕 s t from
        schwartz_fourier_deriv_apply s t]
      simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
      push_cast
      ring
    _ = -(∫ t : ℝ, x t * ((deriv phi t : ℝ) : ℂ)) := by
      congr 1
      apply integral_congr_ae
      exact .of_forall fun t => by
        change x t * conj (ds t) = x t * ((deriv phi t : ℝ) : ℂ)
        rw [hds,Complex.conj_ofReal]

section WeakDerivative
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem modal_pairing (b : HilbertBasis ℕ ℂ V) (j : ℕ) (f : TimeL2 V) (phi : ℝ → ℝ) :
    (∫ t : ℝ, timeSlice b j f t * (phi t : ℂ)) =
      ∫ t : ℝ, b.repr (f t) j * (phi t : ℂ) := by
  apply integral_congr_ae
  filter_upwards [timeSlice_value b j f] with t ht
  rw [ht]

private theorem same_modal_weak_derivative
    (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (T0 T1 : TimeL2 V →L[ℂ] TimeL2 V)
    (hF0 : ∀ f : TimeL2 V, (fun a => scalarFourierModes b (T0 f) a) =ᵐ[ScalarModeMeasure]
      fun a => normalizedValueWeight freq e a * scalarFourierModes b f a)
    (hF1 : ∀ f : TimeL2 V, (fun a => scalarFourierModes b (T1 f) a) =ᵐ[ScalarModeMeasure]
      fun a => normalizedDerivativeWeight freq e a * scalarFourierModes b f a)
    (f d : TimeL2 V) :
    d = T1 f ↔ ∀ (j : ℕ) (phi : ℝ → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
      (∫ t : ℝ, b.repr (d t) j * (phi t : ℂ)) =
        -(∫ t : ℝ, b.repr (T0 f t) j * ((deriv phi t : ℝ) : ℂ)) := by
  have hWeak (j : ℕ) (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) :
      (∫ t : ℝ, b.repr (T1 f t) j * (phi t : ℂ)) =
        -(∫ t : ℝ, b.repr (T0 f t) j * ((deriv phi t : ℝ) : ℂ)) := by
    have hF : (fun t => Lp.fourierTransformₗᵢ ℝ ℂ (timeSlice b j (T1 f)) t) =ᵐ[(volume : Measure ℝ)]
        fun t => (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) *
          Lp.fourierTransformₗᵢ ℝ ℂ (timeSlice b j (T0 f)) t := by
      filter_upwards [ae_joint_slice (hF0 f) j,ae_joint_slice (hF1 f) j,
        scalarFourierModes_slice_scalar b (T0 f) j,
        scalarFourierModes_slice_scalar b (T1 f) j] with t h0 h1 h0s h1s
      change scalarFourierModes b (T0 f) (t,j) =
        Lp.fourierTransformₗᵢ ℝ ℂ (timeSlice b j (T0 f)) t at h0s
      change scalarFourierModes b (T1 f) (t,j) =
        Lp.fourierTransformₗᵢ ℝ ℂ (timeSlice b j (T1 f)) t at h1s
      rw [← h0s,← h1s,h0,h1]
      simp only [normalizedValueWeight,normalizedDerivativeWeight,normalTimeFrequency,div_eq_mul_inv]
      ring
    simpa only [modal_pairing] using scalar_weak_derivative_from_actual_fourier
      (timeSlice b j (T0 f)) (timeSlice b j (T1 f)) hF phi hphi hc
  constructor
  · rintro rfl
    exact hWeak
  · intro h
    apply timeSlice_ext b
    intro j
    apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (timeSlice b j d)).locallyIntegrable (by norm_num))
      ((Lp.memLp (timeSlice b j (T1 f))).locallyIntegrable (by norm_num))
    intro phi hphi hpc
    have heq (z : TimeL2 V) :
        (∫ t : ℝ, phi t • timeSlice b j z t) = ∫ t : ℝ, b.repr (z t) j * (phi t : ℂ) := by
      rw [← modal_pairing b j z phi]
      apply integral_congr_ae
      exact .of_forall fun t => by simp only [Complex.real_smul,mul_comm]
    rw [heq d,heq (T1 f),h j phi hphi hpc,hWeak j phi hphi hpc]

end WeakDerivative

run_cmd recordBoundary "ORIGINAL_WEAK_FIRST_TIME_DERIVATIVE_AND_LITERAL_WEIGHTS_CHECKED"

section CompactLocalization

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem cutoff_commutes_with_insert
    (b : HilbertBasis ℕ ℂ V) (chi : ℝ → ℝ)
    (M : TimeL2 V →L[ℂ] TimeL2 V) (Mc : TimeL2 ℂ →L[ℂ] TimeL2 ℂ)
    (hM : ∀ f : TimeL2 V, (fun t => M f t) =ᵐ[(volume : Measure ℝ)]
      fun t => (chi t : ℂ) • f t)
    (hMc : ∀ f : TimeL2 ℂ, (fun t => Mc f t) =ᵐ[(volume : Measure ℝ)]
      fun t => (chi t : ℂ) * f t) (j : ℕ) (f : TimeL2 ℂ) :
    M (timeInsert b j f) = timeInsert b j (Mc f) := by
  apply Lp.ext
  filter_upwards [hM (timeInsert b j f),timeInsert_value b j f,
    timeInsert_value b j (Mc f),hMc f] with t h1 h2 h3 h4
  rw [h1,h2,h3,h4,smul_smul]

omit [CompleteSpace V] in
private theorem time_operator_tendsto_of_norm
    (C : ℕ → TimeL2 V →L[ℂ] TimeL2 V) (T : TimeL2 V →L[ℂ] TimeL2 V)
    (er : ℕ → ℝ) (hlim : Tendsto er atTop (𝓝 0))
    (h : ∀ n, ‖C n - T‖ ≤ er n) : Tendsto C atTop (𝓝 T) := by
  have hne (n : ℕ) : 0 ≤ er n := (ContinuousLinearMap.opNorm_nonneg (C n - T)).trans (h n)
  have hZero : Tendsto (fun n => C n - T) atTop (𝓝 (0 : TimeL2 V →L[ℂ] TimeL2 V)) := by
    refine ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff.mpr ?_
    rintro ⟨s,U⟩ ⟨hs,hU⟩
    obtain ⟨B,hB⟩ := (NormedSpace.isVonNBounded_iff' ℂ).mp hs
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
    let b := max B 0
    have hb : 0 ≤ b := le_max_right B 0
    have hReal : Tendsto (fun n => er n * b) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hlim.mul (tendsto_const_nhds (x := b))
    filter_upwards [Metric.tendsto_nhds.mp hReal ε hε] with n hn
    intro x hx
    have hxnorm : ‖x‖ ≤ b := (hB x hx).trans (le_max_left B 0)
    apply hBall
    rw [Metric.mem_ball,dist_eq_norm,sub_zero]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (hne n) hb)] at hn
    calc
      ‖(C n - T) x‖ ≤ ‖C n - T‖ * ‖x‖ := (C n - T).le_opNorm x
      _ ≤ er n * ‖x‖ := mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)
      _ ≤ er n * b := mul_le_mul_of_nonneg_left hxnorm (hne n)
      _ < ε := hn
  simpa only [sub_add_cancel,zero_add] using hZero.add (tendsto_const_nhds (x := T))

private theorem localized_modal_multiplier_compact
    (b : HilbertBasis ℕ ℂ V) (freqAt : ℕ → ℝ)
    (hFinite : ∀ C : ℝ, Set.Finite {j : ℕ | freqAt j ≤ C})
    (m : ℝ × ℕ → ℂ) (hm : Measurable m) (hBound : ∀ a, ‖m a‖ ≤ 1)
    (hLp : ∀ j : ℕ, MemLp (fun t : ℝ => m (t,j)) 2 (volume : Measure ℝ))
    (hTail : ∀ (n : ℕ) (a : ℝ × ℕ), (n : ℝ) + 1 < freqAt a.2 → ‖m a‖ ≤ normalTestScale n)
    (T : TimeL2 V →L[ℂ] TimeL2 V)
    (hTF : ∀ f : TimeL2 V, (fun a => scalarFourierModes b (T f) a) =ᵐ[ScalarModeMeasure]
      fun a => m a * scalarFourierModes b f a)
    (chi : ℝ → ℝ) (hChi : ContDiff ℝ ∞ chi) (hChiCompact : HasCompactSupport chi)
    (M : TimeL2 V →L[ℂ] TimeL2 V) (Mc : TimeL2 ℂ →L[ℂ] TimeL2 ℂ)
    (hM : ∀ f : TimeL2 V, (fun t => M f t) =ᵐ[(volume : Measure ℝ)]
      fun t => (chi t : ℂ) • f t)
    (hMc : ∀ f : TimeL2 ℂ, (fun t => Mc f t) =ᵐ[(volume : Measure ℝ)]
      fun t => (chi t : ℂ) * f t) :
    IsCompactOperator (M.comp T) := by
  classical
  have hScalar (j : ℕ) :
      ∃ S : TimeL2 ℂ →L[ℂ] TimeL2 ℂ, ‖S‖ ≤ 1 ∧
        ∀ f : TimeL2 ℂ, (fun t => S f t) =ᵐ[(volume : Measure ℝ)] fun t => m (t,j) * f t :=
    bounded_complex_mul (volume : Measure ℝ) ℂ (fun t : ℝ => m (t,j))
      (hm.comp (measurable_id.prodMk measurable_const)) zero_le_one (fun t => hBound (t,j))
  choose S _hSNorm hS using hScalar
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let X := F.toContinuousLinearEquiv.toContinuousLinearMap
  let Y := F.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A (j : ℕ) := Y.comp ((S j).comp X)
  let B (j : ℕ) := Mc.comp (Y.comp (S j))
  have hB (j : ℕ) : IsCompactOperator (B j) :=
    the_real_time_cutoff_of_an_actual_square_integrable_fourier_multiplier_is_compact
      chi hChi hChiCompact (fun t : ℝ => m (t,j)) (hLp j) Mc (S j) hMc (hS j)
  have hA (j : ℕ) (f : TimeL2 ℂ) : F (A j f) = S j (F f) := F.apply_symm_apply _
  let insertBlock (j : ℕ) := (timeInsert b j).comp ((A j).comp (timeSlice b j))
  let U (s : Finset ℕ) : TimeL2 V →L[ℂ] TimeL2 V := ∑ j ∈ s, insertBlock j
  have hEach (j : ℕ) : IsCompactOperator (M.comp (insertBlock j)) := by
    have hIdentity : M.comp (insertBlock j) =
        (timeInsert b j).comp ((B j).comp (X.comp (timeSlice b j))) := by
      ext f : 1
      exact cutoff_commutes_with_insert b chi M Mc hM hMc j (A j (timeSlice b j f))
    rw [hIdentity]
    exact ((hB j).comp_clm (X.comp (timeSlice b j))).clm_comp (timeInsert b j)
  have hUCompact (s : Finset ℕ) : IsCompactOperator (M.comp (U s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have hEq : (M.comp (U ∅) : TimeL2 V → TimeL2 V) = 0 := by
        funext f
        simp [U]
      exact hEq.symm ▸ (isCompactOperator_zero : IsCompactOperator (0 : TimeL2 V → TimeL2 V))
    | insert j s hj ih =>
      have hEq : (M.comp (U (insert j s)) : TimeL2 V → TimeL2 V) =
          (M.comp (insertBlock j) : TimeL2 V → TimeL2 V) +
            (M.comp (U s) : TimeL2 V → TimeL2 V) := by
        funext f
        simp [U, Finset.sum_insert hj]
      exact hEq.symm ▸ (hEach j).add ih
  have hUSlice (s : Finset ℕ) (i : ℕ) (f : TimeL2 V) :
      timeSlice b i (U s f) = if i ∈ s then A i (timeSlice b i f) else 0 := by
    simp only [U,sum_apply,insertBlock,ContinuousLinearMap.comp_apply,map_sum,
      timeSlice_insert]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      rw [Finset.sum_eq_single i
        (fun j _ hji => ite_eq_right (Ne.symm hji)) (fun hn => (hn hi).elim),ite_eq_left rfl]
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro j hj
      have hij : i ≠ j := fun he => hi (he.symm ▸ hj)
      rw [ite_eq_right hij]
  have hUF (s : Finset ℕ) (f : TimeL2 V) :
      (fun a => scalarFourierModes b (U s f) a) =ᵐ[ScalarModeMeasure]
        fun a => if a.2 ∈ s then m a * scalarFourierModes b f a else 0 := by
    apply ae_joint_of_slices (Lp.stronglyMeasurable _).measurable
    · exact (hm.mul (Lp.stronglyMeasurable _).measurable).ite
        (measurable_snd (s.finite_toSet.measurableSet)) measurable_const
    · intro i
      by_cases hi : i ∈ s
      · filter_upwards [scalarFourierModes_slice_scalar b (U s f) i,
          scalarFourierModes_slice_scalar b f i,hS i (F (timeSlice b i f))] with t hu hf hsi
        change scalarFourierModes b (U s f) (t,i) =
          (if i ∈ s then m (t,i) * scalarFourierModes b f (t,i) else 0)
        change scalarFourierModes b (U s f) (t,i) = F (timeSlice b i (U s f)) t at hu
        change scalarFourierModes b f (t,i) = F (timeSlice b i f) t at hf
        rw [hu,hUSlice,ite_eq_left hi,hA,hsi,← hf,ite_eq_left hi]
      · filter_upwards [scalarFourierModes_slice_scalar b (U s f) i,
          Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with t hu hz
        change scalarFourierModes b (U s f) (t,i) =
          (if i ∈ s then m (t,i) * scalarFourierModes b f (t,i) else 0)
        change scalarFourierModes b (U s f) (t,i) = F (timeSlice b i (U s f)) t at hu
        rw [hu,hUSlice,ite_eq_right hi,map_zero,ite_eq_right hi]
        exact hz
  let cap (n : ℕ) : Finset ℕ := (hFinite ((n : ℝ) + 1)).toFinset
  have hTailNorm (n : ℕ) : ‖U (cap n) - T‖ ≤ normalTestScale n := by
    refine modal_map_norm_le b _ (normalTestScale_pos n).le fun f => ?_
    simp only [sub_apply,map_sub]
    filter_upwards [Lp.coeFn_sub (scalarFourierModes b (U (cap n) f)) (scalarFourierModes b (T f)),
      hTF f,hUF (cap n) f] with a hsub hta hua
    simp only [Pi.sub_apply] at hsub
    rw [hsub,hta,hua]
    by_cases ha : a.2 ∈ cap n
    · rw [ite_eq_left ha,sub_self,norm_zero]
      exact mul_nonneg (normalTestScale_pos n).le (norm_nonneg _)
    · rw [ite_eq_right ha,zero_sub,norm_neg,norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact hTail n a (lt_of_not_ge (by simpa only [cap,Set.Finite.mem_toFinset,mem_ofPred_eq] using ha))
  let C (n : ℕ) := M.comp (U (cap n))
  have hEst (n : ℕ) : ‖C n - M.comp T‖ ≤ ‖M‖ * normalTestScale n := by
    change ‖M.comp (U (cap n)) - M.comp T‖ ≤ _
    rw [← M.comp_sub (U (cap n)) T]
    exact (M.opNorm_comp_le (U (cap n) - T)).trans
      (mul_le_mul_of_nonneg_left (hTailNorm n) (norm_nonneg _))
  have hLimScale : Tendsto (fun n => ‖M‖ * normalTestScale n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul normalTestScale_tendsto
  have hLim : Tendsto C atTop (𝓝 (M.comp T)) :=
    time_operator_tendsto_of_norm C (M.comp T) _ hLimScale hEst
  exact isCompactOperator_of_tendsto hLim (.of_forall fun n => hUCompact (cap n))

end CompactLocalization

run_cmd recordBoundary "ACTUAL_FINITE_MODE_COMPACTNESS_AND_OPERATOR_NORM_LIMIT_CHECKED"

theorem the_same_modal_normal_domain_has_compact_localized_order_zero_and_one_time_jets :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool),
    (∀ C : ℝ, Set.Finite {j : ℕ | freq e j ≤ C}) →
    let L := Lp (α := ℝ) V 2 (volume : Measure ℝ);
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let tau := normalTimeFrequency;
    ∃ T0 T1 : L →L[ℂ] L,
      ‖T0‖ ≤ 1 ∧ ‖T1‖ ≤ 1 ∧
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) ∧
      (∀ f : L, (fun a => F (T1 f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((Complex.I * (tau a : ℂ)) / (q a : ℂ)) * F f a) ∧
      (∀ (f : L) (d : L),
        d = T1 f ↔
          ∀ (j : ℕ) (phi : ℝ → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
            (∫ t : ℝ, b.repr (d t) j * (phi t : ℂ) ∂(volume : Measure ℝ)) =
              -(∫ t : ℝ, b.repr (T0 f t) j * ((deriv phi t : ℝ) : ℂ) ∂(volume : Measure ℝ))) ∧
      ∀ (chi : ℝ → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi →
        ∃ M : L →L[ℂ] L,
          (∀ f : L, (fun t => M f t) =ᵐ[(volume : Measure ℝ)] fun t => (chi t : ℂ) • f t) ∧
          IsCompactOperator (M.comp T0) ∧ IsCompactOperator (M.comp T1)
:= by

  intro V _ _ _ b freq e hFinite L F q tau
  have hM := normalized_weights_measurable freq e
  obtain ⟨T0,hT0,hF0⟩ := modal_multiplier b (normalizedValueWeight freq e) hM.1
    zero_le_one (fun a => (normalized_weights_bound freq e a).1)
  obtain ⟨T1,hT1,hF1⟩ := modal_multiplier b (normalizedDerivativeWeight freq e) hM.2
    zero_le_one (fun a => (normalized_weights_bound freq e a).2)
  refine ⟨T0,T1,hT0,hT1,hF0,hF1,same_modal_weak_derivative b freq e T0 T1 hF0 hF1,?_⟩
  intro chi hChi hChiCompact
  obtain ⟨C,hC⟩ := hChi.continuous.bounded_above_of_compact_support hChiCompact
  have hC0 : 0 ≤ C := (norm_nonneg (chi 0)).trans (hC 0)
  have hMeas : Measurable (fun t : ℝ => (chi t : ℂ)) := hChi.continuous.measurable.complex_ofReal
  have hNorm (t : ℝ) : ‖(chi t : ℂ)‖ ≤ C := by simpa only [Complex.norm_real] using hC t
  obtain ⟨M,_,hM⟩ := bounded_complex_mul (volume : Measure ℝ) V
    (fun t : ℝ => (chi t : ℂ)) hMeas hC0 hNorm
  obtain ⟨Mc,_,hMc⟩ := bounded_complex_mul (volume : Measure ℝ) ℂ
    (fun t : ℝ => (chi t : ℂ)) hMeas hC0 hNorm
  have hWeights (j : ℕ) :
      MemLp (fun t : ℝ => normalizedValueWeight freq e (t,j)) 2 (volume : Measure ℝ) ∧
      MemLp (fun t : ℝ => normalizedDerivativeWeight freq e (t,j)) 2 (volume : Measure ℝ) :=
    both_actual_modal_time_weights_are_square_integrable (freq e j)
  refine ⟨M,hM,?_,?_⟩
  · exact localized_modal_multiplier_compact b (freq e) hFinite (normalizedValueWeight freq e)
      (normalized_weights_measurable freq e).1 (fun a => (normalized_weights_bound freq e a).1)
      (fun j => (hWeights j).1) (fun n a h => (normalized_weights_tail freq e a n h).1)
      T0 hF0 chi hChi hChiCompact M Mc hM hMc
  · exact localized_modal_multiplier_compact b (freq e) hFinite (normalizedDerivativeWeight freq e)
      (normalized_weights_measurable freq e).2 (fun a => (normalized_weights_bound freq e a).2)
      (fun j => (hWeights j).2) (fun n a h => (normalized_weights_tail freq e a n h).2)
      T1 hF1 chi hChi hChiCompact M Mc hM hMc

run_cmd recordBoundary "ACTUAL_COMPLETE_LOCALIZED_CYLINDER_JETS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets

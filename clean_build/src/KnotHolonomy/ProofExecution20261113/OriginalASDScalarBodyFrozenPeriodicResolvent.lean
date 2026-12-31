import KnotHolonomy.ProofExecution20261113.FourTorusExactFourierModeProjection
import KnotHolonomy.ProofExecution20261113.FourTorusFourierTailFromActualDerivatives
import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 11000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFrozenPeriodicResolvent

open Function _root_.Topology
open scoped _root_.Topology ComplexConjugate
open KnotHolonomy.ProofExecution20261113.FourTorusFourierTailFromActualDerivatives

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev Mode := Fin 4 → ℤ
private abbrev Space := Lp ℂ 2 (volume : Measure Torus)
private abbrev Seq := lp (fun _ : Mode => ℂ) 2
private abbrev FB : HilbertBasis Mode ℂ Space := UnitAddTorus.mFourierBasis

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1141:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_33bd8a0d3c2e_B1141_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem diagonal_on_modes (m : Mode → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ k, ‖m k‖ ≤ C) :
    ∃ T : Space →L[ℂ] Space, ‖T‖ ≤ C ∧
      ∀ (f : Space) k, FB.repr (T f) k = m k * FB.repr f k := by
  have hDom (f : Seq) (k : Mode) : ‖m k * f k‖ ≤ ‖((C : ℂ) • f) k‖ := by
    rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hC,norm_mul]
    exact mul_le_mul_of_nonneg_right (hBound k) (norm_nonneg _)
  let S (f : Seq) : Seq := ⟨fun k => m k * f k, (lp.memℓp ((C : ℂ) • f)).mono' (hDom f)⟩
  let B : Seq →ₗ[ℂ] Seq :=
    { toFun := S
      map_add' := by
        intro f g
        apply lp.ext
        funext k
        change m k * ((f+g) k) = (S f + S g) k
        rw [lp.coeFn_add,Pi.add_apply,lp.coeFn_add,Pi.add_apply]
        exact mul_add _ _ _
      map_smul' := by
        intro c f
        apply lp.ext
        funext k
        change m k * ((c • f) k) = (c • S f) k
        rw [lp.coeFn_smul,Pi.smul_apply,lp.coeFn_smul,Pi.smul_apply]
        change m k * (c * f k) = c * (m k * f k)
        ring }
  have hB (f : Seq) : ‖B f‖ ≤ C * ‖f‖ := by
    have hNorm : ‖S f‖ ≤ ‖(C : ℂ) • f‖ := lp.norm_mono (by norm_num) (hDom f)
    change ‖S f‖ ≤ _
    simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg hC] using hNorm
  let A := B.mkContinuous C hB
  let X := FB.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let Y := FB.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T := Y.comp (A.comp X)
  have hCoeff (f : Space) : FB.repr (T f) = S (FB.repr f) := FB.repr.apply_symm_apply _
  refine ⟨T,T.opNorm_le_bound hC ?_,?_⟩
  · intro f
    rw [← FB.repr.norm_map (T f),← FB.repr.norm_map f,hCoeff f]
    exact hB (FB.repr f)
  · intro f k
    exact congrArg (fun a : Seq => a k) (hCoeff f)

private theorem torus_ext {f g : Space} (h : ∀ k : Mode, FB.repr f k = FB.repr g k) : f = g := by
  apply FB.repr.injective
  apply lp.ext
  funext k
  exact h k

private def modeWeight (k : Mode) : ℝ :=
  1 + ∑ i : Fin 4, (k i : ℝ)^2

private def physicalFrequency (i : Fin 4) (k : Mode) : ℂ :=
  Complex.I * (k i : ℂ)

private def valueWeight (k : Mode) : ℂ := (modeWeight k : ℂ)⁻¹

private def firstWeight (i : Fin 4) (k : Mode) : ℂ :=
  physicalFrequency i k * valueWeight k

private def secondWeight (i j : Fin 4) (k : Mode) : ℂ :=
  (physicalFrequency i k * physicalFrequency j k) * valueWeight k

private theorem modeWeight_ge_one (k : Mode) : 1 ≤ modeWeight k := by
  unfold modeWeight
  have h : 0 ≤ ∑ i : Fin 4, (k i : ℝ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private theorem modeWeight_pos (k : Mode) : 0 < modeWeight k :=
  zero_lt_one.trans_le (modeWeight_ge_one k)

private theorem modeWeight_ne_zero (k : Mode) : (modeWeight k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (modeWeight_pos k).ne'

private theorem mode_coordinate_sq_le (k : Mode) (i : Fin 4) :
    |(k i : ℝ)| ^ 2 ≤ ∑ j : Fin 4, (k j : ℝ)^2 := by
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)

private theorem physicalFrequency_norm (i : Fin 4) (k : Mode) :
    ‖physicalFrequency i k‖ = |(k i : ℝ)| := by
  simp only [physicalFrequency,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]

private theorem valueWeight_norm (k : Mode) : ‖valueWeight k‖ = (modeWeight k)⁻¹ := by
  simp only [valueWeight,norm_inv,Complex.norm_real,Real.norm_of_nonneg (modeWeight_pos k).le]

private theorem valueWeight_bound (k : Mode) : ‖valueWeight k‖ ≤ 1 := by
  rw [valueWeight_norm,← inv_one (G := ℝ)]
  exact inv_anti₀ zero_lt_one (modeWeight_ge_one k)

private theorem firstWeight_bound (i : Fin 4) (k : Mode) : ‖firstWeight i k‖ ≤ 1 := by
  rw [firstWeight,norm_mul,physicalFrequency_norm,valueWeight_norm,← div_eq_mul_inv,
    div_le_iff₀ (modeWeight_pos k),one_mul]
  unfold modeWeight
  nlinarith [mode_coordinate_sq_le k i,sq_nonneg (|(k i : ℝ)|-1)]

private theorem secondWeight_bound (i j : Fin 4) (k : Mode) : ‖secondWeight i j k‖ ≤ 1 := by
  rw [secondWeight,norm_mul,norm_mul,physicalFrequency_norm,physicalFrequency_norm,valueWeight_norm,
    ← div_eq_mul_inv,div_le_iff₀ (modeWeight_pos k),one_mul]
  unfold modeWeight
  nlinarith [mode_coordinate_sq_le k i,mode_coordinate_sq_le k j,
    sq_nonneg (|(k i : ℝ)|-|(k j : ℝ)|)]

private theorem physicalFrequency_square (i : Fin 4) (k : Mode) :
    physicalFrequency i k * physicalFrequency i k = -(((k i : ℝ)^2 : ℝ) : ℂ) := by
  unfold physicalFrequency
  rw [show Complex.I * (k i : ℂ) * (Complex.I * (k i : ℂ)) =
    Complex.I ^ 2 * (k i : ℂ)^2 by ring,Complex.I_sq]
  push_cast
  ring

private theorem exact_normal_inverse (J : Space →L[ℂ] Space)
    (hJ : ∀ (f : Space) k, FB.repr (J f) k = valueWeight k * FB.repr f k)
    (v f : Space) :
    (∀ k, FB.repr f k = (modeWeight k : ℂ) * FB.repr v k) ↔ J f = v := by
  constructor
  · intro h
    apply torus_ext
    intro k
    rw [hJ,h,valueWeight,← mul_assoc,inv_mul_cancel₀ (modeWeight_ne_zero k),one_mul]
  · intro h k
    calc
      FB.repr f k = (modeWeight k : ℂ) * ((modeWeight k : ℂ)⁻¹ * FB.repr f k) := by
        rw [← mul_assoc,mul_inv_cancel₀ (modeWeight_ne_zero k),one_mul]
      _ = (modeWeight k : ℂ) * FB.repr v k := by rw [← h,hJ,valueWeight]

private theorem exact_normal_laplacian (J : Space →L[ℂ] Space)
    (H : Fin 4 → Fin 4 → Space →L[ℂ] Space)
    (hJ : ∀ (f : Space) k, FB.repr (J f) k = valueWeight k * FB.repr f k)
    (hH : ∀ (f : Space) i j k, FB.repr (H i j f) k =
      (physicalFrequency i k * physicalFrequency j k) * FB.repr (J f) k)
    (f : Space) : J f - (∑ i : Fin 4, H i i f) = f := by
  apply torus_ext
  intro k
  have hSum : (∑ i : Fin 4, FB.repr (H i i f) k) =
      -(∑ i : Fin 4, (((k i : ℝ)^2 : ℝ) : ℂ)) * FB.repr (J f) k := by
    simp_rw [hH,physicalFrequency_square,neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [map_sub,map_sum,lp.coeFn_sub,Pi.sub_apply]
  change FB.repr (J f) k - (∑ i : Fin 4, FB.repr (H i i f)) k = _
  let ev : Seq →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : Mode => ℂ) 2 k
  have hEval : (∑ i : Fin 4, FB.repr (H i i f)) k = ∑ i : Fin 4, FB.repr (H i i f) k :=
    map_sum ev (fun i : Fin 4 => FB.repr (H i i f)) Finset.univ
  rw [hEval,hSum]
  calc
    _ = (modeWeight k : ℂ) * FB.repr (J f) k := by
      unfold modeWeight
      push_cast
      ring
    _ = _ := by rw [hJ,valueWeight,← mul_assoc,mul_inv_cancel₀ (modeWeight_ne_zero k),one_mul]

run_cmd recordBoundary "LITERAL_FOURIER_DIAGONALS_AND_PERIODIC_INVERSE_CHECKED"

private def spatialConj : Space →L[ℝ] Space :=
  (RCLike.conjLIE (K := ℂ)).toLinearIsometry.toContinuousLinearMap.compLpL 2
    (volume : Measure Torus)

private theorem spatialConj_value (f : Space) :
    (fun p => spatialConj f p) =ᵐ[(volume : Measure Torus)] (fun p => conj (f p)) :=
  (RCLike.conjLIE (K := ℂ)).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL f

private theorem spatialConj_eq_iff (f : Space) :
    spatialConj f = f ↔ ∀ᵐ p ∂(volume : Measure Torus), (f p).im = 0 := by
  constructor
  · intro h
    filter_upwards [spatialConj_value f] with p hp
    rw [h] at hp
    exact RCLike.conj_eq_iff_im.1 hp.symm
  · intro h
    apply Lp.ext
    filter_upwards [spatialConj_value f,h] with p hp hRe
    exact hp.trans (RCLike.conj_eq_iff_im.2 hRe)

private theorem conj_fourier_coeff (f : Space) (k : Mode) :
    FB.repr (spatialConj f) k = conj (FB.repr f (-k)) := by
  change UnitAddTorus.mFourierBasis.repr (spatialConj f) k =
    conj (UnitAddTorus.mFourierBasis.repr f (-k))
  simp only [UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  rw [neg_neg,← integral_conj]
  apply integral_congr_ae
  filter_upwards [spatialConj_value f] with p hp
  change UnitAddTorus.mFourier (-k) p * spatialConj f p =
    conj (UnitAddTorus.mFourier k p * f p)
  rw [hp,map_mul,UnitAddTorus.mFourier_neg]

private theorem diagonal_preserves_real (T : Space →L[ℂ] Space) (m : Mode → ℂ)
    (hm : ∀ k, m (-k) = conj (m k))
    (hv : ∀ (f : Space) k, FB.repr (T f) k = m k * FB.repr f k)
    (f : Space) (hf : ∀ᵐ p ∂(volume : Measure Torus), (f p).im = 0) :
    ∀ᵐ p ∂(volume : Measure Torus), (T f p).im = 0 := by
  have hc := (spatialConj_eq_iff f).2 hf
  apply (spatialConj_eq_iff (T f)).1
  apply torus_ext
  intro k
  have hs := conj_fourier_coeff f k
  rw [hc] at hs
  rw [conj_fourier_coeff,hv,hv,map_mul,hm,starRingEnd_self_apply,← hs]

private theorem modeWeight_neg (k : Mode) : modeWeight (-k) = modeWeight k := by
  simp [modeWeight,Pi.neg_apply]

private theorem valueWeight_neg (k : Mode) : valueWeight (-k) = conj (valueWeight k) := by
  simp only [valueWeight,modeWeight_neg,map_inv₀,Complex.conj_ofReal]

private theorem physicalFrequency_neg (i : Fin 4) (k : Mode) :
    physicalFrequency i (-k) = conj (physicalFrequency i k) := by
  change Complex.I * ((-(k i) : ℤ) : ℂ) = conj (Complex.I * (k i : ℂ))
  rw [Int.cast_neg,map_mul,Complex.conj_I,map_intCast]
  ring

private theorem firstWeight_neg (i : Fin 4) (k : Mode) :
    firstWeight i (-k) = conj (firstWeight i k) := by
  simp only [firstWeight,physicalFrequency_neg,valueWeight_neg,map_mul]

private theorem secondWeight_neg (i j : Fin 4) (k : Mode) :
    secondWeight i j (-k) = conj (secondWeight i j k) := by
  simp only [secondWeight,physicalFrequency_neg,valueWeight_neg,map_mul]

run_cmd recordBoundary "ACTUAL_CONJUGATE_MODE_SYMMETRY_CHECKED"

private theorem operator_tendsto_of_norm
    (C : ℕ → Space →L[ℂ] Space) (T : Space →L[ℂ] Space)
    (er : ℕ → ℝ) (hlim : Tendsto er atTop (𝓝 0))
    (h : ∀ n, ‖C n - T‖ ≤ er n) : Tendsto C atTop (𝓝 T) := by
  have hne (n : ℕ) : 0 ≤ er n := (ContinuousLinearMap.opNorm_nonneg (C n - T)).trans (h n)
  have hZero : Tendsto (fun n => C n - T) atTop (𝓝 (0 : Space →L[ℂ] Space)) := by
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

private theorem compact_from_fourier_derivatives (T : Space →L[ℂ] Space)
    (G : Fin 4 → Space →L[ℂ] Space) (hGnorm : ∀ j, ‖G j‖ ≤ 1)
    (hG : ∀ (f : Space) j k, FB.repr (G j f) k =
      physicalFrequency j k * FB.repr (T f) k) :
    IsCompactOperator T := by
  have hP (n : ℕ) : ∃ P : Space →L[ℂ] Space, IsCompactOperator P ∧
      ∀ f : Space, ‖T f - P (T f)‖ ^ 2 ≤
        (((n : ℝ)+1)^2)⁻¹ * ∑ j : Fin 4, ‖G j f‖ ^ 2 := by
    obtain ⟨P,_,_,_,_,hFinite,_,hTail⟩ :=
      original_four_torus_actual_fourier_cutoff_l2_tail (n+1) (Nat.succ_pos n)
    have hPC : IsCompactOperator P := by
      let : FiniteDimensional ℂ P.range := hFinite
      let : LocallyCompactSpace P.range := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ P.range
      let Q := P.codRestrict P.range (fun f => ⟨f,rfl⟩)
      exact (isCompactOperator_of_locallyCompactSpace_dom Q).clm_comp P.range.subtypeL
    refine ⟨P,hPC,?_⟩
    intro f
    have hRead (j : Fin 4) (k : Mode) : UnitAddTorus.mFourierCoeff (G j f) k =
        (Complex.I * (k j : ℂ)) * UnitAddTorus.mFourierCoeff (T f) k := by
      have he := hG f j k
      change UnitAddTorus.mFourierBasis.repr (G j f) k =
        (Complex.I * (k j : ℂ)) * UnitAddTorus.mFourierBasis.repr (T f) k at he
      simpa only [UnitAddTorus.mFourierBasis_repr] using he
    simpa only [Nat.cast_add,Nat.cast_one] using hTail (T f) (fun j => G j f) hRead
  choose P hPC hTail using hP
  let U (n : ℕ) := (P n).comp T
  let e (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
  have hEst (n : ℕ) : ‖U n - T‖ ≤ 2 * e n := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [e]; positivity)
    intro f
    have hSq (j : Fin 4) : ‖G j f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 ?_
      simpa only [one_mul] using (G j).le_of_opNorm_le (hGnorm j) f
    have hSum : ∑ j : Fin 4, ‖G j f‖ ^ 2 ≤ 4 * ‖f‖ ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin 4, ‖f‖ ^ 2 := Finset.sum_le_sum fun j _ => hSq j
        _ = _ := by simp
    have hTailSq := (hTail n f).trans (mul_le_mul_of_nonneg_left hSum (by positivity))
    change ‖P n (T f) - T f‖ ≤ (2 * e n) * ‖f‖
    rw [norm_sub_rev (P n (T f)) (T f)]
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [e]; positivity)).1
    refine hTailSq.trans_eq ?_
    dsimp [e]
    rw [← inv_pow]
    ring
  have hRate : Tendsto e atTop (𝓝 0) := by
    simpa [e,Function.comp_def] using
      (tendsto_mul_add_inv_atTop_nhds_zero 1 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLim : Tendsto U atTop (𝓝 T) :=
    operator_tendsto_of_norm U T _ (by simpa only [mul_zero] using tendsto_const_nhds.mul hRate) hEst
  exact isCompactOperator_of_tendsto hLim (.of_forall fun n => (hPC n).comp_clm T)

run_cmd recordBoundary "ACTUAL_FOURIER_BOX_TAIL_AND_COMPACTNESS_CHECKED"

theorem the_frozen_scalar_body_laplacian_has_the_literal_periodic_H2_inverse :
letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
let A := UnitAddTorus (Fin 4);
let L := Lp ℂ 2 (volume : Measure A);
let F : HilbertBasis (Fin 4 → ℤ) ℂ L := UnitAddTorus.mFourierBasis;
let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
∃ (J : L →L[ℂ] L) (D : Fin 4 → L →L[ℂ] L) (H : Fin 4 → Fin 4 → L →L[ℂ] L),
  ‖J‖ ≤ 1 ∧ (∀ i, ‖D i‖ ≤ 1) ∧ (∀ i j, ‖H i j‖ ≤ 1) ∧
  (∀ (f : L) k, F.repr (J f) k = ((q k : ℂ)⁻¹) * F.repr f k) ∧
  (∀ (f : L) i k, F.repr (D i f) k = (Complex.I * (k i : ℂ)) * F.repr (J f) k) ∧
  (∀ (f : L) i j k, F.repr (H i j f) k =
    (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (J f) k) ∧
  (∀ (u f : L), (∀ k, F.repr f k = (q k : ℂ) * F.repr u k) ↔ J f = u) ∧
  (∀ (f : L), J f - ∑ i : Fin 4, H i i f = f) ∧
  IsCompactOperator J ∧ (∀ i, IsCompactOperator (D i)) ∧
  ∀ f : L, (∀ᵐ p ∂(volume : Measure A), (f p).im = 0) →
    (∀ᵐ p ∂(volume : Measure A), (J f p).im = 0) ∧
    (∀ i, ∀ᵐ p ∂(volume : Measure A), (D i f p).im = 0) ∧
    (∀ i j, ∀ᵐ p ∂(volume : Measure A), (H i j f p).im = 0)
:= by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  obtain ⟨J,hJN,hJ⟩ := diagonal_on_modes valueWeight zero_le_one valueWeight_bound
  choose D hDN hD using fun i => diagonal_on_modes (firstWeight i) zero_le_one (firstWeight_bound i)
  choose H hHN hH using
    fun i j => diagonal_on_modes (secondWeight i j) zero_le_one (secondWeight_bound i j)
  have hD' (f : Space) (i : Fin 4) (k : Mode) : FB.repr (D i f) k =
      physicalFrequency i k * FB.repr (J f) k := by
    rw [hD,hJ,firstWeight,mul_assoc]
  have hH' (f : Space) (i j : Fin 4) (k : Mode) : FB.repr (H i j f) k =
      (physicalFrequency i k * physicalFrequency j k) * FB.repr (J f) k := by
    rw [hH,hJ,secondWeight,mul_assoc]
  have hJC : IsCompactOperator J := compact_from_fourier_derivatives J D hDN hD'
  have hDC (i : Fin 4) : IsCompactOperator (D i) := by
    apply compact_from_fourier_derivatives (D i) (H i) (hHN i)
    intro f j k
    rw [hH',hD']
    ring
  refine ⟨J,D,H,hJN,hDN,hHN,hJ,hD',hH',exact_normal_inverse J hJ,
    exact_normal_laplacian J H hJ hH',hJC,hDC,?_⟩
  intro f hf
  exact ⟨diagonal_preserves_real J valueWeight valueWeight_neg hJ f hf,
    fun i => diagonal_preserves_real (D i) (firstWeight i) (firstWeight_neg i) (hD i) f hf,
    fun i j => diagonal_preserves_real (H i j) (secondWeight i j) (secondWeight_neg i j) (hH i j) f hf⟩

run_cmd recordBoundary "ACTUAL_FROZEN_SCALAR_BODY_RESOLVENT_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFrozenPeriodicResolvent

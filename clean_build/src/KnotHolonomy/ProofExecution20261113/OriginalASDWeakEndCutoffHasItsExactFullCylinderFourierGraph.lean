import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology InnerProductSpace ENNReal ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCutoffHasItsExactFullCylinderFourierGraph

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1122:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7696050743b2_B1122_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def realNormalTest (o k : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (o^2-k^2) * ψ t - deriv (deriv ψ) t + 2*k * deriv ψ t

private theorem deriv_mul_smooth {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    deriv (f*g) = deriv f * g + f * deriv g := by
  funext t
  exact (((hf.differentiable (by simp) t).hasDerivAt).mul
    ((hg.differentiable (by simp) t).hasDerivAt)).deriv

private theorem realNormalTest_properties (o k : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Continuous (realNormalTest o k ψ) ∧ HasCompactSupport (realNormalTest o k ψ) := by
  have hψ₁ := (contDiff_infty_iff_deriv.mp hψ).2
  have hψ₂ := (contDiff_infty_iff_deriv.mp hψ₁).2
  constructor
  · exact ((continuous_const.mul hψ.continuous).sub hψ₂.continuous).add
      (continuous_const.mul hψ₁.continuous)
  · exact ((hc.mul_left (f := fun _ : ℝ => o^2-k^2)).sub hc.deriv.deriv).add
      (hc.deriv.mul_left (f := fun _ : ℝ => 2*k))

private theorem realNormalTest_cutoff_product (o k : ℝ) {χ ψ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    realNormalTest o k (χ * ψ) t =
      χ t * realNormalTest o k ψ t - 2 * deriv (deriv χ * ψ) t +
        (deriv (deriv χ) t + 2*k * deriv χ t) * ψ t := by
  have hχ₁ := (contDiff_infty_iff_deriv.mp hχ).2
  have hψ₁ := (contDiff_infty_iff_deriv.mp hψ).2
  have hderiv := deriv_mul_smooth hχ hψ
  have hderiv₂ :
      deriv (deriv (χ*ψ)) t =
        (deriv (deriv χ) t * ψ t + deriv χ t * deriv ψ t) +
          (deriv χ t * deriv ψ t + χ t * deriv (deriv ψ) t) := by
    rw [hderiv]
    have h₁ := ((hχ₁.mul hψ).differentiable (by simp) t).hasDerivAt
    have h₂ := ((hχ.mul hψ₁).differentiable (by simp) t).hasDerivAt
    have ha := (h₁.add h₂).deriv
    change deriv (deriv χ * ψ + χ * deriv ψ) t =
      deriv (deriv χ * ψ) t + deriv (χ * deriv ψ) t at ha
    rw [ha,deriv_mul_smooth hχ₁ hψ,deriv_mul_smooth hχ hψ₁]
    rfl
  unfold realNormalTest
  rw [hderiv₂,hderiv,deriv_mul_smooth hχ₁ hψ]
  simp only [Pi.mul_apply,Pi.add_apply]
  ring

private theorem integral_mul_real_test {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {f : ℝ → ℂ} (hf : MemLp f 2 μ) {p : ℝ → ℝ}
    (hp : Continuous p) (hs : HasCompactSupport p) :
    Integrable (fun t => f t * (p t : ℂ)) μ := by
  have hpL : MemLp (fun t => (p t : ℂ)) 2 μ :=
    (Complex.continuous_ofReal.comp hp).memLp_of_hasCompactSupport (hs.comp_left (by simp))
  exact hf.integrable_mul hpL

run_cmd recordBoundary "EXACT_CUTOFF_TEST_DIFFERENTIAL"

private theorem cutoff_real_mode (o k : ℝ) (I : Set ℝ) (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] {u du y : ℝ → ℂ}
    (hu : MemLp u 2 μ) (hdu : MemLp du 2 μ) (hy : MemLp y 2 μ)
    (hD : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ I →
      (∫ t, du t * (φ t : ℂ) ∂μ) = -(∫ t, u t * ((deriv φ t : ℝ) : ℂ) ∂μ))
    (hY : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ I →
      (∫ t, y t * (φ t : ℂ) ∂μ) = ∫ t, u t * (realNormalTest o k φ t : ℂ) ∂μ)
    {χ ψ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχI : tsupport χ ⊆ I)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (∫ t, ((χ t : ℂ) * y t - ((2*deriv χ t : ℝ) : ℂ) * du t -
        ((deriv (deriv χ) t + 2*k*deriv χ t : ℝ) : ℂ) * u t) * (ψ t : ℂ) ∂μ) =
      ∫ t, ((χ t : ℂ) * u t) * (realNormalTest o k ψ t : ℂ) ∂μ := by
  let W := deriv χ * ψ
  let C := fun t => deriv (deriv χ) t + 2*k*deriv χ t
  let R := realNormalTest o k ψ
  have hχ₁ := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ₂ := (contDiff_infty_iff_deriv.mp hχ₁).2
  have hw : ContDiff ℝ ∞ W := hχ₁.mul hψ
  have hw₁ := (contDiff_infty_iff_deriv.mp hw).2
  have hwc : HasCompactSupport W := hψc.mul_left
  have hwI : tsupport W ⊆ I := tsupport_mul_subset_left.trans (tsupport_deriv_subset.trans hχI)
  have hp : ContDiff ℝ ∞ (χ * ψ) := hχ.mul hψ
  have hpc : HasCompactSupport (χ * ψ) := hψc.mul_left
  have hpI : tsupport (χ * ψ) ⊆ I := tsupport_mul_subset_left.trans hχI
  have hc : Continuous C := hχ₂.continuous.add (continuous_const.mul hχ₁.continuous)
  obtain ⟨hr,hrc⟩ := realNormalTest_properties o k hψ hψc
  let A := fun t => u t * ((χ * R) t : ℂ)
  let B := fun t => u t * ((deriv W t : ℝ) : ℂ)
  let D := fun t => u t * ((C * ψ) t : ℂ)
  let E := fun t => y t * ((χ * ψ) t : ℂ)
  let F := fun t => du t * (W t : ℂ)
  have hA : Integrable A μ := integral_mul_real_test hu (hχ.continuous.mul hr) hrc.mul_left
  have hB : Integrable B μ := integral_mul_real_test hu hw₁.continuous hwc.deriv
  have hD' : Integrable D μ := integral_mul_real_test hu (hc.mul hψ.continuous) hψc.mul_left
  have hE : Integrable E μ := integral_mul_real_test hy hp.continuous hpc
  have hF : Integrable F μ := integral_mul_real_test hdu hw.continuous hwc
  have hfirst : (∫ t, F t ∂μ) = -(∫ t, B t ∂μ) :=
    hD W (hw.of_le (by simp)) hwc hwI
  have hsecond : (∫ t, E t ∂μ) = (∫ t, A t ∂μ) - 2*(∫ t, B t ∂μ) + (∫ t, D t ∂μ) := by
    calc
      _ = ∫ t, u t * (realNormalTest o k (χ*ψ) t : ℂ) ∂μ :=
        hY (χ*ψ) (hp.of_le (by simp)) hpc hpI
      _ = ∫ t, A t - 2*B t + D t ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          dsimp only
          rw [realNormalTest_cutoff_product o k hχ hψ t]
          simp only [A,B,D,Pi.mul_apply,W,C,R]
          push_cast
          ring
      _ = _ := by
        change (∫ t, (A - fun s => 2*B s) t + D t ∂μ) = _
        rw [integral_add (hA.sub (hB.const_mul 2)) hD']
        simp only [Pi.sub_apply]
        rw [integral_sub hA (hB.const_mul 2),integral_const_mul]
  calc
    _ = ∫ t, E t - 2*F t - D t ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        simp only [E,F,D,Pi.mul_apply,W,C]
        push_cast
        ring
    _ = (∫ t,E t ∂μ) - 2*(∫ t,F t ∂μ) - (∫ t,D t ∂μ) := by
      change (∫ t, (E - fun s => 2*F s) t - D t ∂μ) = _
      rw [integral_sub (hE.sub (hF.const_mul 2)) hD']
      simp only [Pi.sub_apply]
      rw [integral_sub hE (hF.const_mul 2),integral_const_mul]
    _ = ∫ t,A t ∂μ := by rw [hfirst,hsecond]; ring
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        simp only [A,R,Pi.mul_apply,Complex.ofReal_mul]
        ring

run_cmd recordBoundary "ACTUAL_RESTRICTED_REAL_WEAK_COMMUTATOR"

private theorem zero_padded_pair {I : Set ℝ} (hI : MeasurableSet I)
    {f g : ℝ → ℂ} (h : f =ᵐ[(volume : Measure ℝ)] I.indicator g) (ψ : ℝ → ℂ) :
    (∫ t : ℝ, f t * ψ t) = ∫ t, g t * ψ t ∂(volume.restrict I) := by
  rw [← integral_indicator hI]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  by_cases hti : t ∈ I <;> simp [ht,hti]

private theorem deriv_real_coordinate (L : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ}
    (hf : Differentiable ℝ f) :
    deriv (fun t => L (f t)) = fun t => L (deriv f t) := by
  funext t
  exact (L.hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt).deriv

private theorem conj_parts (z : ℂ) :
    (starRingEnd ℂ) z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem complex_tests_of_real_tests (o k : ℝ)
    {u y : ℝ → ℂ} (hu : MemLp u 2 (volume : Measure ℝ)) (hy : MemLp y 2 (volume : Measure ℝ))
    (hReal : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ t : ℝ, y t * (ψ t : ℂ)) = ∫ t, u t * (realNormalTest o k ψ t : ℂ))
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (∫ t : ℝ, y t * (starRingEnd ℂ) (ψ t)) =
      ∫ t, u t * (starRingEnd ℂ) (scalarNormalAdjoint o k ψ t) := by
  let R := fun t => (ψ t).re
  let J := fun t => (ψ t).im
  have hR : ContDiff ℝ ∞ R := Complex.reCLM.contDiff.comp hψ
  have hJ : ContDiff ℝ ∞ J := Complex.imCLM.contDiff.comp hψ
  have hRc : HasCompactSupport R := hψc.comp_left (g := Complex.re) (by simp)
  have hJc : HasCompactSupport J := hψc.comp_left (g := Complex.im) (by simp)
  have hψ₁ := (contDiff_infty_iff_deriv.mp hψ).2
  have hR₁ : deriv R = fun t => (deriv ψ t).re :=
    deriv_real_coordinate Complex.reCLM (hψ.differentiable (by simp))
  have hR₂ : deriv (deriv R) = fun t => (deriv (deriv ψ) t).re := by
    rw [hR₁]
    exact deriv_real_coordinate Complex.reCLM (hψ₁.differentiable (by simp))
  have hJ₁ : deriv J = fun t => (deriv ψ t).im :=
    deriv_real_coordinate Complex.imCLM (hψ.differentiable (by simp))
  have hJ₂ : deriv (deriv J) = fun t => (deriv (deriv ψ) t).im := by
    rw [hJ₁]
    exact deriv_real_coordinate Complex.imCLM (hψ₁.differentiable (by simp))
  have hReadR (t : ℝ) : (scalarNormalAdjoint o k ψ t).re = realNormalTest o k R t := by
    unfold realNormalTest
    rw [hR₂,hR₁]
    simp only [scalarNormalAdjoint,R,Complex.real_smul,Complex.add_re,
      Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hReadJ (t : ℝ) : (scalarNormalAdjoint o k ψ t).im = realNormalTest o k J t := by
    unfold realNormalTest
    rw [hJ₂,hJ₁]
    simp only [scalarNormalAdjoint,J,Complex.real_smul,Complex.add_im,
      Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hYR := integral_mul_real_test hy hR.continuous hRc
  have hYJ := integral_mul_real_test hy hJ.continuous hJc
  obtain ⟨hAR,hARc⟩ := realNormalTest_properties o k hR hRc
  obtain ⟨hAJ,hAJc⟩ := realNormalTest_properties o k hJ hJc
  have hUR := integral_mul_real_test hu hAR hARc
  have hUJ := integral_mul_real_test hu hAJ hAJc
  calc
    _ = ∫ t : ℝ, y t * (R t : ℂ) - (y t * (J t : ℂ))*Complex.I := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by dsimp only; rw [conj_parts]; dsimp [R,J]; ring
    _ = (∫ t : ℝ, y t * (R t : ℂ)) - (∫ t : ℝ, y t * (J t : ℂ))*Complex.I := by
      rw [integral_sub hYR (hYJ.mul_const Complex.I),integral_mul_const]
    _ = (∫ t : ℝ, u t * (realNormalTest o k R t : ℂ)) -
        (∫ t : ℝ, u t * (realNormalTest o k J t : ℂ))*Complex.I := by
      rw [hReal R hR hRc,hReal J hJ hJc]
    _ = ∫ t : ℝ, u t * (realNormalTest o k R t : ℂ) -
          (u t * (realNormalTest o k J t : ℂ))*Complex.I := by
      rw [integral_sub hUR (hUJ.mul_const Complex.I),integral_mul_const]
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by dsimp only; rw [conj_parts,hReadR,hReadJ]; ring

run_cmd recordBoundary "EXACT_COMPLEX_WEAK_TESTS"

private theorem coefficient_memLp {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (b : HilbertBasis ℕ ℂ V) (μ : Measure ℝ) (f : Lp V 2 μ) (j : ℕ) :
    MemLp (fun t => b.repr (f t) j) 2 μ := by
  simpa only [HilbertBasis.repr_apply_apply] using
    (show MemLp (fun t : ℝ => inner ℂ (b j) (f t)) 2 μ from (innerSL ℂ (b j)).comp_memLp f)

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_same_weak_end_cutoff_enters_the_literal_joint_Fourier_graph :
∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (δ : ℝ) (freq : Bool → ℕ → ℝ) (e : Bool),
    let I := Set.Ioi (1 : ℝ);
    let dt := (volume : Measure ℝ);
    let μ := dt.restrict I;
    let κ := normalShift δ e;
    let Test := fun ψ : ℝ → ℝ =>
      ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ I;
    let mode := fun (f : Lp V 2 μ) (j : ℕ) (t : ℝ) => b.repr (f t) j;
    let rhs := fun (j : ℕ) (ψ : ℝ → ℝ) (t : ℝ) =>
      ((freq e j : ℂ)^2 - (κ : ℂ)^2) * (ψ t : ℂ) -
        ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ);
    ∀ u du y : Lp V 2 μ,
      (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
        (∫ t : ℝ, mode du j t * (ψ t : ℂ) ∂μ) =
          -(∫ t : ℝ, mode u j t * ((deriv ψ t : ℝ) : ℂ) ∂μ)) →
      (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
        (∫ t : ℝ, mode y j t * (ψ t : ℂ) ∂μ) =
          (∫ t : ℝ, mode u j t * rhs j ψ t ∂μ)) →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) →
        tsupport χ ⊆ I → HasCompactSupport (deriv χ) →
        ∃ U Y : Lp V 2 dt,
          (fun t : ℝ => U t) =ᵐ[dt] I.indicator (fun t => (χ t : ℂ) • u t) ∧
          (fun t : ℝ => Y t) =ᵐ[dt] I.indicator (fun t =>
            (χ t : ℂ) • y t - (2 * deriv χ t : ℝ) • du t -
              (deriv (deriv χ) t + 2 * κ * deriv χ t : ℝ) • u t) ∧
          modalCompactWeakNormal b (freq e) κ U Y ∧
          (fun q => scalarFourierModes b Y q) =ᵐ[ScalarModeMeasure]
            fun q => normalSymbol δ freq e q * scalarFourierModes b U q
:= by
  intro V _ _ _ b δ freq e I dt μ κ Test mode rhs u du y hD hY χ hχ hχbound hχI hχc
  have hχ₁ := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ₂ := (contDiff_infty_iff_deriv.mp hχ₁).2
  have hχBounded : MemLp (fun t => (χ t : ℂ)) ∞ μ :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp hχ.continuous).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hχbound t).1]
        exact (hχbound t).2)
  have hTwo : MemLp (fun t => 2*deriv χ t) ∞ μ :=
    (continuous_const.mul hχ₁.continuous).memLp_top_of_hasCompactSupport hχc.mul_left μ
  have hC : MemLp (fun t => deriv (deriv χ) t + 2*κ*deriv χ t) ∞ μ :=
    (hχ₂.continuous.add (continuous_const.mul hχ₁.continuous)).memLp_top_of_hasCompactSupport
      (hχc.deriv.add hχc.mul_left) μ
  let cutU := fun t => (χ t : ℂ) • u t
  let cutY := fun t => (χ t : ℂ) • y t - (2*deriv χ t : ℝ) • du t -
    (deriv (deriv χ) t + 2*κ*deriv χ t : ℝ) • u t
  have hCutU : MemLp cutU 2 μ := hχBounded.smul (Lp.memLp u)
  have hCutY : MemLp cutY 2 μ :=
    ((hχBounded.smul (Lp.memLp y)).sub (hTwo.smul (Lp.memLp du))).sub (hC.smul (Lp.memLp u))
  have hI : MeasurableSet I := measurableSet_Ioi
  have hUp : MemLp (I.indicator cutU) 2 dt := (memLp_indicator_iff_restrict hI).2 hCutU
  have hYp : MemLp (I.indicator cutY) 2 dt := (memLp_indicator_iff_restrict hI).2 hCutY
  let U := hUp.toLp (I.indicator cutU)
  let Y := hYp.toLp (I.indicator cutY)
  have hUa : (fun t : ℝ => U t) =ᵐ[dt] I.indicator cutU := hUp.coeFn_toLp
  have hYa : (fun t : ℝ => Y t) =ᵐ[dt] I.indicator cutY := hYp.coeFn_toLp
  have hCoeffCast (j : ℕ) (r : ℝ) (f : V) :
      b.repr (r • f) j = (r : ℂ) * b.repr f j := by
    change b.repr ((r : ℂ) • f) j = _
    simp only [HilbertBasis.repr_apply_apply,inner_smul_right]
  have hUMode (j : ℕ) : (fun t => b.repr (U t) j) =ᵐ[dt]
      I.indicator (fun t => (χ t : ℂ) * mode u j t) := by
    filter_upwards [hUa] with t ht
    by_cases hti : t ∈ I
    · rw [ht,indicator_of_mem hti,indicator_of_mem hti]
      change b.repr ((χ t : ℂ) • u t) j = (χ t : ℂ) * b.repr (u t) j
      simp only [HilbertBasis.repr_apply_apply,inner_smul_right]
    · simp [ht,hti]
  have hYMode (j : ℕ) : (fun t => b.repr (Y t) j) =ᵐ[dt]
      I.indicator (fun t => (χ t : ℂ) * mode y j t -
        ((2*deriv χ t : ℝ) : ℂ) * mode du j t -
        ((deriv (deriv χ) t + 2*κ*deriv χ t : ℝ) : ℂ) * mode u j t) := by
    filter_upwards [hYa] with t ht
    by_cases hti : t ∈ I
    · rw [ht,indicator_of_mem hti,indicator_of_mem hti]
      change b.repr (((χ t : ℂ) • y t) - (2*deriv χ t : ℝ) • du t -
        (deriv (deriv χ) t + 2*κ*deriv χ t : ℝ) • u t) j = _
      calc
        _ = b.repr ((χ t : ℂ) • y t) j - b.repr ((2*deriv χ t : ℝ) • du t) j -
            b.repr ((deriv (deriv χ) t + 2*κ*deriv χ t : ℝ) • u t) j := by
          simp only [HilbertBasis.repr_apply_apply,inner_sub_right]
        _ = _ := by
          rw [hCoeffCast,hCoeffCast]
          simp only [mode,HilbertBasis.repr_apply_apply,inner_smul_right]
    · simp [ht,hti]
  run_tac liftM (recordBoundary "ACTUAL_LP_CUTOFF_AND_MODE_READS")
  have hModal : modalCompactWeakNormal b (freq e) κ U Y := by
    intro j ψ hψ hψc
    apply complex_tests_of_real_tests (freq e j) κ
      (coefficient_memLp b dt U j) (coefficient_memLp b dt Y j) _ ψ hψ hψc
    intro φ hφ hφc
    have hfirst (p : ℝ → ℝ) (hp : ContDiff ℝ 2 p)
        (hpc : HasCompactSupport p) (hpi : tsupport p ⊆ I) :
        (∫ t, mode du j t * (p t : ℂ) ∂μ) =
        -(∫ t, mode u j t * ((deriv p t : ℝ) : ℂ) ∂μ) := hD j p ⟨hp,hpc,hpi⟩
    have hsecond (p : ℝ → ℝ) (hp : ContDiff ℝ 2 p)
        (hpc : HasCompactSupport p) (hpi : tsupport p ⊆ I) :
        (∫ t, mode y j t * (p t : ℂ) ∂μ) =
          ∫ t, mode u j t * (realNormalTest (freq e j) κ p t : ℂ) ∂μ := by
      calc
        _ = ∫ t, mode u j t * rhs j p t ∂μ := hY j p ⟨hp,hpc,hpi⟩
        _ = _ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t => by
            dsimp only [rhs,realNormalTest]
            push_cast
            ring
    calc
      _ = ∫ t, ((χ t : ℂ)*mode y j t -
          ((2*deriv χ t : ℝ) : ℂ)*mode du j t -
          ((deriv (deriv χ) t + 2*κ*deriv χ t : ℝ) : ℂ)*mode u j t)*(φ t : ℂ) ∂μ :=
        zero_padded_pair hI (hYMode j) (fun t => (φ t : ℂ))
      _ = ∫ t, ((χ t : ℂ)*mode u j t)*(realNormalTest (freq e j) κ φ t : ℂ) ∂μ :=
        cutoff_real_mode (freq e j) κ I μ (coefficient_memLp b μ u j)
          (coefficient_memLp b μ du j) (coefficient_memLp b μ y j) hfirst hsecond hχ hχI hφ hφc
      _ = _ := (zero_padded_pair hI (hUMode j)
        (fun t => (realNormalTest (freq e j) κ φ t : ℂ))).symm
  run_tac liftM (recordBoundary "ACTUAL_FULL_LINE_MODAL_WEAK_GRAPH")
  exact ⟨U,Y,hUa,hYa,hModal,modalWeakNormal_implies_jointFourierGraph b δ freq e U Y hModal⟩

run_cmd recordBoundary "ACTUAL_JOINT_FOURIER_GRAPH"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCutoffHasItsExactFullCylinderFourierGraph

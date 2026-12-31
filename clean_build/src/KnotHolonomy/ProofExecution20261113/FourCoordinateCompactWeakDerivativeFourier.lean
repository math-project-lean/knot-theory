import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDerivativeFourier

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B416:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_62bf63515b40_B416_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B416" then
    IO.FS.withFile "B416_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"



private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev μ₀ : Measure E4 := volume

private theorem compact_l2_integrable {K : Set E4} (hK : IsCompact K)
    {f : E4 → Fiber} (hSupp : Function.support f ⊆ K) (hf : MemLp f 2 μ₀) :
    Integrable f μ₀ := by
  let : IsFiniteMeasure (μ₀.restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  have hOne : MemLp f 1 (μ₀.restrict K) :=
    (hf.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num)
  have hIndicator : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · exact Set.indicator_of_mem hx f
    · have hZero : f x = 0 := by
        by_contra hn
        exact hx (hSupp hn)
      rw [Set.indicator_of_notMem hx f, hZero]
  apply memLp_one_iff_integrable.mp
  change eLpNorm f 1 μ₀ < ⊤
  rw [← hIndicator, eLpNorm_indicator_eq_eLpNorm_restrict hK.isClosed.measurableSet]
  exact hOne.eLpNorm_lt_top

private theorem bump_covering_compact {K : Set E4} (hK : IsCompact K) :
    ∃ χ : ContDiffBump (0 : E4), K ⊆ Metric.ball 0 χ.rIn := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E4)
  let r : ℝ := max R 1
  let χ : ContDiffBump (0 : E4) :=
    ⟨r, r + 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), lt_add_of_pos_right _ zero_lt_one⟩
  exact ⟨χ, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩

run_cmd recordBoundary "ACTUAL_COMPACT_L1_AND_TEST_CUTOFF_END"

private def phaseLinear (ξ : E4) : E4 →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp ((2 * Real.pi) • innerSL ℝ ξ))

private def multiplier (i : Fin 4) (ξ : E4) : ℂ :=
  (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I)

private theorem phaseLinear_formula (ξ x : E4) :
    phaseLinear ξ x = (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) := by
  change Complex.I * ((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) = _
  rw [real_inner_comm ξ x, mul_comm Complex.I]

private theorem phaseLinear_basis (i : Fin 4) (ξ : E4) :
    phaseLinear ξ (basis i) = multiplier i ξ := by
  simp [phaseLinear_formula, multiplier, basis, EuclideanSpace.inner_single_left]

private def positivePhase (ξ x : E4) : ℂ := Complex.exp (phaseLinear ξ x)

private def negativePhase (ξ x : E4) : ℂ := Complex.exp (-(phaseLinear ξ x))

private theorem negativePhase_formula (ξ x : E4) :
    negativePhase ξ x = Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) := by
  rw [negativePhase, phaseLinear_formula]
  congr 1
  push_cast
  ring

private theorem conj_positivePhase (ξ x : E4) :
    starRingEnd ℂ (positivePhase ξ x) = negativePhase ξ x := by
  rw [positivePhase, negativePhase, ← Complex.exp_conj]
  congr 1
  rw [phaseLinear_formula, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private theorem conj_multiplier (i : Fin 4) (ξ : E4) :
    starRingEnd ℂ (multiplier i ξ) = -multiplier i ξ := by
  rw [multiplier, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private def planeWave (ξ : E4) (e : Fiber) (x : E4) : Fiber := positivePhase ξ x • e

private def cutoffTest (χ : ContDiffBump (0 : E4)) (ξ : E4) (e : Fiber) (x : E4) : Fiber :=
  χ x • planeWave ξ e x

private theorem cutoffTest_smooth (χ : ContDiffBump (0 : E4)) (ξ : E4) (e : Fiber) :
    ContDiff ℝ ∞ (cutoffTest χ ξ e) := by
  exact χ.contDiff.smul (((phaseLinear ξ).contDiff.cexp).smul contDiff_const)

private theorem cutoffTest_supported (χ : ContDiffBump (0 : E4)) (ξ : E4) (e : Fiber) :
    HasCompactSupport (cutoffTest χ ξ e) :=
  χ.hasCompactSupport.smul_right

private theorem cutoffTest_at_ball (χ : ContDiffBump (0 : E4)) (ξ : E4) (e : Fiber)
    {x : E4} (hx : x ∈ Metric.ball 0 χ.rIn) : cutoffTest χ ξ e x = planeWave ξ e x := by
  rw [cutoffTest, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_smul]

private theorem cutoffTest_derivative_at_ball (χ : ContDiffBump (0 : E4))
    (ξ : E4) (e : Fiber) (i : Fin 4) {x : E4} (hx : x ∈ Metric.ball 0 χ.rIn) :
    fderiv ℝ (cutoffTest χ ξ e) x (basis i) = (positivePhase ξ x * multiplier i ξ) • e := by
  have hEq : cutoffTest χ ξ e =ᶠ[𝓝 x] planeWave ξ e :=
    (χ.eventuallyEq_one_of_mem_ball hx).mono fun y hy => by
      have hy' : χ y = 1 := hy
      rw [cutoffTest, hy', one_smul]
  have hD : HasFDerivAt (planeWave ξ e)
      ((positivePhase ξ x • phaseLinear ξ).smulRight e) x :=
    ((phaseLinear ξ).hasFDerivAt (x := x)).cexp.smul_const e
  rw [hEq.fderiv_eq (𝕜 := ℝ), hD.fderiv, ContinuousLinearMap.smulRight_apply]
  change (positivePhase ξ x * phaseLinear ξ (basis i)) • e = _
  rw [phaseLinear_basis]

run_cmd recordBoundary "ACTUAL_POSITIVE_PHASE_AND_REAL_DERIVATIVE_END"

private theorem phase_integrable (ξ : E4) {f : E4 → Fiber} (hf : Integrable f μ₀) :
    Integrable (fun x => negativePhase ξ x • f x) μ₀ := by
  have hContinuous : Continuous (negativePhase ξ) :=
    Complex.continuous_exp.comp (phaseLinear ξ).continuous.neg
  refine hf.norm.mono' (hContinuous.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    rw [norm_smul, negativePhase_formula, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem fourier_phase_integral (f : E4 → Fiber) (ξ : E4) :
    (𝓕 f) ξ = ∫ x : E4, negativePhase ξ x • f x ∂μ₀ := by
  rw [Real.fourier_eq']
  simp_rw [negativePhase_formula]

private theorem test_value_inner {K : Set E4} (χ : ContDiffBump (0 : E4))
    (hBall : K ⊆ Metric.ball 0 χ.rIn) (ξ : E4) (e : Fiber)
    {g : E4 → Fiber} (hg : Function.support g ⊆ K) (x : E4) :
    inner ℂ (cutoffTest χ ξ e x) (g x) = inner ℂ e (negativePhase ξ x • g x) := by
  by_cases hx : x ∈ K
  · rw [cutoffTest_at_ball χ ξ e (hBall hx), planeWave, inner_smul_left, inner_smul_right,
      conj_positivePhase]
  · have hgZero : g x = 0 := by
      by_contra h
      exact hx (hg h)
    simp [hgZero]

private theorem test_deriv_inner {K : Set E4} (χ : ContDiffBump (0 : E4))
    (hBall : K ⊆ Metric.ball 0 χ.rIn) (ξ : E4) (e : Fiber) (i : Fin 4)
    {u : E4 → Fiber} (hu : Function.support u ⊆ K) (x : E4) :
    inner ℂ (fderiv ℝ (cutoffTest χ ξ e) x (basis i)) (u x) =
      (-multiplier i ξ) • inner ℂ e (negativePhase ξ x • u x) := by
  by_cases hx : x ∈ K
  · rw [cutoffTest_derivative_at_ball χ ξ e i (hBall hx), inner_smul_left, inner_smul_right,
      map_mul, conj_positivePhase, conj_multiplier, smul_eq_mul]
    ring
  · have huZero : u x = 0 := by
      by_contra h
      exact hx (hu h)
    simp [huZero]

private theorem weak_test_fourier_coordinate {K : Set E4}
    (χ : ContDiffBump (0 : E4)) (hBall : K ⊆ Metric.ball 0 χ.rIn)
    (ξ : E4) (e : Fiber) (i : Fin 4) {u g : E4 → Fiber}
    (hu : Function.support u ⊆ K) (hg : Function.support g ⊆ K)
    (huI : Integrable u μ₀) (hgI : Integrable g μ₀)
    (hWeak : (∫ x : E4, inner ℂ (cutoffTest χ ξ e x) (g x) ∂μ₀) =
      -(∫ x : E4, inner ℂ (fderiv ℝ (cutoffTest χ ξ e) x (basis i)) (u x) ∂μ₀)) :
    inner ℂ e ((𝓕 g) ξ) = inner ℂ e (multiplier i ξ • (𝓕 u) ξ) := by
  have hLeft : (∫ x : E4, inner ℂ (cutoffTest χ ξ e x) (g x) ∂μ₀) =
      inner ℂ e ((𝓕 g) ξ) := by
    calc
      _ = ∫ x : E4, inner ℂ e (negativePhase ξ x • g x) ∂μ₀ :=
        integral_congr_ae (Eventually.of_forall (test_value_inner χ hBall ξ e hg))
      _ = _ := by rw [integral_inner (phase_integrable ξ hgI) e, fourier_phase_integral]
  have hRight : (∫ x : E4, inner ℂ (fderiv ℝ (cutoffTest χ ξ e) x (basis i)) (u x) ∂μ₀) =
      (-multiplier i ξ) * inner ℂ e ((𝓕 u) ξ) := by
    calc
      _ = ∫ x : E4, (-multiplier i ξ) • inner ℂ e (negativePhase ξ x • u x) ∂μ₀ :=
        integral_congr_ae (Eventually.of_forall (test_deriv_inner χ hBall ξ e i hu))
      _ = _ := by
        rw [integral_smul, integral_inner (phase_integrable ξ huI) e, fourier_phase_integral, smul_eq_mul]
  rw [← hLeft, hWeak, hRight, inner_smul_right, neg_mul, neg_neg]

run_cmd recordBoundary "HERMITIAN_TEST_AND_POSITIVE_FOURIER_MULTIPLIER_END"

set_option linter.unusedVariables false in
theorem original_compact_weak_direction_fourier :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
      let WD := fun (i : Fin 4) (u v : E4 → C) =>
        ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
          (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
      ∀ (i : Fin 4) (K : Set E4) (u g : E4 → C),
        IsCompact K → Function.support u ⊆ K → Function.support g ⊆ K →
        MemLp u 2 μ → MemLp g 2 μ → WD i u g →
        Integrable u μ ∧ Integrable g μ ∧
          ∀ ξ : E4, (𝓕 g) ξ =
            (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I) • (𝓕 u) ξ := by
  intro C μ d WD i K u g hK hu hg hu₂ hg₂ hWD
  have huI : Integrable u μ := compact_l2_integrable hK hu hu₂
  have hgI : Integrable g μ := compact_l2_integrable hK hg hg₂
  refine ⟨huI, hgI, ?_⟩
  obtain ⟨χ, hBall⟩ := bump_covering_compact hK
  intro ξ
  change (𝓕 g) ξ = multiplier i ξ • (𝓕 u) ξ
  apply PiLp.ext
  intro k
  let e : Fiber := EuclideanSpace.single k (1 : ℂ)
  have hTest :=
    (hWD (cutoffTest χ ξ e) (cutoffTest_smooth χ ξ e) (cutoffTest_supported χ ξ e)).2.2
  have h := weak_test_fourier_coordinate χ hBall ξ e i hu hg huI hgI hTest
  simpa only [e, EuclideanSpace.inner_single_left, map_one, one_mul] using h

run_cmd recordBoundary "EXACT_ORIGINAL_FOURIER_WEAK_DERIVATIVE_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDerivativeFourier

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false

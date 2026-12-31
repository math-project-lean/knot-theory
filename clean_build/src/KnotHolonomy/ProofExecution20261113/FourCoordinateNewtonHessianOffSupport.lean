import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianKernelBounds
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianPrincipalValue
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianOffSupport

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Filter Set
open scoped ContDiff MeasureTheory _root_.Topology

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B309:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_06a01ed16ae7_B309_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B309" then
    IO.FS.withFile "B309_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def newtonPotential (x : E4) : ℝ := -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹

private def directional (w : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ w x (basis i)

private def newtonConvolution (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ y : E4, newtonPotential y * f (x - y)

private def kernel (i j : Fin 4) (x : E4) : ℝ :=
  (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
    (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3)

private def reflectTest (f : E4 → ℝ) (x y : E4) : ℝ := f (x - y)

private theorem directional_smooth {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w) (i : Fin 4) :
    ContDiff ℝ ∞ (directional w i) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hw.fderiv_right (by simp))

private theorem directional_reflect {w : E4 → ℝ} (hw : Differentiable ℝ w)
    (x : E4) (i : Fin 4) :
    directional (reflectTest w x) i = -(reflectTest (directional w i) x) := by
  funext y
  have hInside : HasFDerivAt (fun z : E4 => x - z) (-ContinuousLinearMap.id ℝ E4) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have hOutside := (hw (x - y)).hasFDerivAt
  have hDerivative : fderiv ℝ (reflectTest w x) y =
      (fderiv ℝ w (x - y)).comp (-ContinuousLinearMap.id ℝ E4) :=
    (hOutside.comp y hInside).fderiv
  simp [directional, hDerivative, reflectTest]

private theorem directional_second_reflect (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : E4) (i j : Fin 4) (y : E4) :
    directional (directional (reflectTest f x) i) j y =
      directional (directional f i) j (x - y) := by
  rw [directional_reflect (hf.differentiable (by simp)) x i]
  change (fderiv ℝ (-reflectTest (directional f i) x) y) (basis j) = _
  rw [fderiv_neg]
  change -directional (reflectTest (directional f i) x) j y = _
  rw [directional_reflect ((directional_smooth hf i).differentiable (by simp)) x j]
  simp only [Pi.neg_apply, neg_neg, reflectTest]

private theorem reflect_test_eventually_zero (f : E4 → ℝ) (x : E4) (hx : x ∉ tsupport f) :
    ∀ᶠ y : E4 in 𝓝 (0 : E4), reflectTest f x y = 0 := by
  have hMap : Continuous (fun y : E4 => x - y) := continuous_const.sub continuous_id
  have hTendsto : Tendsto (fun y : E4 => x - y) (𝓝 (0 : E4)) (𝓝 x) := by
    simpa only [sub_zero] using (hMap.continuousAt (x := (0 : E4))).tendsto
  have hNear : ∀ᶠ z : E4 in 𝓝 x, z ∉ tsupport f :=
    (isClosed_tsupport f).isOpen_compl.mem_nhds hx
  exact (hTendsto.eventually hNear).mono fun y hy =>
    (image_eq_zero_of_notMem_tsupport hy : f (x - y) = 0)

run_cmd recordBoundary "REFLECTED_TEST_DERIVATIVES_AND_ZERO_NEAR_ORIGIN_END"

private theorem kernel_smooth_off_zero (i j : Fin 4) :
    ContDiffOn ℝ ∞ (kernel i j) ({0}ᶜ : Set E4) :=
  (FourCoordinateNewtonHessianKernelBounds.newton_hessian_kernel_size_and_derivative_bounds i j).1

private theorem kernel_product_integrable (ψ : E4 → ℝ) (hψ : Continuous ψ)
    (hCompact : HasCompactSupport ψ) (hNear : ∀ᶠ y in 𝓝 (0 : E4), ψ y = 0)
    (i j : Fin 4) :
    Integrable (fun y : E4 => kernel i j y * ψ y) volume := by
  have hContinuous : Continuous (fun y : E4 => kernel i j y * ψ y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y = 0
    · subst y
      have hConstant : ContinuousAt (fun _ : E4 => (0 : ℝ)) (0 : E4) := continuousAt_const
      apply hConstant.congr
      filter_upwards [hNear] with z hz
      simp [hz]
    · have hMem : ({0}ᶜ : Set E4) ∈ 𝓝 y :=
        isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hy)
      exact ((kernel_smooth_off_zero i j).continuousOn.continuousAt hMem).mul hψ.continuousAt
  exact hContinuous.integrable_of_hasCompactSupport hCompact.mul_left

private theorem cutoff_integral_eventually_full (ψ : E4 → ℝ)
    (hNear : ∀ᶠ y in 𝓝 (0 : E4), ψ y = 0) (i j : Fin 4) :
    Tendsto (fun ε : ℝ => ∫ y : E4 in {y : E4 | ε < ‖y‖}, kernel i j y * ψ y)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (∫ y : E4, kernel i j y * ψ y)) := by
  obtain ⟨δ, hδ, hZero⟩ := Metric.mem_nhds_iff.mp hNear
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), ε < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [hSmall] with ε hε
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hNorm : ‖y‖ ≤ ε := le_of_not_gt (show ¬ ε < ‖y‖ from hy)
  have hBall : y ∈ Metric.ball (0 : E4) δ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hNorm.trans_lt hε
  exact mul_eq_zero_of_right (kernel i j y) (hZero hBall)

private theorem principal_value_reflected (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hCompact : HasCompactSupport f) (x : E4) (hx : x ∉ tsupport f) (i j : Fin 4) :
    Integrable (fun y : E4 => kernel i j y * reflectTest f x y) volume ∧
    directional (directional (newtonConvolution f) i) j x =
      ∫ y : E4, kernel i j y * reflectTest f x y := by
  let ψ := reflectTest f x
  have hψ : ContDiff ℝ ∞ ψ := hf.comp (contDiff_const.sub contDiff_id)
  have hψCompact : HasCompactSupport ψ :=
    hCompact.comp_homeomorph (IsometryEquiv.subLeft x).toHomeomorph
  have hNear := reflect_test_eventually_zero f x hx
  have hZero : ψ 0 = 0 := by
    change f (x - 0) = 0
    simpa only [sub_zero] using (image_eq_zero_of_notMem_tsupport hx : f x = 0)
  obtain ⟨R, hR, hSupport⟩ := hψCompact.isBounded.subset_ball_lt 0 (0 : E4)
  obtain ⟨_, hPV, hGreen⟩ :=
    FourCoordinateNewtonHessianPrincipalValue.original_newton_hessian_distribution_principal_value
      R hR ψ hψ hψCompact hSupport i j
  have hLimit := cutoff_integral_eventually_full ψ hNear i j
  have hPVValue : (∫ y : E4 in Metric.ball (0 : E4) R, kernel i j y * (ψ y - ψ 0)) =
      ∫ y : E4, kernel i j y * ψ y :=
    tendsto_nhds_unique hPV hLimit
  have hDerivative :
      directional (directional (newtonConvolution f) i) j x =
        ∫ y : E4, newtonPotential y * directional (directional f i) j (x - y) := by
    have hConv := FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian
      f hf hCompact
    exact ((hConv.2 x).2.2.1 j i).2
  refine ⟨kernel_product_integrable ψ hψ.continuous hψCompact hNear i j, ?_⟩
  calc
    _ = ∫ y : E4, newtonPotential y * directional (directional f i) j (x - y) := hDerivative
    _ = ∫ y : E4, newtonPotential y * directional (directional ψ i) j y := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y =>
        congrArg (newtonPotential y * ·) (directional_second_reflect f hf x i j y).symm
    _ = ∫ y : E4, kernel i j y * ψ y := by
      have hPVResult :
          (∫ y : E4, newtonPotential y * directional (directional ψ i) j y) =
          (∫ y : E4 in Metric.ball (0 : E4) R, kernel i j y * (ψ y - ψ 0)) +
            (if i = j then 1 / 4 else 0) * ψ 0 := hGreen
      rw [hPVResult, hPVValue, hZero, mul_zero, add_zero]

run_cmd recordBoundary "ACTUAL_B304_PRINCIPAL_VALUE_AND_B307_DERIVATIVE_END"

private theorem kernel_off_support (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hCompact : HasCompactSupport f) (x : E4) (hx : x ∉ tsupport f) (i j : Fin 4) :
    Integrable (fun z : E4 => kernel i j (x - z) * f z) volume ∧
    directional (directional (newtonConvolution f) i) j x =
      ∫ z : E4, kernel i j (x - z) * f z := by
  obtain ⟨hIntegrable, hDerivative⟩ := principal_value_reflected f hf hCompact x hx i j
  let k : E4 → ℝ := fun z => kernel i j (x - z) * f z
  have hComp : k ∘ (fun y : E4 => x - y) = fun y => kernel i j y * reflectTest f x y := by
    funext y
    have hInvolutive : x - (x - y) = y := by abel
    simp only [Function.comp_apply, k, hInvolutive, reflectTest]
  have hMeasure : MeasurePreserving (fun y : E4 => x - y) (volume : Measure E4) volume :=
    (volume : Measure E4).measurePreserving_sub_left x
  have hEmbedding : MeasurableEmbedding (fun y : E4 => x - y) := measurableEmbedding_subLeft x
  have hkIntegrable : Integrable k volume := by
    apply (hMeasure.integrable_comp_emb hEmbedding).mp
    rw [hComp]
    exact hIntegrable
  refine ⟨hkIntegrable, hDerivative.trans ?_⟩
  have hIntegral : (∫ y : E4, (k ∘ (fun y : E4 => x - y)) y) = ∫ z : E4, k z :=
    hMeasure.integral_comp hEmbedding k
  rw [hComp] at hIntegral
  exact hIntegral

run_cmd recordBoundary "ORIGINAL_HAAR_REFLECTION_INTEGRAL_END"

private theorem far_kernel_bound (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hCompact : HasCompactSupport f) (R : ℝ) (hR : 0 < R)
    (hSupport : tsupport f ⊆ Metric.closedBall (0 : E4) R)
    (x : E4) (hx : 2 * R ≤ ‖x‖) (i j : Fin 4) :
    |directional (directional (newtonConvolution f) i) j x| ≤
      (80 / (2 * Real.pi ^ 2)) * (∫ z : E4, |f z|) / ‖x‖ ^ 4 := by
  have hxPos : 0 < ‖x‖ := by linarith
  have hxOff : x ∉ tsupport f := by
    intro hxIn
    have hxR : ‖x‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hSupport hxIn
    linarith
  obtain ⟨hKernelInt, hKernelValue⟩ := kernel_off_support f hf hCompact x hxOff i j
  let c : ℝ := (80 / (2 * Real.pi ^ 2)) / ‖x‖ ^ 4
  have hBound (z : E4) : |kernel i j (x - z) * f z| ≤ c * |f z| := by
    by_cases hz : z ∈ tsupport f
    · have hzR : ‖z‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hSupport hz
      have hDistance : ‖x‖ / 2 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
      have hNonzero : x - z ≠ 0 := by
        apply norm_pos_iff.mp
        linarith
      have hSize : |kernel i j (x - z)| ≤ (5 / (2 * Real.pi ^ 2)) / ‖x - z‖ ^ 4 :=
        ((FourCoordinateNewtonHessianKernelBounds.newton_hessian_kernel_size_and_derivative_bounds
          i j).2 (x - z) hNonzero).1
      have hPow : (‖x‖ / 2) ^ 4 ≤ ‖x - z‖ ^ 4 :=
        pow_le_pow_left₀ (by positivity) hDistance 4
      have hReciprocal : (5 / (2 * Real.pi ^ 2)) / ‖x - z‖ ^ 4 ≤
          (5 / (2 * Real.pi ^ 2)) / (‖x‖ / 2) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
      have hScale : (5 / (2 * Real.pi ^ 2)) / (‖x‖ / 2) ^ 4 = c := by
        unfold c
        field_simp [hxPos.ne', Real.pi_ne_zero]
        ring
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hSize.trans (hReciprocal.trans_eq hScale)) (abs_nonneg _)
    · have hzZero : f z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hzZero]
  have hFint : Integrable (fun z : E4 => |f z|) volume :=
    (hf.continuous.integrable_of_hasCompactSupport hCompact).abs
  rw [hKernelValue]
  calc
    |∫ z : E4, kernel i j (x - z) * f z| ≤ ∫ z : E4, |kernel i j (x - z) * f z| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z : E4, c * |f z| := integral_mono hKernelInt.abs (hFint.const_mul c) hBound
    _ = _ := by
      rw [integral_const_mul]
      unfold c
      ring

run_cmd recordBoundary "EXACT_FAR_DECAY_BOUND_END"

theorem original_newton_hessian_convolution_off_support :
    ∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ w x (basis i);
      let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y);
      let K := fun (i j : Fin 4) (x : E4) =>
        (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
          (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3);
      (∀ x : E4, x ∉ tsupport f → ∀ i j : Fin 4,
        Integrable (fun z : E4 => K i j (x - z) * f z) volume ∧
        D (D u i) j x = ∫ z : E4, K i j (x - z) * f z) ∧
      ∀ R : ℝ, 0 < R → tsupport f ⊆ Metric.closedBall (0 : E4) R →
        ∀ x : E4, 2 * R ≤ ‖x‖ → ∀ i j : Fin 4,
          |D (D u i) j x| ≤ (80 / (2 * Real.pi ^ 2)) * (∫ z : E4, |f z|) / ‖x‖ ^ 4 := by
  intro f hf hCompact
  exact ⟨kernel_off_support f hf hCompact, far_kernel_bound f hf hCompact⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianOffSupport

import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationMass
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationTrace
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialLimit
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianAnnulusCancellation
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSupportDirectionalGreen
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizedHessian
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizedKernelCancellation
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRenormalizedTestLimit
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

open scoped _root_.Topology

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianPrincipalValue

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Filter
open Set
open scoped ContDiff
open scoped MeasureTheory
open scoped Topology

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B304:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_92f3f34ee5d1_B304_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B304" then
    IO.FS.withFile "B304_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev regularized (ε : ℝ) (x : E4) : ℝ :=
  -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2 + ε ^ 2)⁻¹

private abbrev density (ε : ℝ) (x : E4) : ℝ :=
  2 * ε ^ 2 / (Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3)

private abbrev densityOne (x : E4) : ℝ :=
  2 / (Real.pi ^ 2 * (‖x‖ ^ 2 + 1) ^ 3)

private abbrev rightAtZero : Filter ℝ := 𝓝[Ioi (0 : ℝ)] (0 : ℝ)

private abbrev coordinateDerivative (u : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ u x (basis i)

private abbrev kernel (i j : Fin 4) (x : E4) : ℝ :=
  (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
    (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3)

private abbrev cancelingKernel (ε : ℝ) (i j : Fin 4) (x : E4) : ℝ :=
  ((if i = j then ‖x‖ ^ 2 else 0) - 4 * x i * x j) /
    (2 * Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3)

private abbrev diagonalWeight (i j : Fin 4) : ℝ := if i = j then 1 / 4 else 0

private abbrev annulus (r R : ℝ) : Set E4 := {x : E4 | r < ‖x‖ ∧ ‖x‖ < R}

private theorem coordinateDerivative_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (coordinateDerivative u i) := by
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact hDerivative.clm_apply contDiff_const

private theorem continuous_compact_norm_bound {φ : E4 → ℝ} (hφ : Continuous φ)
    (hSupport : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ x : E4, ‖φ x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hSupport.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (hB x hx).trans (le_max_left B 0)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right B 0

private theorem density_test_scaling (φ : E4 → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (∫ x : E4, φ x * density ε x) = ∫ y : E4, φ (ε • y) * densityOne y := by
  obtain ⟨_, _, _, hScale⟩ :=
    FourCoordinateNewtonRegularizationMass.newton_regularization_density_exact_mass_and_scaling ε hε
  let H (x : E4) := φ x * densityOne (ε⁻¹ • x)
  have hDim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  calc
    _ = ∫ x : E4, (ε ^ 4)⁻¹ * H x := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change φ x * density ε x = (ε ^ 4)⁻¹ * (φ x * densityOne (ε⁻¹ • x))
      rw [show density ε x = (ε ^ 4)⁻¹ * densityOne (ε⁻¹ • x) from hScale x]
      ring
    _ = (ε ^ 4)⁻¹ * ∫ x : E4, H x := integral_const_mul _ _
    _ = ∫ y : E4, H (ε • y) := by
      simpa only [hDim, smul_eq_mul] using
        (Measure.integral_comp_smul_of_nonneg (volume : Measure E4) H ε (hR := hε.le)).symm
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      have hy : ε⁻¹ • (ε • y) = y := by
        rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      simp only [H, hy]

run_cmd recordBoundary "ACTUAL_DENSITY_DILATION_AND_DIMENSION_END"

private theorem density_test_limit {φ : E4 → ℝ}
    (hφ : Continuous φ) (hSupport : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : E4, φ x * density ε x) rightAtZero (𝓝 (φ 0)) := by
  have hDensityOne : density (1 : ℝ) = densityOne := by
    funext x
    simp only [density, densityOne, one_pow, mul_one]
  obtain ⟨hPos, hInt, hMass, _⟩ :=
    FourCoordinateNewtonRegularizationMass.newton_regularization_density_exact_mass_and_scaling
      1 zero_lt_one
  change (∀ x : E4, 0 ≤ density 1 x) at hPos
  change Integrable (density 1) volume at hInt
  change (∫ x : E4, density 1 x) = 1 at hMass
  rw [hDensityOne] at hPos hInt hMass
  obtain ⟨C, hBound⟩ := continuous_compact_norm_bound hφ hSupport
  let weighted (ε : ℝ) (y : E4) := φ (ε • y) * densityOne y
  have hMeas : ∀ᶠ ε in rightAtZero, AEStronglyMeasurable (weighted ε) volume := by
    refine Eventually.of_forall fun ε => ?_
    have hDilation : Continuous (fun y : E4 => ε • y) := continuous_const_smul ε
    have hScaled : Continuous (fun y : E4 => φ (ε • y)) := hφ.comp hDilation
    exact hScaled.aestronglyMeasurable.mul hInt.aestronglyMeasurable
  have hDom : ∀ᶠ ε in rightAtZero, ∀ᵐ y ∂(volume : Measure E4),
      ‖weighted ε y‖ ≤ C * densityOne y := by
    refine Eventually.of_forall fun ε => Eventually.of_forall fun y => ?_
    change ‖φ (ε • y) * densityOne y‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (hPos y)]
    exact mul_le_mul_of_nonneg_right (hBound _) (hPos y)
  have hPointwise : ∀ᵐ y ∂(volume : Measure E4),
      Tendsto (fun ε : ℝ => weighted ε y) rightAtZero (𝓝 (φ 0 * densityOne y)) := by
    refine Eventually.of_forall fun y => ?_
    have hSmul : Continuous (fun ε : ℝ => ε • y) := continuous_id.smul continuous_const
    have hArgument : Tendsto (fun ε : ℝ => ε • y) rightAtZero (𝓝 (0 : E4)) := by
      simpa only [zero_smul] using (hSmul.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hAtZero : Tendsto φ (𝓝 (0 : E4)) (𝓝 (φ 0)) := hφ.continuousAt
    exact (hAtZero.comp hArgument).mul tendsto_const_nhds
  have hConverges := tendsto_integral_filter_of_dominated_convergence
    (fun y : E4 => C * densityOne y) hMeas hDom (hInt.const_mul C) hPointwise
  rw [integral_const_mul, hMass, mul_one] at hConverges
  apply hConverges.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))] with ε hε
  exact (density_test_scaling φ ε hε).symm

run_cmd recordBoundary "ACTUAL_SCALING_AND_MASS_ONE_LIMIT_END"

private theorem regularized_directional_green {φ : E4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hSupport : HasCompactSupport φ) (ε : ℝ) (hε : 0 < ε) (i j : Fin 4) :
    (∫ x : E4, regularized ε x * coordinateDerivative (coordinateDerivative φ i) j x) =
      (∫ x : E4, cancelingKernel ε i j x * φ x) +
        diagonalWeight i j * (∫ x : E4, φ x * density ε x) := by
  have hSmooth : ContDiff ℝ ∞ (regularized ε) :=
    (FourCoordinateNewtonRegularizationTrace.newton_regularized_potential_exact_laplacian ε hε).1
  have hGreen :=
    FourCoordinateCompactSupportDirectionalGreen.compact_test_directional_second_green
      (regularized ε) φ hSmooth hφ hSupport j i
  have hHessian (x : E4) :
      coordinateDerivative (coordinateDerivative (regularized ε) j) i x =
        cancelingKernel ε i j x + diagonalWeight i j * density ε x :=
    FourCoordinateNewtonRegularizedHessian.original_newton_regularized_hessian_decomposition
      ε hε x i j
  obtain ⟨_, hDensity, _, _⟩ :=
    FourCoordinateNewtonRegularizationMass.newton_regularization_density_exact_mass_and_scaling ε hε
  obtain ⟨C, hBound⟩ := continuous_compact_norm_bound hφ.continuous hSupport
  have hTestDensity : Integrable (fun x : E4 => φ x * density ε x) volume :=
    hDensity.bdd_mul hφ.continuous.aestronglyMeasurable (Eventually.of_forall hBound)
  have hDeltaDensity : Integrable (fun x : E4 => diagonalWeight i j * (φ x * density ε x)) volume :=
    hTestDensity.const_mul (diagonalWeight i j)
  have hMixed : Integrable (fun x : E4 =>
      φ x * coordinateDerivative (coordinateDerivative (regularized ε) j) i x) volume :=
    hGreen.2.1
  have hKernel : Integrable (fun x : E4 => cancelingKernel ε i j x * φ x) volume := by
    refine (hMixed.sub hDeltaDensity).congr (Eventually.of_forall fun x => ?_)
    change φ x * coordinateDerivative (coordinateDerivative (regularized ε) j) i x -
      diagonalWeight i j * (φ x * density ε x) = cancelingKernel ε i j x * φ x
    rw [hHessian]
    ring
  calc
    _ = ∫ x : E4, φ x * coordinateDerivative (coordinateDerivative (regularized ε) j) i x :=
      hGreen.2.2
    _ = ∫ x : E4, cancelingKernel ε i j x * φ x + diagonalWeight i j * (φ x * density ε x) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change φ x * coordinateDerivative (coordinateDerivative (regularized ε) j) i x =
        cancelingKernel ε i j x * φ x + diagonalWeight i j * (φ x * density ε x)
      rw [hHessian]
      ring
    _ = (∫ x : E4, cancelingKernel ε i j x * φ x) +
        (∫ x : E4, diagonalWeight i j * (φ x * density ε x)) := integral_add hKernel hDeltaDensity
    _ = _ := by rw [integral_const_mul]

run_cmd recordBoundary "ACTUAL_ORDERED_GREEN_AND_MIXED_HESSIAN_END"

private theorem test_integral_eq_renormalized (s : Set E4) (F φ : E4 → ℝ)
    (hF : IntegrableOn F s volume) (hZero : (∫ x : E4 in s, F x) = 0)
    (hRen : IntegrableOn (fun x : E4 => F x * (φ x - φ 0)) s volume) :
    (∫ x : E4 in s, F x * φ x) = ∫ x : E4 in s, F x * (φ x - φ 0) := by
  have hConst : Integrable (fun x : E4 => φ 0 * F x) (volume.restrict s) :=
    Integrable.const_mul hF (φ 0)
  calc
    _ = ∫ x : E4 in s, F x * (φ x - φ 0) + φ 0 * F x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    _ = (∫ x : E4 in s, F x * (φ x - φ 0)) + (∫ x : E4 in s, φ 0 * F x) :=
      integral_add hRen hConst
    _ = _ := by rw [integral_const_mul, hZero, mul_zero, add_zero]

private theorem zero_off_ball {R : ℝ} {φ : E4 → ℝ}
    (hSubset : tsupport φ ⊆ Metric.ball (0 : E4) R) (x : E4)
    (hx : x ∉ Metric.ball (0 : E4) R) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hmem => hx (hSubset hmem))

private theorem punctured_test_eq_annulus {R ε : ℝ} {φ : E4 → ℝ}
    (hSubset : tsupport φ ⊆ Metric.ball (0 : E4) R) (F : E4 → ℝ) :
    (∫ x : E4 in {x : E4 | ε < ‖x‖}, F x * φ x) =
      ∫ x : E4 in annulus ε R, F x * φ x := by
  have hMeas : MeasurableSet {x : E4 | ε < ‖x‖} :=
    (isOpen_lt (continuous_const : Continuous (fun _ : E4 => ε)) continuous_norm).measurableSet
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMeas (fun _ hx => hx.1)
  intro x hx
  have hOut : x ∉ Metric.ball (0 : E4) R := by
    intro hBall
    have hNorm : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hBall
    exact hx.2 ⟨hx.1, hNorm⟩
  rw [zero_off_ball hSubset x hOut, mul_zero]

run_cmd recordBoundary "TRUE_PUNCTURED_AND_BALL_RENORMALIZATION_END"

theorem original_newton_hessian_distribution_principal_value :
    ∀ (R : ℝ), 0 < R → ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : E4) R →
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
      let K := fun (i j : Fin 4) (x : E4) =>
        (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
          (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3);
      ∀ i j : Fin 4,
        let pv := ∫ x : E4 in Metric.ball (0 : E4) R, K i j x * (φ x - φ 0);
        Integrable (fun x : E4 => Φ x * D (D φ i) j x) volume ∧
        Tendsto (fun ε : ℝ => ∫ x : E4 in {x : E4 | ε < ‖x‖}, K i j x * φ x)
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 pv) ∧
        (∫ x : E4, Φ x * D (D φ i) j x) = pv + (if i = j then 1 / 4 else 0) * φ 0 := by
  intro R hR φ hφ hSupport hSubset Φ D K i j pv
  have hTestSmooth : Continuous (D (D φ i) j) :=
    (coordinateDerivative_smooth (coordinateDerivative_smooth hφ i) j).continuous
  have hTestSupport : HasCompactSupport (D (D φ i) j) :=
    HasCompactSupport.fderiv_apply ℝ (HasCompactSupport.fderiv_apply ℝ hSupport (basis i)) (basis j)
  have hNewton :=
    FourCoordinateNewtonPotentialLimit.newton_potential_local_integrability_and_test_limit.2
      (D (D φ i) j) hTestSmooth hTestSupport
  obtain ⟨hRenBall, hRegIntegrable, hRegLimit, hCutLimit⟩ :=
    FourCoordinateNewtonRenormalizedTestLimit.original_hessian_renormalized_test_limits
      R hR φ hφ i j
  have hPos : ∀ᶠ ε in rightAtZero, 0 < ε := self_mem_nhdsWithin
  have hBelow : ∀ᶠ ε in rightAtZero, ε < R :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)
  have hCut : Tendsto (fun ε : ℝ => ∫ x : E4 in {x : E4 | ε < ‖x‖}, K i j x * φ x)
      rightAtZero (𝓝 pv) := by
    apply hCutLimit.congr'
    filter_upwards [hPos, hBelow] with ε hε hεR
    obtain ⟨hKInt, hZero⟩ :=
      FourCoordinateNewtonHessianAnnulusCancellation.newton_hessian_kernel_exact_centered_annulus_cancellation
        ε R hε hεR i j
    have hSub : annulus ε R ⊆ Metric.ball (0 : E4) R := by
      intro x hx
      simpa only [Metric.mem_ball, dist_zero_right] using hx.2
    have hRen : IntegrableOn (fun x : E4 => K i j x * (φ x - φ 0)) (annulus ε R) volume :=
      IntegrableOn.mono_set hRenBall hSub
    exact ((punctured_test_eq_annulus (ε := ε) hSubset (K i j)).trans
      (test_integral_eq_renormalized (annulus ε R) (K i j) φ hKInt hZero hRen)).symm
  have hReg : Tendsto (fun ε : ℝ => ∫ x : E4, cancelingKernel ε i j x * φ x)
      rightAtZero (𝓝 pv) := by
    apply hRegLimit.congr'
    filter_upwards [hPos] with ε hε
    obtain ⟨hLInt, hZero⟩ :=
      FourCoordinateNewtonRegularizedKernelCancellation.newton_regularized_canceling_kernel_integral_ball
        ε R hε hR i j
    have hBall : (∫ x : E4 in Metric.ball (0 : E4) R, cancelingKernel ε i j x * φ x) =
        (∫ x : E4, cancelingKernel ε i j x * φ x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [zero_off_ball hSubset x hx, mul_zero]
    exact (test_integral_eq_renormalized (Metric.ball (0 : E4) R) (cancelingKernel ε i j)
      φ hLInt hZero (hRegIntegrable ε hε)).symm.trans hBall
  have hMass := density_test_limit hφ.continuous hSupport
  have hAssembled :
      Tendsto (fun ε : ℝ => (∫ x : E4, cancelingKernel ε i j x * φ x) +
        diagonalWeight i j * (∫ x : E4, φ x * density ε x))
        rightAtZero (𝓝 (pv + diagonalWeight i j * φ 0)) :=
    hReg.add (tendsto_const_nhds.mul hMass)
  have hEqual :
      (fun ε : ℝ => (∫ x : E4, cancelingKernel ε i j x * φ x) +
        diagonalWeight i j * (∫ x : E4, φ x * density ε x)) =ᶠ[rightAtZero]
      (fun ε : ℝ => ∫ x : E4, regularized ε x * D (D φ i) j x) := by
    filter_upwards [hPos] with ε hε
    exact (regularized_directional_green hφ hSupport ε hε i j).symm
  exact ⟨hNewton.1, hCut, tendsto_nhds_unique hNewton.2.2 (hAssembled.congr' hEqual)⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_PRINCIPAL_VALUE_AND_DIAGONAL_MASS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianPrincipalValue

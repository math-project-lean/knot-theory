import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationMass
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationTrace
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSupportGreenIdentity
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialLimit
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 750000

open scoped _root_.Topology

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonDistribution

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Filter
open Set
open scoped BigOperators
open scoped ContDiff
open scoped MeasureTheory
open scoped Topology

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B294:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4de94cd9dd84_B294_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B294" then
    IO.FS.withFile "B294_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private abbrev laplace (u : E4 → ℝ) (x : E4) : ℝ :=
  ∑ i : Fin 4, coordinateDerivative (coordinateDerivative u i) i x

private theorem partial_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (coordinateDerivative u i) := by
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact hDerivative.clm_apply contDiff_const

private theorem laplace_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (laplace u) :=
  ContDiff.sum fun i _ => partial_smooth (partial_smooth hu i) i

private theorem laplace_compactSupport {φ : E4 → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (laplace φ) := by
  apply hφ.mono'
  intro x hx
  by_contra hout
  have hne : laplace φ x ≠ 0 := hx
  apply hne
  dsimp only [laplace]
  apply Finset.sum_eq_zero
  intro i _
  have hi : x ∉ tsupport (coordinateDerivative φ i) := fun hmem =>
    hout (tsupport_fderiv_apply_subset ℝ (basis i) hmem)
  simp only [coordinateDerivative, fderiv_of_notMem_tsupport ℝ hi, zero_apply]

private theorem regularized_green {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hSupport : HasCompactSupport φ) (ε : ℝ) (hε : 0 < ε) :
    (∫ x : E4, regularized ε x * laplace φ x) = (∫ x : E4, φ x * density ε x) := by
  obtain ⟨hSmooth, hTrace⟩ :=
    FourCoordinateNewtonRegularizationTrace.newton_regularized_potential_exact_laplacian ε hε
  have hGreen :=
    FourCoordinateCompactSupportGreenIdentity.compact_test_green_identity
      (regularized ε) φ hSmooth hφ hSupport
  calc
    _ = ∫ x : E4, φ x * laplace (regularized ε) x := hGreen.2.2
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (fun a : ℝ => φ x * a) (hTrace x).2

run_cmd recordBoundary "ACTUAL_REGULARIZED_GREEN_IDENTITY_END"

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
  obtain ⟨B, hB⟩ := hSupport.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  let C := max B 0
  have hBound (y : E4) : ‖φ y‖ ≤ C := by
    by_cases hy : y ∈ tsupport φ
    · exact (hB y hy).trans (le_max_left B 0)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
      exact le_max_right B 0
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

run_cmd recordBoundary "ACTUAL_ONE_SIDED_MASS_ONE_LIMIT_END"

theorem original_newton_potential_is_fundamental_solution :
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let Δφ := fun x : E4 =>
        ∑ i : Fin 4, fderiv ℝ (fun y : E4 => fderiv ℝ φ y (basis i)) x (basis i);
      Integrable (fun x : E4 => Φ x * Δφ x) volume ∧
        (∫ x : E4, Φ x * Δφ x) = φ 0 := by
  intro φ hφ hSupport Φ Δφ
  have hΔ : Continuous Δφ := (laplace_smooth hφ).continuous
  have hΔSupport : HasCompactSupport Δφ := laplace_compactSupport hSupport
  have hNewton :=
    FourCoordinateNewtonPotentialLimit.newton_potential_local_integrability_and_test_limit.2
      Δφ hΔ hΔSupport
  refine ⟨hNewton.1, ?_⟩
  have hSame :
      (fun ε : ℝ => ∫ x : E4, φ x * density ε x) =ᶠ[rightAtZero]
        (fun ε : ℝ => ∫ x : E4, regularized ε x * Δφ x) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))] with ε hε
    exact (regularized_green hφ hSupport ε hε).symm
  exact tendsto_nhds_unique hNewton.2.2 ((density_test_limit hφ.continuous hSupport).congr' hSame)

run_cmd recordBoundary "ACTUAL_ORIGINAL_NEWTON_FUNDAMENTAL_IDENTITY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonDistribution

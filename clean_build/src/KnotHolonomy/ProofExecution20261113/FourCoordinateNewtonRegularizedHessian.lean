import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationTrace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 750000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizedHessian

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Set
open scoped ContDiff
open scoped InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B300:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_eef8ee122f9b_B300_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B300" then
    IO.FS.withFile "B300_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev denominator (ε : ℝ) (x : E4) : ℝ := ‖x‖ ^ 2 + ε ^ 2

private abbrev denominatorDerivative (x : E4) : E4 →L[ℝ] ℝ :=
  (2 : ℝ) • innerSL ℝ x

private theorem denominator_ne_zero (ε : ℝ) (hε : 0 < ε) (x : E4) :
    denominator ε x ≠ 0 :=
  (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (pow_pos hε 2)).ne'

private theorem hasFDerivAt_denominator (ε : ℝ) (x : E4) :
    HasFDerivAt (denominator ε) (denominatorDerivative x) x := by
  have hNorm : HasFDerivAt (fun y : E4 => ‖y‖ ^ 2) (denominatorDerivative x) x := by
    simpa only [denominatorDerivative, two_smul] using
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  exact hNorm.add_const (ε ^ 2)

private theorem innerSL_basis (x : E4) (i : Fin 4) :
    (innerSL ℝ x) (basis i) = x i := by
  change inner ℝ x (basis i) = x i
  rw [basis, EuclideanSpace.inner_single_right]
  simp

private theorem coordinate_projection_basis (i j : Fin 4) :
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j (basis i) = (if i = j then 1 else 0) := by
  change (basis i) j = (if i = j then 1 else 0)
  by_cases hij : i = j
  · subst j
    simp [basis, EuclideanSpace.single]
  · simp [basis, EuclideanSpace.single, hij, Ne.symm hij]

private theorem hessian_of_coordinate_gradient (ε : ℝ) (hε : 0 < ε)
    (Φ : E4 → ℝ) (x : E4) (i j : Fin 4)
    (hGradient : ∀ y : E4, fderiv ℝ Φ y (basis j) =
      y j / (2 * Real.pi ^ 2 * (denominator ε y) ^ 2)) :
    fderiv ℝ (fun y : E4 => fderiv ℝ Φ y (basis j)) x (basis i) =
      (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (denominator ε x) ^ 2) -
        (4 * x i * x j) / (2 * Real.pi ^ 2 * (denominator ε x) ^ 3) := by
  have hGradientFunction : (fun y : E4 => fderiv ℝ Φ y (basis j)) =
      (fun y : E4 => y j / (2 * Real.pi ^ 2 * (denominator ε y) ^ 2)) :=
    funext hGradient
  rw [hGradientFunction]
  let a : ℝ := 2 * Real.pi ^ 2
  let divisor (y : E4) := a * (denominator ε y) ^ 2
  have hq := denominator_ne_zero ε hε x
  have hDivisor : divisor x ≠ 0 := by
    dsimp only [divisor, a]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)) (pow_ne_zero 2 hq)
  have hDen := ((hasFDerivAt_denominator ε x).pow 2).const_mul a
  have hRecip := (hasFDerivAt_inv (𝕜 := ℝ) hDivisor).comp x hDen
  have hCoord := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j
  have h := hCoord.mul hRecip
  change HasFDerivAt (fun y : E4 => y j * (divisor y)⁻¹) _ x at h
  change fderiv ℝ (fun y : E4 => y j * (divisor y)⁻¹) x (basis i) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_basis, coordinate_projection_basis,
    smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul]
  dsimp only [divisor, a]
  field_simp [hq, Real.pi_ne_zero] <;> ring

run_cmd recordBoundary "TRUE_MIXED_HESSIAN_END"

theorem original_newton_regularized_hessian_decomposition :
    ∀ ε : ℝ, 0 < ε →
      let Φε := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2 + ε ^ 2)⁻¹;
      let ρ := fun x : E4 => 2 * ε ^ 2 / (Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3);
      let L := fun (i j : Fin 4) (x : E4) =>
        ((if i = j then ‖x‖ ^ 2 else 0) - 4 * x i * x j) /
           (2 * Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3);
      ∀ (x : E4) (i j : Fin 4),
        fderiv ℝ (fun y : E4 => fderiv ℝ Φε y (basis j)) x (basis i) =
          L i j x + (if i = j then 1 / 4 else 0) * ρ x := by
  intro ε hε Φε ρ L x i j
  have hParent :=
    FourCoordinateNewtonRegularizationTrace.newton_regularized_potential_exact_laplacian ε hε
  have hGradient (y : E4) :
      fderiv ℝ Φε y (basis j) = y j / (2 * Real.pi ^ 2 * (denominator ε y) ^ 2) :=
    (hParent.2 y).1 j
  rw [hessian_of_coordinate_gradient ε hε Φε x i j hGradient]
  change
    (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (denominator ε x) ^ 2) -
        (4 * x i * x j) / (2 * Real.pi ^ 2 * (denominator ε x) ^ 3) =
      ((if i = j then ‖x‖ ^ 2 else 0) - 4 * x i * x j) /
        (2 * Real.pi ^ 2 * (denominator ε x) ^ 3) +
        (if i = j then 1 / 4 else 0) *
          (2 * ε ^ 2 / (Real.pi ^ 2 * (denominator ε x) ^ 3))
  have hq := denominator_ne_zero ε hε x
  by_cases hij : i = j
  · simp only [hij, if_true]
    field_simp [hq, Real.pi_ne_zero] <;> ring
  · simp only [hij, if_false, zero_div, zero_mul, add_zero, zero_sub]
    ring

run_cmd recordBoundary "ACTUAL_DIAGONAL_DENSITY_FRACTION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizedHessian

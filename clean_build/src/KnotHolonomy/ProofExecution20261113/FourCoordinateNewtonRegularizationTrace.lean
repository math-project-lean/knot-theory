import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 750000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationTrace

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Set
open scoped ContDiff
open scoped BigOperators
open scoped InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B290:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c35daa3b9953_B290_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B290" then
    IO.FS.withFile "B290_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev denominator (ε : ℝ) (x : E4) : ℝ := ‖x‖ ^ 2 + ε ^ 2

private abbrev denominatorDerivative (x : E4) : E4 →L[ℝ] ℝ :=
  (2 : ℝ) • innerSL ℝ x

private def regularizedKernel (ε : ℝ) (x : E4) : ℝ :=
  -(1 / (4 * Real.pi ^ 2)) * (denominator ε x)⁻¹

private abbrev gradientComponent (ε : ℝ) (j : Fin 4) (x : E4) : ℝ :=
  x j / (2 * Real.pi ^ 2 * (denominator ε x) ^ 2)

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

private theorem regularizedKernel_smooth (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (regularizedKernel ε) := by
  have hNorm : ContDiff ℝ ∞ (fun x : E4 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hDenominator : ContDiff ℝ ∞ (denominator ε) := hNorm.add contDiff_const
  exact (contDiff_const (c := -(1 / (4 * Real.pi ^ 2)))).mul
    (hDenominator.inv (denominator_ne_zero ε hε))

private theorem regularizedKernel_gradient (ε : ℝ) (hε : 0 < ε) (x : E4) (i : Fin 4) :
    fderiv ℝ (regularizedKernel ε) x (basis i) = gradientComponent ε i x := by
  have hq := denominator_ne_zero ε hε x
  have hInv := (hasFDerivAt_inv (𝕜 := ℝ) hq).comp x (hasFDerivAt_denominator ε x)
  have h := hInv.const_mul (-(1 / (4 * Real.pi ^ 2)))
  change HasFDerivAt (regularizedKernel ε) _ x at h
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_basis, smul_eq_mul, gradientComponent]
  field_simp [hq, Real.pi_ne_zero] <;> ring

run_cmd recordBoundary "REGULARIZED_POTENTIAL_AND_GRADIENT_END"

private theorem coordinate_projection_basis (i j : Fin 4) :
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j (basis i) = (if i = j then 1 else 0) := by
  change (basis i) j = (if i = j then 1 else 0)
  by_cases hij : i = j
  · subst j
    simp [basis, EuclideanSpace.single]
  · simp [basis, EuclideanSpace.single, hij, Ne.symm hij]

private theorem regularizedKernel_hessian (ε : ℝ) (hε : 0 < ε) (x : E4) (i j : Fin 4) :
    fderiv ℝ (fun y : E4 => fderiv ℝ (regularizedKernel ε) y (basis j)) x (basis i) =
      (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (denominator ε x) ^ 2) -
        (4 * x i * x j) / (2 * Real.pi ^ 2 * (denominator ε x) ^ 3) := by
  have hGradient : (fun y : E4 => fderiv ℝ (regularizedKernel ε) y (basis j)) =
      gradientComponent ε j := funext fun y => regularizedKernel_gradient ε hε y j
  rw [hGradient]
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

run_cmd recordBoundary "REGULARIZED_HESSIAN_END"

theorem newton_regularized_potential_exact_laplacian :
    ∀ ε : ℝ, 0 < ε →
      let ρ := fun x : E4 => 2 * ε ^ 2 / (Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3);
      let Φε := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2 + ε ^ 2)⁻¹;
      ContDiff ℝ ∞ Φε ∧
      ∀ x : E4,
        (∀ i : Fin 4, fderiv ℝ Φε x (basis i) = x i / (2 * Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 2)) ∧
        (∑ i : Fin 4, fderiv ℝ (fun y : E4 => fderiv ℝ Φε y (basis i)) x (basis i)) = ρ x := by
  intro ε hε ρ Φε
  refine ⟨regularizedKernel_smooth ε hε, ?_⟩
  intro x
  refine ⟨regularizedKernel_gradient ε hε x, ?_⟩
  change (∑ i : Fin 4, fderiv ℝ (fun y : E4 => fderiv ℝ (regularizedKernel ε) y (basis i))
    x (basis i)) = 2 * ε ^ 2 / (Real.pi ^ 2 * (denominator ε x) ^ 3)
  have hFactor (i : Fin 4) : (4 * x i * x i) / (2 * Real.pi ^ 2 * (denominator ε x) ^ 3) =
      (4 / (2 * Real.pi ^ 2 * (denominator ε x) ^ 3)) * (x i) ^ 2 := by ring
  have hDiagonal (i : Fin 4) :
      fderiv ℝ (fun y : E4 => fderiv ℝ (regularizedKernel ε) y (basis i)) x (basis i) =
        1 / (2 * Real.pi ^ 2 * (denominator ε x) ^ 2) -
          (4 / (2 * Real.pi ^ 2 * (denominator ε x) ^ 3)) * (x i) ^ 2 := by
    rw [regularizedKernel_hessian ε hε x i i, if_pos rfl, hFactor i]
  simp only [hDiagonal]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [denominator_ne_zero ε hε x, Real.pi_ne_zero] <;> ring

run_cmd recordBoundary "ACTUAL_REGULARIZED_LAPLACIAN_DENSITY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationTrace

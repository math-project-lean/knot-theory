import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSupportDirectionalGreen

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace MeasureTheory

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B299:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_cbc686dfe15f_B299_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B299" then
    IO.FS.withFile "B299_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def directional (u : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ u x (basis i)

private theorem directional_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (directional u i) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hu.fderiv_right (by simp))

private theorem directional_compactSupport {u : E4 → ℝ} (hu : HasCompactSupport u)
    (i : Fin 4) : HasCompactSupport (directional u i) :=
  HasCompactSupport.fderiv_apply ℝ hu (basis i)

private theorem chart_divergence_rank_one (f : E4 → ℝ) (i : Fin 4) (x : E4)
    (hf : DifferentiableAt ℝ f x) :
    (∑ k : Fin 4,
      inner ℝ (fderiv ℝ (fun y : E4 => f y • basis i) x (basis k)) (basis k)) =
      directional f i x := by
  have hOrthonormal : Orthonormal ℝ basis := EuclideanSpace.orthonormal_single
  have hBasis (k : Fin 4) :
      inner ℝ (basis i) (basis k) = (if k = i then 1 else 0) := by
    simpa only [eq_comm] using (orthonormal_iff_ite.mp hOrthonormal) i k
  simp [fderiv_smul_const hf, real_inner_smul_left, hBasis, mul_ite, directional]

run_cmd recordBoundary "ACTUAL_RANK_ONE_DIVERGENCE_END"

private theorem first_directional_green (g φ : E4 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) (hφCompact : HasCompactSupport φ)
    (i : Fin 4) :
    (∫ x : E4, g x * directional φ i x) = -(∫ x : E4, φ x * directional g i x) := by
  let f : E4 → ℝ := fun x => g x * φ x
  let W : E4 → E4 := fun x => f x • basis i
  have hf : ContDiff ℝ ∞ f := hg.mul hφ
  have hfCompact : HasCompactSupport f := hφCompact.mul_left
  have hW : ContDiff ℝ 1 W := (hf.smul_const (basis i)).of_le (by simp)
  have hWCompact : HasCompactSupport W := hfCompact.smul_right
  have hDiv :=
    S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
      W hW hWCompact
  have hLeft : Integrable (fun x : E4 => g x * directional φ i x) volume :=
    (hg.continuous.mul (directional_smooth hφ i).continuous).integrable_of_hasCompactSupport
      (directional_compactSupport hφCompact i).mul_left
  have hRight : Integrable (fun x : E4 => φ x * directional g i x) volume :=
    (hφ.continuous.mul (directional_smooth hg i).continuous).integrable_of_hasCompactSupport
      hφCompact.mul_right
  have hZero : (∫ x : E4, g x * directional φ i x + φ x * directional g i x) = 0 := by
    calc
      _ = (∫ x : E4, directional f i x) := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        have hg' : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
        have hφ' : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
        simp [directional, f, fderiv_fun_mul hg' hφ', smul_eq_mul]
      _ = (∫ x : E4, ∑ k : Fin 4, inner ℝ (fderiv ℝ W x (basis k)) (basis k)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          (chart_divergence_rank_one f i x (hf.differentiable (by simp) x)).symm
      _ = 0 := hDiv
  rw [integral_add hLeft hRight] at hZero
  linarith

run_cmd recordBoundary "ACTUAL_FIRST_DIRECTIONAL_GREEN_END"

theorem compact_test_directional_second_green :
    ∀ (g φ : E4 → ℝ), ContDiff ℝ ∞ g → ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let D := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
      ∀ i j : Fin 4,
        Integrable (fun x : E4 => g x * D (D φ j) i x) volume ∧
        Integrable (fun x : E4 => φ x * D (D g i) j x) volume ∧
        (∫ x : E4, g x * D (D φ j) i x) = (∫ x : E4, φ x * D (D g i) j x) := by
  intro g φ hg hφ hφCompact
  change ∀ i j : Fin 4,
    Integrable (fun x : E4 => g x * directional (directional φ j) i x) volume ∧
    Integrable (fun x : E4 => φ x * directional (directional g i) j x) volume ∧
    (∫ x : E4, g x * directional (directional φ j) i x) =
      (∫ x : E4, φ x * directional (directional g i) j x)
  intro i j
  have hφj := directional_smooth hφ j
  have hgi := directional_smooth hg i
  have hφjCompact := directional_compactSupport hφCompact j
  refine ⟨(hg.continuous.mul (directional_smooth hφj i).continuous).integrable_of_hasCompactSupport
      (directional_compactSupport hφjCompact i).mul_left,
    (hφ.continuous.mul (directional_smooth hgi j).continuous).integrable_of_hasCompactSupport
      hφCompact.mul_right, ?_⟩
  calc
    _ = -(∫ x : E4, directional φ j x * directional g i x) :=
      first_directional_green g (directional φ j) hg hφj hφjCompact i
    _ = -(∫ x : E4, directional g i x * directional φ j x) := by simp only [mul_comm]
    _ = _ := by
      rw [first_directional_green (directional g i) φ hgi hφ hφCompact j, neg_neg]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSupportDirectionalGreen

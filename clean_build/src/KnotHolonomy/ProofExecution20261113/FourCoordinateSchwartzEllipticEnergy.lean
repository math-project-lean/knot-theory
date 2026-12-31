import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

noncomputable section

open MeasureTheory
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff BigOperators MeasureTheory FourierTransform SchwartzMap LineDeriv

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSchwartzEllipticEnergy

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B287:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_be478d6b620f_B287_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B287" then
    IO.FS.withFile "B287_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev fourierConstant : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem fourier_postcomp {H J : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup J] [NormedSpace ℂ J] [CompleteSpace J]
    (B : H →L[ℂ] J) (f : 𝓢(E4, H)) (ξ : E4) :
    𝓕 (SchwartzMap.postcompCLM B f) ξ = B (𝓕 f ξ) := by
  change 𝓕 (fun x : E4 => B (f x)) ξ = B (𝓕 (f : E4 → H) ξ)
  have hInt : Integrable (fun x : E4 => 𝐞 (-inner ℝ x ξ) • f x) :=
    (Real.fourierIntegral_convergent_iff ξ).2 f.integrable
  simpa only [Real.fourier_eq, Circle.smul_def, map_smul] using B.integral_comp_comm hInt

private theorem fourier_derivative_coordinate {H : Type u} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (f : 𝓢(E4, H)) (i : Fin 4) (ξ : E4) :
    𝓕 (∂_{basis i} f) ξ = ξ i • (fourierConstant • 𝓕 f ξ) := by
  have hTemperate : (fun x : E4 => inner ℝ x (basis i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (basis i)).hasTemperateGrowth
  have hCoord : inner ℝ ξ (basis i) = ξ i := by
    simpa only [basis, EuclideanSpace.basisFun_apply] using EuclideanSpace.inner_basisFun_real (Fin 4) ξ i
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  change fourierConstant • (SchwartzMap.smulLeftCLM H (fun x : E4 => inner ℝ x (basis i))
    (𝓕 f) ξ) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hTemperate, hCoord]
  exact smul_comm _ _ _

run_cmd recordBoundary "TRUE_FOURIER_DERIVATIVE_AND_CONSTANT_COMPLEX_COEFFICIENT_END"

private theorem norm_sq_real_smul {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (a : ℝ) (z : H) : ‖a • z‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]

private theorem schwartz_integrable_norm_sq {H : Type u} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (f : 𝓢(E4, H)) :
    Integrable (fun x : E4 => ‖f x‖ ^ 2) := by
  have h := f.memLp 2 (volume : Measure E4)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

private theorem schwartz_symbol_estimate {H J : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    (B : Fin 4 → H →L[ℂ] J) (ellipticity : ℝ)
    (hSymbol : ∀ (ξ : E4) (v : H),
      ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 ≤
        ‖∑ i : Fin 4, ξ i • B i v‖ ^ 2)
    (f : 𝓢(E4, H)) :
    ellipticity * (∑ i : Fin 4, ∫ x : E4, ‖∂_{basis i} f x‖ ^ 2) ≤
      ∫ x : E4, ‖∑ i : Fin 4, B i (∂_{basis i} f x)‖ ^ 2 := by
  let d (i : Fin 4) : 𝓢(E4, H) := ∂_{basis i} f
  let P : 𝓢(E4, J) := ∑ i : Fin 4, SchwartzMap.postcompCLM (B i) (d i)
  let w (ξ : E4) : H := fourierConstant • 𝓕 f ξ
  have hd (i : Fin 4) (ξ : E4) : 𝓕 (d i) ξ = ξ i • w ξ :=
    fourier_derivative_coordinate f i ξ
  have hP (ξ : E4) : 𝓕 P ξ = ∑ i : Fin 4, ξ i • B i (w ξ) := by
    simp only [P, FourierTransform.fourier_sum, _root_.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [fourier_postcomp, hd]
    exact LinearMapClass.map_smul_of_tower (B i) (ξ i) (w ξ)
  have hFreq (ξ : E4) :
      ellipticity * (∑ i : Fin 4, ‖𝓕 (d i) ξ‖ ^ 2) ≤ ‖𝓕 P ξ‖ ^ 2 := by
    rw [hP]
    calc
      ellipticity * (∑ i : Fin 4, ‖𝓕 (d i) ξ‖ ^ 2) =
          ellipticity * (∑ i : Fin 4, (ξ i) ^ 2 * ‖w ξ‖ ^ 2) := by
        simp only [hd, norm_sq_real_smul]
      _ = ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖w ξ‖ ^ 2 := by
        rw [mul_assoc, Finset.sum_mul]
      _ ≤ _ := hSymbol ξ (w ξ)
  have hInt (i : Fin 4) : Integrable (fun x : E4 => ‖𝓕 (d i) x‖ ^ 2) :=
    schwartz_integrable_norm_sq (𝓕 (d i))
  have hIntSum : Integrable (fun x : E4 => ∑ i : Fin 4, ‖𝓕 (d i) x‖ ^ 2) :=
    integrable_finsetSum Finset.univ (fun i _ => hInt i)
  have hBound := integral_mono (hIntSum.const_mul ellipticity) (schwartz_integrable_norm_sq (𝓕 P)) hFreq
  have hIntegralSum :
      (∫ x : E4, ellipticity * ∑ i : Fin 4, ‖𝓕 (d i) x‖ ^ 2) =
        ellipticity * (∑ i : Fin 4, ∫ x : E4, ‖𝓕 (d i) x‖ ^ 2) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hInt i)]
  have hPhysical : (P : E4 → J) = fun x : E4 => ∑ i : Fin 4, B i (d i x) := by
    funext x
    simp only [P, _root_.sum_apply, SchwartzMap.postcompCLM_apply]
  rw [hIntegralSum, SchwartzMap.integral_norm_sq_fourier P] at hBound
  simpa only [SchwartzMap.integral_norm_sq_fourier, hPhysical, d] using hBound

run_cmd recordBoundary "PLANCHEREL_TRUE_LEBESGUE_INTEGRAL_AND_SYMBOL_ESTIMATE_END"

theorem constant_symbol_integrated_elliptic_energy :
  ∀ (H J : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
      (B : Fin 4 → H →L[ℂ] J) (ellipticity : ℝ), 0 ≤ ellipticity →
    (∀ (ξ : E4) (v : H),
      ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 ≤
        ‖∑ i : Fin 4, ξ i • B i v‖ ^ 2) →
    ∀ f : E4 → H, HasCompactSupport f → ContDiff ℝ ∞ f →
      ellipticity * (∑ i : Fin 4, ∫ x : E4, ‖fderiv ℝ f x (basis i)‖ ^ 2) ≤
        ∫ x : E4, ‖∑ i : Fin 4, B i (fderiv ℝ f x (basis i))‖ ^ 2 := by
  intro H J _ _ _ _ _ _ B ellipticity _hellipticity hSymbol f hCompact hSmooth
  let F : 𝓢(E4, H) := hCompact.toSchwartzMap hSmooth
  have hLine (i : Fin 4) (x : E4) : ∂_{basis i} F x = fderiv ℝ f x (basis i) :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv (basis i) F x
  simpa only [hLine] using schwartz_symbol_estimate B ellipticity hSymbol F

run_cmd recordBoundary "ACTUAL_COMPACT_SMOOTH_FRECHET_DERIVATIVE_ENERGY_END"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSchwartzEllipticEnergy

run_cmd IO.eprintln "B287:SOURCE_EOF:NOT_PASS"

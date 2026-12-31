import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactDivCurlEnergy

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace MeasureTheory

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B313:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d31f1f29b9af_B313_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B313" then
    IO.FS.withFile "B313_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def directional (f : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis i)

private theorem directional_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (directional f i) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem directional_compactSupport {f : E4 → ℝ} (hf : HasCompactSupport f)
    (i : Fin 4) : HasCompactSupport (directional f i) :=
  HasCompactSupport.fderiv_apply ℝ hf (basis i)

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

run_cmd recordBoundary "ACTUAL_B215_FIRST_DIRECTIONAL_GREEN_END"

private theorem directional_second_symmetric (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (i j : Fin 4) (x : E4) :
    directional (directional f i) j x = directional (directional f j) i x := by
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hEval (k l : Fin 4) :
      directional (directional f k) l x =
        fderiv ℝ (fderiv ℝ f) x (basis l) (basis k) := by
    let eval := ContinuousLinearMap.apply ℝ ℝ (basis k)
    have hOuter : HasFDerivAt eval eval (fderiv ℝ f x) := eval.hasFDerivAt
    have hChain := hOuter.comp x (hD x).hasFDerivAt
    exact congrArg (fun L : E4 →L[ℝ] ℝ => L (basis l)) hChain.fderiv
  have hSymm : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hEval i j, hEval j i]
  exact hSymm.eq (basis j) (basis i)

private theorem cross_integrals (v : Fin 4 → E4 → ℝ)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hc : ∀ i, HasCompactSupport (v i)) (i j : Fin 4) :
    (∫ x : E4, directional (v i) j x * directional (v j) i x) =
      ∫ x : E4, directional (v i) i x * directional (v j) j x := by
  calc
    _ = (∫ x : E4, directional (v j) i x * directional (v i) j x) := by
      simp only [mul_comm]
    _ = -(∫ x : E4, v i x * directional (directional (v j) i) j x) :=
      first_directional_green (directional (v j) i) (v i)
        (directional_smooth (hv j) i) (hv i) (hc i) j
    _ = -(∫ x : E4, v i x * directional (directional (v j) j) i x) := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        congrArg (v i x * ·) (directional_second_symmetric (v j) (hv j) i j x)
    _ = (∫ x : E4, directional (v j) j x * directional (v i) i x) :=
      (first_directional_green (directional (v j) j) (v i)
        (directional_smooth (hv j) j) (hv i) (hc i) i).symm
    _ = _ := by simp only [mul_comm]

run_cmd recordBoundary "MIXED_SECOND_DERIVATIVE_AND_CROSS_INTEGRALS_END"

private theorem square_integrable {f : E4 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) volume := by
  have hProduct : Integrable (fun x : E4 => f x * f x) (volume : Measure E4) :=
    (hf.mul hf).integrable_of_hasCompactSupport hc.mul_right
  simpa only [pow_two] using hProduct

private theorem double_sum_integrable (F : Fin 4 → Fin 4 → E4 → ℝ)
    (hF : ∀ i j, Integrable (F i j) volume) :
    Integrable (fun x => ∑ i : Fin 4, ∑ j : Fin 4, F i j x) volume :=
  integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hF i j))

private theorem integral_double_sum (F : Fin 4 → Fin 4 → E4 → ℝ)
    (hF : ∀ i j, Integrable (F i j) volume) :
    (∫ x : E4, ∑ i : Fin 4, ∑ j : Fin 4, F i j x) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, F i j x := by
  calc
    _ = ∑ i : Fin 4, ∫ x : E4, ∑ j : Fin 4, F i j x :=
      integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ (fun j _ => hF i j))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hF i j)

private theorem finite_curl_square_identity (A : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) =
      (∑ i : Fin 4, ∑ j : Fin 4, A i j * A j i) +
        (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, (A i j - A j i) ^ 2 := by
  have hSwap : (∑ i : Fin 4, ∑ j : Fin 4, A j i ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2 := Finset.sum_comm
  have hExpand :
      (∑ i : Fin 4, ∑ j : Fin 4, (A i j - A j i) ^ 2) =
        (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) +
          (∑ i : Fin 4, ∑ j : Fin 4, A j i ^ 2) -
            2 * (∑ i : Fin 4, ∑ j : Fin 4, A i j * A j i) := by
    calc
      _ = (∑ i : Fin 4, ∑ j : Fin 4, (A i j ^ 2 + A j i ^ 2 - 2 * (A i j * A j i))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hExpand, hSwap]
  ring

run_cmd recordBoundary "FINITE_ENERGY_ALGEBRA_END"

theorem original_compact_vector_div_curl_energy :
    ∀ v : Fin 4 → E4 → ℝ,
      (∀ i : Fin 4, ContDiff ℝ ∞ (v i)) → (∀ i : Fin 4, HasCompactSupport (v i)) →
      let D := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (basis i);
      let J := fun x : E4 => ∑ i : Fin 4, ∑ j : Fin 4, (D (v i) j x) ^ 2;
      let H := fun x : E4 => (∑ i : Fin 4, D (v i) i x) ^ 2;
      let K := fun x : E4 => ∑ i : Fin 4, ∑ j : Fin 4, (D (v i) j x - D (v j) i x) ^ 2;
      Integrable J volume ∧ Integrable H volume ∧ Integrable K volume ∧
        (∫ x : E4, J x) = (∫ x : E4, H x) + (1 / 2 : ℝ) * ∫ x : E4, K x := by
  intro v hv hc
  let A (i j : Fin 4) := directional (v i) j
  let J (x : E4) := ∑ i : Fin 4, ∑ j : Fin 4, (A i j x) ^ 2
  let H (x : E4) := (∑ i : Fin 4, A i i x) ^ 2
  let K (x : E4) := ∑ i : Fin 4, ∑ j : Fin 4, (A i j x - A j i x) ^ 2
  let X (x : E4) := ∑ i : Fin 4, ∑ j : Fin 4, A i j x * A j i x
  change Integrable J volume ∧ Integrable H volume ∧ Integrable K volume ∧
    (∫ x : E4, J x) = (∫ x : E4, H x) + (1 / 2 : ℝ) * ∫ x : E4, K x
  have hContinuous (i j : Fin 4) : Continuous (A i j) := (directional_smooth (hv i) j).continuous
  have hCompact (i j : Fin 4) : HasCompactSupport (A i j) :=
    directional_compactSupport (hc i) j
  have hJ : Integrable J volume :=
    double_sum_integrable _ (fun i j => square_integrable (hContinuous i j) (hCompact i j))
  have hK : Integrable K volume :=
    double_sum_integrable _ (fun i j => square_integrable
      ((hContinuous i j).sub (hContinuous j i)) ((hCompact i j).sub (hCompact j i)))
  have hDivProd (i j : Fin 4) : Integrable (fun x : E4 => A i i x * A j j x) volume :=
    ((hContinuous i i).mul (hContinuous j j)).integrable_of_hasCompactSupport (hCompact j j).mul_left
  have hMixedProd (i j : Fin 4) : Integrable (fun x : E4 => A i j x * A j i x) volume :=
    ((hContinuous i j).mul (hContinuous j i)).integrable_of_hasCompactSupport (hCompact j i).mul_left
  have hHPoint (x : E4) : H x = ∑ i : Fin 4, ∑ j : Fin 4, A i i x * A j j x := by
    simp only [H, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hHEq : H = fun x => ∑ i : Fin 4, ∑ j : Fin 4, A i i x * A j j x := funext hHPoint
  have hH : Integrable H volume := by
    rw [hHEq]
    exact double_sum_integrable _ hDivProd
  have hX : Integrable X volume := double_sum_integrable _ hMixedProd
  have hXH : (∫ x : E4, X x) = ∫ x : E4, H x := by
    calc
      _ = (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, A i j x * A j i x) :=
        integral_double_sum _ hMixedProd
      _ = (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, A i i x * A j j x) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => cross_integrals v hv hc i j))
      _ = _ := by rw [hHEq, integral_double_sum _ hDivProd]
  refine ⟨hJ, hH, hK, ?_⟩
  calc
    _ = ∫ x : E4, X x + (1 / 2 : ℝ) * K x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => finite_curl_square_identity (fun i j => A i j x))
    _ = _ := by
      rw [integral_add hX (hK.const_mul _), integral_const_mul, hXH]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactDivCurlEnergy

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakHessiansCommuteWithTheSameWeakDirectionalDerivative

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B986:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d52495bd92b8_B986_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B986" then
    IO.FS.withFile "B986_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


private abbrev E4 := S4StereographicMetric.E4
private abbrev basis := S4StereographicMetric.basis

private def directional (f : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis i)

private def WeakDirectional (Q : Set E4) (ν : Measure E4)
    (u v : E4 → ℝ) (i : Fin 4) : Prop :=
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
    (∫ x, v x * φ x ∂ν) = -(∫ x, u x * directional φ i x ∂ν)

private theorem directional_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (directional f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem directional_second_symmetric {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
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

run_cmd recordBoundary "SUPPORTED_SMOOTH_COORDINATE_TESTS_HAVE_SYMMETRIC_SECOND_DERIVATIVES"

private theorem commute_weak_test {Q : Set E4} {ν : Measure E4}
    {u v g h : E4 → ℝ} {ℓ i : Fin 4}
    (hℓ : WeakDirectional Q ν u v ℓ)
    (hi : WeakDirectional Q ν u g i)
    (hvi : WeakDirectional Q ν v h i) :
    WeakDirectional Q ν g h ℓ := by
  intro φ hφ hComp hSupp
  have hTest (j : Fin 4) : tsupport (directional φ j) ⊆ Q :=
    (tsupport_fderiv_apply_subset ℝ (basis j)).trans hSupp
  calc
    (∫ x, h x * φ x ∂ν) = -(∫ x, v x * directional φ i x ∂ν) := hvi φ hφ hComp hSupp
    _ = -(-(∫ x, u x * directional (directional φ i) ℓ x ∂ν)) :=
      congrArg Neg.neg (hℓ (directional φ i) (directional_smooth hφ i)
        (hComp.fderiv_apply ℝ (basis i)) (hTest i))
    _ = -(-(∫ x, u x * directional (directional φ ℓ) i x ∂ν)) := by
      apply congrArg (fun integral : ℝ => -(-integral))
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        congrArg (u x * ·) (directional_second_symmetric hφ i ℓ x)
    _ = -(∫ x, g x * directional φ ℓ x ∂ν) :=
      congrArg Neg.neg (hi (directional φ ℓ) (directional_smooth hφ ℓ)
        (hComp.fderiv_apply ℝ (basis ℓ)) (hTest ℓ)).symm

run_cmd recordBoundary "SAME_WEAK_TEST_COMMUTATION"

set_option linter.unusedTactic false in
theorem the_same_weak_directional_derivative_commutes_with_first_and_second_weak_jets :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  ∀ r : ℝ, 0 < r →
    let Q := Metric.ball (0 : E4) r;
    let ν := (volume : Measure E4).restrict Q;
    let JetL2 := Lp ℝ 2 ν;
    let WD := fun (u v : E4 → ℝ) (i : Fin 4) =>
      ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x : E4, v x * φ x ∂ν) = -(∫ x : E4, u x * d φ i x ∂ν);
    ∀ (u v : JetL2) (g g' : Fin 4 → JetL2) (H H' : Fin 4 → Fin 4 → JetL2) (ℓ : Fin 4),
      WD u v ℓ →
      (∀ j : Fin 4, WD u (g j) j ∧ WD v (g' j) j) →
      (∀ i j : Fin 4, WD (g j) (H i j) i ∧ WD (g' j) (H' i j) i) →
      (∀ j : Fin 4, WD (g j) (g' j) ℓ) ∧
      ∀ i j : Fin 4, WD (H i j) (H' i j) ℓ := by
  intro E4 b d r _hr Q ν JetL2 WD u v g g' H H' ℓ hℓ hFirst hSecond
  have hGradient (j : Fin 4) : WD (g j) (g' j) ℓ :=
    commute_weak_test (Q := Q) (ν := ν) hℓ (hFirst j).1 (hFirst j).2
  exact ⟨hGradient, fun i j =>
    commute_weak_test (Q := Q) (ν := ν) (hGradient j) (hSecond i j).1 (hSecond i j).2⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakHessiansCommuteWithTheSameWeakDirectionalDerivative

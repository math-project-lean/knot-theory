import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 750000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSupportGreenIdentity

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open scoped BigOperators
open scoped ContDiff
open scoped MeasureTheory
open scoped InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B292:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2b54d8149de5_B292_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B292" then
    IO.FS.withFile "B292_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev coordinateDerivative (u : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ u x (basis i)

private abbrev laplace (u : E4 → ℝ) (x : E4) : ℝ :=
  ∑ i : Fin 4, coordinateDerivative (coordinateDerivative u i) i x

private def greenCoefficient (g φ : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  g x * coordinateDerivative φ i x - φ x * coordinateDerivative g i x

private def greenField (g φ : E4 → ℝ) (x : E4) : E4 :=
  ∑ i : Fin 4, greenCoefficient g φ i x • basis i

private theorem partial_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (coordinateDerivative u i) := by
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact hDerivative.clm_apply contDiff_const

private theorem laplace_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (laplace u) :=
  ContDiff.sum fun i _ => partial_smooth (partial_smooth hu i) i

private theorem greenField_smooth {g φ : E4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (greenField g φ) := by
  apply ContDiff.sum
  intro i _
  exact ((hg.mul (partial_smooth hφ i)).sub (hφ.mul (partial_smooth hg i))).smul_const (basis i)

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

private theorem greenField_compactSupport (g : E4 → ℝ) {φ : E4 → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (greenField g φ) := by
  apply hφ.mono'
  intro x hx
  by_contra hout
  have hne : greenField g φ x ≠ 0 := hx
  apply hne
  have hZero : φ x = 0 := image_eq_zero_of_notMem_tsupport hout
  have hDerivative : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hout
  simp [greenField, greenCoefficient, coordinateDerivative, hZero, hDerivative]

run_cmd recordBoundary "TRUE_COMPACT_SUPPORT_AND_SMOOTHNESS_END"

private abbrev coordinate (i : Fin 4) : E4 →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i

private theorem coordinate_basis (i j : Fin 4) :
    coordinate i (basis j) = (if j = i then 1 else 0) := by
  change (basis j) i = (if j = i then 1 else 0)
  by_cases hji : j = i
  · subst i
    simp [basis, EuclideanSpace.single]
  · simp [basis, EuclideanSpace.single, hji, Ne.symm hji]

private theorem coordinate_greenField (g φ : E4 → ℝ) (i : Fin 4) (x : E4) :
    coordinate i (greenField g φ x) = greenCoefficient g φ i x := by
  unfold greenField
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, coordinate_basis, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, coordinate_basis, if_neg hj, smul_zero]
  · simp

private theorem partial_greenCoefficient {g φ : E4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) (x : E4) :
    coordinateDerivative (greenCoefficient g φ i) i x =
      g x * coordinateDerivative (coordinateDerivative φ i) i x - φ x * coordinateDerivative (coordinateDerivative g i) i x := by
  have hG := (hg.differentiable (by simp) x).hasFDerivAt
  have hPhi := (hφ.differentiable (by simp) x).hasFDerivAt
  have hDg := ((partial_smooth hg i).differentiable (by simp) x).hasFDerivAt
  have hDφ := ((partial_smooth hφ i).differentiable (by simp) x).hasFDerivAt
  have h := (hG.mul hDφ).sub (hPhi.mul hDg)
  change HasFDerivAt (greenCoefficient g φ i) _ x at h
  change fderiv ℝ (greenCoefficient g φ i) x (basis i) = _
  rw [h.fderiv]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, coordinateDerivative]
  ring

private theorem greenField_divergence {g φ : E4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) (x : E4) :
    (∑ i : Fin 4, inner ℝ (fderiv ℝ (greenField g φ) x (basis i)) (basis i)) =
      g x * laplace φ x - φ x * laplace g x := by
  unfold laplace
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hField := ((greenField_smooth hg hφ).differentiable (by simp) x).hasFDerivAt
  have hProjection := (coordinate i).hasFDerivAt.comp x hField
  have hReadout : (coordinate i) ∘ greenField g φ = greenCoefficient g φ i :=
    funext (coordinate_greenField g φ i)
  rw [hReadout] at hProjection
  calc
    _ = coordinate i (fderiv ℝ (greenField g φ) x (basis i)) := by
      change inner ℝ (fderiv ℝ (greenField g φ) x (basis i)) (basis i) =
        (fderiv ℝ (greenField g φ) x (basis i)) i
      rw [basis, EuclideanSpace.inner_single_right]
      simp
    _ = coordinateDerivative (greenCoefficient g φ i) i x := by
      exact congrArg (fun D : E4 →L[ℝ] ℝ => D (basis i)) hProjection.fderiv.symm
    _ = _ := partial_greenCoefficient hg hφ i x

run_cmd recordBoundary "ORIGINAL_FLUX_TRACE_AND_MIXED_CANCELLATION_END"

theorem compact_test_green_identity :
    ∀ (g φ : E4 → ℝ), ContDiff ℝ ∞ g → ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let Δ := fun (u : E4 → ℝ) (x : E4) =>
        ∑ i : Fin 4, fderiv ℝ (fun y : E4 => fderiv ℝ u y (basis i)) x (basis i);
      Integrable (fun x : E4 => g x * Δ φ x) volume ∧
      Integrable (fun x : E4 => φ x * Δ g x) volume ∧
      (∫ x : E4, g x * Δ φ x) = (∫ x : E4, φ x * Δ g x) := by
  intro g φ hg hφ hSupport Δ
  have hLeft : Integrable (fun x : E4 => g x * Δ φ x) volume :=
    (hg.continuous.mul (laplace_smooth hφ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := g) (laplace_compactSupport hSupport))
  have hRight : Integrable (fun x : E4 => φ x * Δ g x) volume :=
    (hφ.continuous.mul (laplace_smooth hg).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f' := laplace g) hSupport)
  have hDiv := S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
    (greenField g φ) ((greenField_smooth hg hφ).of_le (by simp)) (greenField_compactSupport g hSupport)
  have hDiff : (∫ x : E4, g x * Δ φ x - φ x * Δ g x) = 0 := by
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans hDiv
    exact (greenField_divergence hg hφ x).symm
  rw [integral_sub hLeft hRight] at hDiff
  exact ⟨hLeft, hRight, sub_eq_zero.mp hDiff⟩

run_cmd recordBoundary "ACTUAL_EUCLIDEAN_GREEN_IDENTITY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSupportGreenIdentity

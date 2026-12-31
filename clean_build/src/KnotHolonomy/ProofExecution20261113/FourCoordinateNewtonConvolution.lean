import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialLimit
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonDistribution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped BigOperators
open scoped ContDiff
open scoped MeasureTheory
open scoped Convolution

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B307:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_52c0ac0761d0_B307_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B307" then
    IO.FS.withFile "B307_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev newton (x : E4) : ℝ := -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹

private abbrev coordinateDerivative (u : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ u x (basis i)

private abbrev volume4 : Measure E4 := volume

private abbrev multiplication : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.mul ℝ ℝ

private abbrev potential (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ y : E4, newton y * f (x - y) ∂volume4

private theorem potential_eq_convolution (f : E4 → ℝ) :
    potential f = newton ⋆[multiplication, volume4] f := rfl

private theorem newton_locallyIntegrable : LocallyIntegrable newton volume4 := by
  apply locallyIntegrable_iff.2
  intro K hK
  obtain ⟨R, hPositive, hSub⟩ := hK.isBounded.subset_ball_lt (0 : ℝ) (0 : E4)
  have hBall : IntegrableOn newton (Metric.ball (0 : E4) R) volume4 :=
    FourCoordinateNewtonPotentialLimit.newton_potential_local_integrability_and_test_limit.1 R
  exact hBall.mono_set hSub

private theorem potential_integrable {f : E4 → ℝ} (hf : Continuous f) (hSupport : HasCompactSupport f)
    (x : E4) : Integrable (fun y : E4 => newton y * f (x - y)) volume4 :=
  hSupport.convolutionExists_right multiplication newton_locallyIntegrable hf x

private theorem potential_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hSupport : HasCompactSupport f) :
    ContDiff ℝ ∞ (potential f) := by
  rw [potential_eq_convolution]
  exact hSupport.contDiff_convolution_right multiplication newton_locallyIntegrable hf

private theorem coordinateDerivative_smooth {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 4) :
    ContDiff ℝ ∞ (coordinateDerivative g i) := by
  have hDeriv : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact hDeriv.clm_apply contDiff_const

private theorem coordinateDerivative_compact {g : E4 → ℝ} (hg : HasCompactSupport g) (i : Fin 4) :
    HasCompactSupport (coordinateDerivative g i) :=
  HasCompactSupport.fderiv_apply ℝ hg (basis i)

private theorem potential_derivative {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hSupport : HasCompactSupport f) (x : E4) (i : Fin 4) :
    coordinateDerivative (potential f) i x = potential (coordinateDerivative f i) x := by
  have hOne : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hDifferential := (hSupport.hasFDerivAt_convolution_right multiplication
    newton_locallyIntegrable hOne x).fderiv
  change fderiv ℝ (potential f) x (basis i) = _
  rw [potential_eq_convolution, hDifferential,
    convolution_precompR_apply multiplication newton_locallyIntegrable (hSupport.fderiv ℝ)
      (hOne.continuous_fderiv one_ne_zero) x (basis i)]
  rfl

run_cmd recordBoundary "ACTUAL_BOCHNER_CONVOLUTION_AND_FIRST_DERIVATIVE_END"

private theorem potential_mixed {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hSupport : HasCompactSupport f) (x : E4) (i j : Fin 4) :
    coordinateDerivative (coordinateDerivative (potential f) j) i x =
      potential (coordinateDerivative (coordinateDerivative f j) i) x := by
  have hFirst : coordinateDerivative (potential f) j = potential (coordinateDerivative f j) :=
    funext fun y => potential_derivative hf hSupport y j
  rw [hFirst]
  exact potential_derivative (coordinateDerivative_smooth hf j)
    (coordinateDerivative_compact hSupport j) x i

private abbrev reflectedTest (f : E4 → ℝ) (x y : E4) : ℝ := f (x - y)

private theorem reflectedTest_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (x : E4) :
    ContDiff ℝ ∞ (reflectedTest f x) :=
  hf.comp ((contDiff_const (c := x)).sub contDiff_id)

private theorem reflectedTest_compact {f : E4 → ℝ} (hSupport : HasCompactSupport f) (x : E4) :
    HasCompactSupport (reflectedTest f x) :=
  hSupport.comp_homeomorph (Homeomorph.subLeft x)

private theorem reflectedTest_derivative {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (x y : E4) (i : Fin 4) :
    coordinateDerivative (reflectedTest f x) i y = -coordinateDerivative f i (x - y) := by
  have hArg : HasFDerivAt (fun z : E4 => x - z) (-(ContinuousLinearMap.id ℝ E4)) y :=
    (hasFDerivAt_id y).const_sub x
  have hChain := ((hf.differentiable (by simp) (x - y)).hasFDerivAt).comp y hArg
  change HasFDerivAt (reflectedTest f x) _ y at hChain
  change fderiv ℝ (reflectedTest f x) y (basis i) = -fderiv ℝ f (x - y) (basis i)
  rw [hChain.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]

private theorem reflectedTest_mixed {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (x y : E4) (i j : Fin 4) :
    coordinateDerivative (coordinateDerivative (reflectedTest f x) j) i y =
      coordinateDerivative (coordinateDerivative f j) i (x - y) := by
  have hFirst : coordinateDerivative (reflectedTest f x) j =
      (fun z : E4 => -reflectedTest (coordinateDerivative f j) x z) :=
    funext fun z => reflectedTest_derivative hf x z j
  rw [hFirst]
  change fderiv ℝ (fun z : E4 => -reflectedTest (coordinateDerivative f j) x z) y (basis i) = _
  rw [fderiv_fun_neg, neg_apply]
  change -coordinateDerivative (reflectedTest (coordinateDerivative f j) x) i y = _
  rw [reflectedTest_derivative (coordinateDerivative_smooth hf j) x y i, neg_neg]

run_cmd recordBoundary "TRUE_AFFINE_TEST_AND_REFLECTED_MIXED_DERIVATIVE_END"

private theorem potential_laplacian {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hSupport : HasCompactSupport f) (x : E4) :
    (∑ i : Fin 4, coordinateDerivative (coordinateDerivative (potential f) i) i x) = f x := by
  let ψ := reflectedTest f x
  have hFund := (FourCoordinateNewtonDistribution.original_newton_potential_is_fundamental_solution
    ψ (reflectedTest_smooth hf x) (reflectedTest_compact hSupport x)).2
  have hIntegrable (i : Fin 4) : Integrable (fun y : E4 =>
      newton y * coordinateDerivative (coordinateDerivative f i) i (x - y)) volume4 :=
    potential_integrable
      (coordinateDerivative_smooth (coordinateDerivative_smooth hf i) i).continuous
      (coordinateDerivative_compact (coordinateDerivative_compact hSupport i) i) x
  calc
    _ = ∑ i : Fin 4, ∫ y : E4, newton y * coordinateDerivative (coordinateDerivative f i) i (x - y) :=
      Finset.sum_congr rfl fun i _ => potential_mixed hf hSupport x i i
    _ = ∫ y : E4, ∑ i : Fin 4, newton y * coordinateDerivative (coordinateDerivative f i) i (x - y) :=
      (integral_finsetSum Finset.univ (fun i _ => hIntegrable i)).symm
    _ = ∫ y : E4, newton y * (∑ i : Fin 4, coordinateDerivative (coordinateDerivative ψ i) i y) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      change (∑ i : Fin 4, newton y * coordinateDerivative (coordinateDerivative f i) i (x - y)) =
        newton y * ∑ i : Fin 4, coordinateDerivative (coordinateDerivative ψ i) i y
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun a : ℝ => newton y * a) (reflectedTest_mixed hf x y i i).symm
    _ = ψ 0 := hFund
    _ = f x := by simp [ψ, reflectedTest]

theorem actual_newton_convolution_smooth_and_solves_laplacian :
    ∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ w x (basis i);
      let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y);
      ContDiff ℝ ∞ u ∧
      ∀ x : E4,
        Integrable (fun y : E4 => Φ y * f (x - y)) volume ∧
        (∀ i : Fin 4,
          Integrable (fun y : E4 => Φ y * D f i (x - y)) volume ∧
          D u i x = ∫ y : E4, Φ y * D f i (x - y)) ∧
        (∀ i j : Fin 4,
          Integrable (fun y : E4 => Φ y * D (D f j) i (x - y)) volume ∧
          D (D u j) i x = ∫ y : E4, Φ y * D (D f j) i (x - y)) ∧
        (∑ i : Fin 4, D (D u i) i x) = f x := by
  intro f hf hSupport Φ D u
  refine ⟨potential_smooth hf hSupport, fun x => ?_⟩
  refine ⟨potential_integrable hf.continuous hSupport x, ?_, ?_, potential_laplacian hf hSupport x⟩
  · intro i
    exact ⟨potential_integrable (coordinateDerivative_smooth hf i).continuous
      (coordinateDerivative_compact hSupport i) x, potential_derivative hf hSupport x i⟩
  · intro i j
    exact ⟨potential_integrable (coordinateDerivative_smooth (coordinateDerivative_smooth hf j) i).continuous
      (coordinateDerivative_compact (coordinateDerivative_compact hSupport j) i) x,
      potential_mixed hf hSupport x i j⟩

run_cmd recordBoundary "ACTUAL_NEWTON_CONVOLUTION_SOLVES_ORIGINAL_LAPLACIAN_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution

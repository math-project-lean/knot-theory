import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizedKernelCancellation

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped BigOperators MeasureTheory

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B302:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6be323a7bda4_B302_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B302" then
    IO.FS.withFile "B302_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev centeredBall (R : ℝ) : Set E4 := Metric.ball (0 : E4) R

private def kernel (ε : ℝ) (i j : Fin 4) (x : E4) : ℝ :=
  ((if i = j then ‖x‖ ^ 2 else 0) - 4 * x i * x j) /
    (2 * Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3)

private theorem kernel_continuous (ε : ℝ) (hε : 0 < ε) (i j : Fin 4) :
    Continuous (kernel ε i j) := by
  have hNormSq : Continuous (fun x : E4 => ‖x‖ ^ 2) := continuous_norm.pow 2
  have hFirst : Continuous (fun x : E4 => if i = j then ‖x‖ ^ 2 else 0) := by
    by_cases hij : i = j
    · simpa only [hij, ite_true] using hNormSq
    · simpa only [hij, ite_false] using
        (continuous_const : Continuous (fun _ : E4 => (0 : ℝ)))
  have hi : Continuous (fun x : E4 => x i) := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  have hj : Continuous (fun x : E4 => x j) := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j
  unfold kernel
  apply (hFirst.sub ((continuous_const.mul hi).mul hj)).div
    (continuous_const.mul ((hNormSq.add continuous_const).pow 3))
  intro x
  have hPos : 0 < ‖x‖ ^ 2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (pow_pos hε _)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))
    (pow_ne_zero 3 hPos.ne')

private theorem kernel_integrableOn (ε R : ℝ) (hε : 0 < ε) (i j : Fin 4) :
    IntegrableOn (kernel ε i j) (centeredBall R) volume :=
  ((kernel_continuous ε hε i j).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : E4) R)).mono_set Metric.ball_subset_closedBall

run_cmd recordBoundary "REGULARIZED_KERNEL_INTEGRABLE_ON_ORIGINAL_BALL_END"

private theorem ball_integral_comp (R : ℝ) (e : E4 ≃ₗᵢ[ℝ] E4) (f : E4 → ℝ) :
    (∫ x : E4 in centeredBall R, f (e x)) = ∫ x : E4 in centeredBall R, f x := by
  have hPreimage : e ⁻¹' centeredBall R = centeredBall R := by
    ext x
    change e x ∈ centeredBall R ↔ x ∈ centeredBall R
    simp only [centeredBall, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hPreserving : MeasurePreserving e (volume : Measure E4) volume := e.measurePreserving
  have hIntegral := hPreserving.setIntegral_preimage_emb
    e.toMeasurableEquiv.measurableEmbedding f (centeredBall R)
  rwa [hPreimage] at hIntegral

private def flipCoordinate (i : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun k : Fin 4 => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem flip_coordinate (i k : Fin 4) (x : E4) :
    flipCoordinate i x k = if k = i then -x k else x k := by
  change (if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    (x k) = _
  by_cases h : k = i <;> simp [h]

private theorem kernel_flip (ε : ℝ) (i j : Fin 4) (hij : i ≠ j) (x : E4) :
    kernel ε i j (flipCoordinate i x) = -kernel ε i j x := by
  simp [kernel, hij, hij.symm, flip_coordinate, (flipCoordinate i).norm_map,
    mul_neg, neg_mul, neg_div]

private theorem off_diagonal_integral (ε R : ℝ) (i j : Fin 4) (hij : i ≠ j) :
    (∫ x : E4 in centeredBall R, kernel ε i j x) = 0 := by
  have hNeg : -(∫ x : E4 in centeredBall R, kernel ε i j x) =
      (∫ x : E4 in centeredBall R, kernel ε i j x) := by
    calc
      _ = (∫ x : E4 in centeredBall R, -kernel ε i j x) := (integral_neg _).symm
      _ = (∫ x : E4 in centeredBall R, kernel ε i j (flipCoordinate i x)) :=
        setIntegral_congr_fun measurableSet_ball (fun x _ => (kernel_flip ε i j hij x).symm)
      _ = _ := ball_integral_comp R (flipCoordinate i) (kernel ε i j)
  linarith

run_cmd recordBoundary "REGULARIZED_OFF_DIAGONAL_SIGN_CANCELLATION_END"

private def exchangeCoordinates (i j : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private theorem exchanged_coordinate (i j : Fin 4) (x : E4) :
    exchangeCoordinates i j x i = x j := by
  change x ((Equiv.swap i j).symm i) = x j
  rw [Equiv.symm_swap, Equiv.swap_apply_left]

private theorem kernel_exchange_diagonal (ε : ℝ) (i j : Fin 4) (x : E4) :
    kernel ε i i (exchangeCoordinates i j x) = kernel ε j j x := by
  simp only [kernel, (exchangeCoordinates i j).norm_map, exchanged_coordinate]

private theorem diagonal_integral_eq (ε R : ℝ) (i j : Fin 4) :
    (∫ x : E4 in centeredBall R, kernel ε i i x) =
      ∫ x : E4 in centeredBall R, kernel ε j j x := by
  calc
    _ = (∫ x : E4 in centeredBall R, kernel ε i i (exchangeCoordinates i j x)) :=
      (ball_integral_comp R (exchangeCoordinates i j) (kernel ε i i)).symm
    _ = _ := setIntegral_congr_fun measurableSet_ball
      (fun x _ => kernel_exchange_diagonal ε i j x)

private theorem exact_kernel_trace (ε : ℝ) (x : E4) :
    (∑ i : Fin 4, kernel ε i i x) = 0 := by
  have hNumerator (i : Fin 4) : 4 * x i * x i = 4 * (x i) ^ 2 := by ring
  have hNormSum : (∑ _ : Fin 4, ‖x‖ ^ 2) = 4 * ‖x‖ ^ 2 := by simp [nsmul_eq_mul]
  calc
    (∑ i : Fin 4, kernel ε i i x) =
        ((∑ _ : Fin 4, ‖x‖ ^ 2) - ∑ i : Fin 4, 4 * (x i) ^ 2) /
          (2 * Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3) := by
      simp only [kernel, ite_true, hNumerator, ← Finset.sum_div, Finset.sum_sub_distrib]
    _ = 0 := by
      rw [hNormSum, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq x, sub_self, zero_div]

private theorem diagonal_integral_zero (ε R : ℝ) (hε : 0 < ε) (i : Fin 4) :
    (∫ x : E4 in centeredBall R, kernel ε i i x) = 0 := by
  have hTraceIntegral : (∑ k : Fin 4, ∫ x : E4 in centeredBall R, kernel ε k k x) = 0 := by
    calc
      _ = (∫ x : E4 in centeredBall R, ∑ k : Fin 4, kernel ε k k x) :=
        (integral_finsetSum Finset.univ (fun k _ => kernel_integrableOn ε R hε k k)).symm
      _ = (∫ _ : E4 in centeredBall R, (0 : ℝ)) :=
        setIntegral_congr_fun measurableSet_ball (fun x _ => exact_kernel_trace ε x)
      _ = 0 := by simp
  have hSame : (∑ k : Fin 4, ∫ x : E4 in centeredBall R, kernel ε k k x) =
      ∑ _ : Fin 4, ∫ x : E4 in centeredBall R, kernel ε i i x :=
    Finset.sum_congr rfl (fun k _ => diagonal_integral_eq ε R k i)
  rw [hSame] at hTraceIntegral
  have hFour : (4 : ℝ) * (∫ x : E4 in centeredBall R, kernel ε i i x) = 0 := by
    simpa [nsmul_eq_mul] using hTraceIntegral
  exact (mul_eq_zero.mp hFour).resolve_left (by norm_num)

run_cmd recordBoundary "REGULARIZED_DIAGONAL_SWAP_AND_TRACE_END"

theorem newton_regularized_canceling_kernel_integral_ball :
    ∀ (ε R : ℝ), 0 < ε → 0 < R →
      let L := fun (i j : Fin 4) (x : E4) =>
        ((if i = j then ‖x‖ ^ 2 else 0) - 4 * x i * x j) /
          (2 * Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3);
      ∀ i j : Fin 4,
        IntegrableOn (L i j) (Metric.ball (0 : E4) R) volume ∧
        (∫ x : E4 in Metric.ball (0 : E4) R, L i j x) = 0 := by
  intro ε R hε _
  change ∀ i j : Fin 4, IntegrableOn (kernel ε i j) (centeredBall R) volume ∧
    (∫ x : E4 in centeredBall R, kernel ε i j x) = 0
  intro i j
  refine ⟨kernel_integrableOn ε R hε i j, ?_⟩
  by_cases hij : i = j
  · subst j
    exact diagonal_integral_zero ε R hε i
  · exact off_diagonal_integral ε R i j hij

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizedKernelCancellation

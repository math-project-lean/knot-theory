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

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianAnnulusCancellation

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped BigOperators MeasureTheory

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B297:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_19d8823594c1_B297_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B297" then
    IO.FS.withFile "B297_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def annulus (r R : ℝ) : Set E4 := {x : E4 | r < ‖x‖ ∧ ‖x‖ < R}

private def kernel (i j : Fin 4) (x : E4) : ℝ :=
  (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
    (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3)

private theorem annulus_measurable (r R : ℝ) : MeasurableSet (annulus r R) :=
  (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

private theorem kernel_integrableOn (r R : ℝ) (hr : 0 < r) (i j : Fin 4) :
    IntegrableOn (kernel i j) (annulus r R) volume := by
  let shell : Set E4 := {x : E4 | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hClosed : IsClosed shell :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hCompact : IsCompact shell := by
    apply (isCompact_closedBall (0 : E4) R).of_isClosed_subset hClosed
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hNormSq : Continuous (fun x : E4 => ‖x‖ ^ 2) := continuous_norm.pow 2
  have hDen (m : ℕ) (x : E4) (hx : x ∈ shell) :
      2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ m ≠ 0 := by
    have hxPos : 0 < ‖x‖ := hr.trans_le hx.1
    positivity
  have hCont : ContinuousOn (kernel i j) shell := by
    unfold kernel
    apply ContinuousOn.sub
    · exact continuous_const.continuousOn.div
        (continuous_const.mul (hNormSq.pow 2)).continuousOn (hDen 2)
    · have hi : Continuous (fun x : E4 => x i) := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
      have hj : Continuous (fun x : E4 => x j) := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j
      exact ((continuous_const.mul hi).mul hj).continuousOn.div
        (continuous_const.mul (hNormSq.pow 3)).continuousOn (hDen 3)
  refine (hCont.integrableOn_compact hCompact).mono_set ?_
  intro x hx
  exact ⟨hx.1.le, hx.2.le⟩

run_cmd recordBoundary "EXACT_KERNEL_ANNULUS_INTEGRABILITY_END"

private theorem annulus_integral_comp (r R : ℝ) (e : E4 ≃ₗᵢ[ℝ] E4) (f : E4 → ℝ) :
    (∫ x : E4 in annulus r R, f (e x)) = ∫ x : E4 in annulus r R, f x := by
  have hPreimage : e ⁻¹' annulus r R = annulus r R := by
    ext x
    change (r < ‖e x‖ ∧ ‖e x‖ < R) ↔ (r < ‖x‖ ∧ ‖x‖ < R)
    rw [e.norm_map]
  have hPreserving : MeasurePreserving e (volume : Measure E4) volume := e.measurePreserving
  have hIntegral := hPreserving.setIntegral_preimage_emb
    e.toMeasurableEquiv.measurableEmbedding f (annulus r R)
  rwa [hPreimage] at hIntegral

private def flipCoordinate (i : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun k : Fin 4 => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem flip_coordinate (i k : Fin 4) (x : E4) :
    flipCoordinate i x k = if k = i then -x k else x k := by
  change (if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    (x k) = _
  by_cases h : k = i <;> simp [h]

private theorem kernel_flip (i j : Fin 4) (hij : i ≠ j) (x : E4) :
    kernel i j (flipCoordinate i x) = -kernel i j x := by
  simp [kernel, hij, hij.symm, flip_coordinate, (flipCoordinate i).norm_map,
    mul_neg, neg_mul, neg_div]

private theorem off_diagonal_integral (r R : ℝ) (i j : Fin 4) (hij : i ≠ j) :
    (∫ x : E4 in annulus r R, kernel i j x) = 0 := by
  have hNeg : -(∫ x : E4 in annulus r R, kernel i j x) =
      (∫ x : E4 in annulus r R, kernel i j x) := by
    calc
      _ = (∫ x : E4 in annulus r R, -kernel i j x) := (integral_neg _).symm
      _ = (∫ x : E4 in annulus r R, kernel i j (flipCoordinate i x)) :=
        setIntegral_congr_fun (annulus_measurable r R) (fun x _ => (kernel_flip i j hij x).symm)
      _ = _ := annulus_integral_comp r R (flipCoordinate i) (kernel i j)
  linarith

run_cmd recordBoundary "OFF_DIAGONAL_SIGN_CANCELLATION_END"

private def exchangeCoordinates (i j : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private theorem exchanged_coordinate (i j : Fin 4) (x : E4) :
    exchangeCoordinates i j x i = x j := by
  change x ((Equiv.swap i j).symm i) = x j
  rw [Equiv.symm_swap, Equiv.swap_apply_left]

private theorem kernel_exchange_diagonal (i j : Fin 4) (x : E4) :
    kernel i i (exchangeCoordinates i j x) = kernel j j x := by
  simp only [kernel, (exchangeCoordinates i j).norm_map, exchanged_coordinate]

private theorem diagonal_integral_eq (r R : ℝ) (i j : Fin 4) :
    (∫ x : E4 in annulus r R, kernel i i x) = ∫ x : E4 in annulus r R, kernel j j x := by
  calc
    _ = (∫ x : E4 in annulus r R, kernel i i (exchangeCoordinates i j x)) :=
      (annulus_integral_comp r R (exchangeCoordinates i j) (kernel i i)).symm
    _ = _ := setIntegral_congr_fun (annulus_measurable r R)
      (fun x _ => kernel_exchange_diagonal i j x)

private theorem exact_kernel_trace (x : E4) (hx : 0 < ‖x‖) :
    (∑ i : Fin 4, kernel i i x) = 0 := by
  have hNumerator (i : Fin 4) : 4 * x i * x i = 4 * (x i) ^ 2 := by ring
  have hOnes : (∑ _ : Fin 4, (1 : ℝ)) = 4 := by simp
  calc
    (∑ i : Fin 4, kernel i i x) =
        (∑ _ : Fin 4, (1 : ℝ)) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
          (∑ i : Fin 4, 4 * (x i) ^ 2) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3) := by
      simp only [kernel, ite_true, hNumerator, Finset.sum_sub_distrib, Finset.sum_div]
    _ = 0 := by
      rw [hOnes, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq x]
      field_simp [hx.ne', Real.pi_ne_zero]
      simp

private theorem diagonal_integral_zero (r R : ℝ) (hr : 0 < r) (i : Fin 4) :
    (∫ x : E4 in annulus r R, kernel i i x) = 0 := by
  have hTraceIntegral : (∑ k : Fin 4, ∫ x : E4 in annulus r R, kernel k k x) = 0 := by
    calc
      _ = (∫ x : E4 in annulus r R, ∑ k : Fin 4, kernel k k x) :=
        (integral_finsetSum Finset.univ (fun k _ => kernel_integrableOn r R hr k k)).symm
      _ = (∫ _ : E4 in annulus r R, (0 : ℝ)) :=
        setIntegral_congr_fun (annulus_measurable r R)
          (fun x hx => exact_kernel_trace x (hr.trans hx.1))
      _ = 0 := by simp
  have hSame : (∑ k : Fin 4, ∫ x : E4 in annulus r R, kernel k k x) =
      ∑ _ : Fin 4, ∫ x : E4 in annulus r R, kernel i i x :=
    Finset.sum_congr rfl (fun k _ => diagonal_integral_eq r R k i)
  rw [hSame] at hTraceIntegral
  have hFour : (4 : ℝ) * (∫ x : E4 in annulus r R, kernel i i x) = 0 := by
    simpa [nsmul_eq_mul] using hTraceIntegral
  exact (mul_eq_zero.mp hFour).resolve_left (by norm_num)

run_cmd recordBoundary "DIAGONAL_SWAP_AND_TRACE_CANCELLATION_END"

theorem newton_hessian_kernel_exact_centered_annulus_cancellation :
    ∀ (r R : ℝ), 0 < r → r < R →
      let U := {x : E4 | r < ‖x‖ ∧ ‖x‖ < R};
      let K := fun (i j : Fin 4) (x : E4) =>
        (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
          (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3);
      ∀ i j : Fin 4,
        IntegrableOn (K i j) U volume ∧ (∫ x : E4 in U, K i j x) = 0 := by
  intro r R hr _
  change ∀ i j : Fin 4, IntegrableOn (kernel i j) (annulus r R) volume ∧
    (∫ x : E4 in annulus r R, kernel i j x) = 0
  intro i j
  refine ⟨kernel_integrableOn r R hr i j, ?_⟩
  by_cases hij : i = j
  · subst j
    exact diagonal_integral_zero r R hr i
  · exact off_diagonal_integral r R i j hij

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianAnnulusCancellation

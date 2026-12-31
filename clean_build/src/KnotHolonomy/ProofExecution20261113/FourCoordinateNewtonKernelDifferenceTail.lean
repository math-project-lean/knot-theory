import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianKernelBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped ContDiff MeasureTheory Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonKernelDifferenceTail

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B321:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_26ac3ec70357_B321_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B321" then
    IO.FS.withFile "B321_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev kernel (i j : Fin 4) (x : E4) : ℝ :=
  (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
    (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3)

private abbrev coefficient : ℝ := 36 / (2 * Real.pi ^ 2)

private abbrev differenceBound : ℝ := coefficient * (32 : ℝ)

private abbrev unitBallMass : ℝ := (volume : Measure E4).real (Metric.ball (0 : E4) 1)

private abbrev totalBound : ℝ := differenceBound * (2 * unitBallMass)

private abbrev outside (R : ℝ) : Set E4 := {x | R < ‖x‖}

private theorem outside_measurable (R : ℝ) : MeasurableSet (outside R) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet

private theorem coefficient_nonneg : 0 ≤ coefficient := by
  unfold coefficient
  positivity

private theorem totalBound_nonneg : 0 ≤ totalBound := by
  have hMass : 0 ≤ unitBallMass := ENNReal.toReal_nonneg
  exact mul_nonneg (mul_nonneg coefficient_nonneg (by norm_num)) (mul_nonneg (by norm_num) hMass)

private theorem segment_half_norm (x y : E4) (hx : 2 * ‖y‖ < ‖x‖)
    {z : E4} (hz : z ∈ segment ℝ x (x - y)) : ‖x‖ / 2 ≤ ‖z‖ := by
  rw [segment_eq_image' ℝ x (x - y)] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  change ‖x‖ / 2 ≤ ‖x + t • (x - y - x)‖
  have hSub : x - y - x = -y := by abel
  rw [hSub, smul_neg, ← sub_eq_add_neg]
  have hScale : ‖t • y‖ ≤ ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  linarith [norm_sub_norm_le x (t • y)]

private theorem kernel_difference_pointwise (i j : Fin 4) (y x : E4)
    (hx : 2 * ‖y‖ < ‖x‖) :
    |kernel i j (x - y) - kernel i j x| ≤ differenceBound * ‖y‖ / ‖x‖ ^ 5 := by
  have hxPos : 0 < ‖x‖ := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg y)).trans_lt hx
  have hParent :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianKernelBounds.newton_hessian_kernel_size_and_derivative_bounds i j
  have hSmooth : ContDiffOn ℝ ∞ (kernel i j) ({0}ᶜ : Set E4) := hParent.1
  have hNz (z : E4) (hz : z ∈ segment ℝ x (x - y)) : z ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < ‖x‖ / 2).trans_le (segment_half_norm x y hx hz))
  have hDiff (z : E4) (hz : z ∈ segment ℝ x (x - y)) : DifferentiableAt ℝ (kernel i j) z := by
    have hm : z ∈ ({0}ᶜ : Set E4) := by
      simpa only [mem_compl_iff, mem_singleton_iff] using hNz z hz
    exact (hSmooth.differentiableOn (by simp) z hm).differentiableAt
      ((isClosed_singleton : IsClosed ({0} : Set E4)).isOpen_compl.mem_nhds hm)
  have hBound (z : E4) (hz : z ∈ segment ℝ x (x - y)) :
      ‖fderiv ℝ (kernel i j) z‖ ≤ coefficient / (‖x‖ / 2) ^ 5 := by
    have hBase : ‖fderiv ℝ (kernel i j) z‖ ≤ coefficient / ‖z‖ ^ 5 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg coefficient_nonneg (by positivity))
      intro v
      rw [Real.norm_eq_abs]
      have hNative : |fderiv ℝ (kernel i j) z v| ≤ coefficient * ‖v‖ / ‖z‖ ^ 5 :=
        (hParent.2 z (hNz z hz)).2 v
      calc
        _ ≤ coefficient * ‖v‖ / ‖z‖ ^ 5 := hNative
        _ = _ := by ring
    have hPow : (‖x‖ / 2) ^ 5 ≤ ‖z‖ ^ 5 :=
      pow_le_pow_left₀ (by positivity) (segment_half_norm x y hx hz) 5
    exact hBase.trans (div_le_div_of_nonneg_left coefficient_nonneg (by positivity) hPow)
  have hSegment : Convex ℝ (segment ℝ x (x - y)) := convex_segment x (x - y)
  have hMvt := hSegment.norm_image_sub_le_of_norm_fderiv_le
    hDiff hBound (left_mem_segment ℝ x (x - y)) (right_mem_segment ℝ x (x - y))
  have hNorm : ‖x - y - x‖ = ‖y‖ := by
    rw [show x - y - x = -y by abel, norm_neg]
  calc
    |kernel i j (x - y) - kernel i j x| ≤ coefficient / (‖x‖ / 2) ^ 5 * ‖y‖ := by
      simpa only [Real.norm_eq_abs, hNorm] using hMvt
    _ = differenceBound * ‖y‖ / ‖x‖ ^ 5 := by
      rw [div_pow]
      change coefficient / (‖x‖ ^ 5 / (2 : ℝ) ^ 5) * ‖y‖ =
        coefficient * 32 * ‖y‖ / ‖x‖ ^ 5
      norm_num [div_div_eq_mul_div]
      ring

run_cmd recordBoundary "ORIGINAL_HESSIAN_KERNEL_SEGMENT_DIFFERENCE_END"

private theorem inverse_fifth_radial (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x : E4 => (‖x‖ ^ 5)⁻¹) (outside R) volume ∧
    (∫ x in outside R, (‖x‖ ^ 5)⁻¹) = 4 * (unitBallMass * R⁻¹) := by
  let cutoff (r : ℝ) := (Ioi R).indicator (fun t : ℝ => (t ^ 5)⁻¹) r
  let radial (r : ℝ) := (Ioi R).indicator (fun t : ℝ => t ^ (-2 : ℝ)) r
  have hImproper : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have hRadInt : Integrable radial volume := (integrable_indicator_iff measurableSet_Ioi).2 hImproper
  have hWeightedEq (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : r ^ 3 • cutoff r = radial r := by
    by_cases hm : r ∈ Ioi R
    · have hrPos : 0 < r := hr
      simp only [cutoff, radial, indicator_of_mem hm, smul_eq_mul, Real.rpow_neg hrPos.le,
        Real.rpow_ofNat]
      field_simp [hrPos.ne']
    · simp only [cutoff, radial, indicator_of_notMem hm, smul_zero]
  have hWeighted : IntegrableOn (fun r : ℝ => r ^ 3 • cutoff r) (Ioi (0 : ℝ)) volume :=
    hRadInt.integrableOn.congr_fun (fun r hr => (hWeightedEq r hr).symm) measurableSet_Ioi
  have hDim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have hFull : Integrable (fun x : E4 => cutoff ‖x‖) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure E4)).2
    simpa only [hDim, Nat.reduceSub] using hWeighted
  have hCutoff : (fun x : E4 => cutoff ‖x‖) =
      (outside R).indicator (fun x : E4 => (‖x‖ ^ 5)⁻¹) := by
    funext x
    by_cases hx : x ∈ outside R
    · have hn : ‖x‖ ∈ Ioi R := hx
      simp only [cutoff, indicator_of_mem hx, indicator_of_mem hn]
    · have hn : ‖x‖ ∉ Ioi R := hx
      simp only [cutoff, indicator_of_notMem hx, indicator_of_notMem hn]
  have hOut : IntegrableOn (fun x : E4 => (‖x‖ ^ 5)⁻¹) (outside R) volume := by
    rw [hCutoff] at hFull
    exact (integrable_indicator_iff (outside_measurable R)).1 hFull
  have hRegion : Ioi (0 : ℝ) ∩ Ioi R = Ioi R :=
    inter_eq_right.mpr (fun r hr => hR.trans hr)
  have hInv : (∫ r : ℝ in Ioi R, r ^ (-2 : ℝ)) = R⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hRad : (∫ r in Ioi (0 : ℝ), r ^ 3 • cutoff r) = R⁻¹ := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), radial r :=
        setIntegral_congr_fun measurableSet_Ioi hWeightedEq
      _ = ∫ r in Ioi R, r ^ (-2 : ℝ) := by
        rw [show radial = (Ioi R).indicator (fun t : ℝ => t ^ (-2 : ℝ)) by rfl,
          setIntegral_indicator measurableSet_Ioi, hRegion]
      _ = R⁻¹ := hInv
  have hPolar : (∫ x : E4, cutoff ‖x‖) =
      (4 : ℕ) • (unitBallMass • (∫ r in Ioi (0 : ℝ), r ^ 3 • cutoff r)) := by
    simpa only [hDim, Nat.reduceSub, unitBallMass] using
      integral_fun_norm_addHaar (volume : Measure E4) cutoff
  refine ⟨hOut, ?_⟩
  calc
    _ = ∫ x : E4, (outside R).indicator (fun z : E4 => (‖z‖ ^ 5)⁻¹) x :=
      (integral_indicator (outside_measurable R)).symm
    _ = ∫ x : E4, cutoff ‖x‖ := by rw [hCutoff]
    _ = 4 * (unitBallMass * R⁻¹) := by
      rw [hRad] at hPolar
      simpa only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] using hPolar

run_cmd recordBoundary "ACTUAL_FOUR_DIMENSIONAL_HAAR_RADIAL_TAIL_END"

private theorem kernel_measurable (i j : Fin 4) : Measurable (kernel i j) := by
  have hCoord (k : Fin 4) : Measurable (fun x : E4 => x k) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) k).continuous.measurable
  have hNormSq : Measurable (fun x : E4 => ‖x‖ ^ 2) := measurable_norm.pow_const 2
  have hDen (p : ℕ) : Measurable (fun x : E4 => 2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ p) :=
    measurable_const.mul (hNormSq.pow_const p)
  have hNum : Measurable (fun x : E4 => (4 : ℝ) * x i * x j) :=
    (measurable_const.mul (hCoord i)).mul (hCoord j)
  exact (measurable_const.div (hDen 2)).sub (hNum.div (hDen 3))

private theorem kernel_difference_integral (i j : Fin 4) (y : E4) :
    IntegrableOn (fun x : E4 => |kernel i j (x - y) - kernel i j x|) (outside (2 * ‖y‖)) volume ∧
    (∫ x in outside (2 * ‖y‖), |kernel i j (x - y) - kernel i j x|) ≤ totalBound := by
  by_cases hy : y = 0
  · subst y
    have hZero : (fun x : E4 => |kernel i j (x - 0) - kernel i j x|) =
        (fun _ : E4 => (0 : ℝ)) := by
      funext x
      simp only [sub_zero, sub_self, abs_zero]
    rw [hZero, integral_zero]
    exact ⟨integrable_zero _ _ _, totalBound_nonneg⟩
  have hPos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨hRadInt, hRadVal⟩ := inverse_fifth_radial (2 * ‖y‖) (by positivity)
  let q (x : E4) : ℝ := |kernel i j (x - y) - kernel i j x|
  let M (x : E4) : ℝ := differenceBound * ‖y‖ * (‖x‖ ^ 5)⁻¹
  have hM : IntegrableOn M (outside (2 * ‖y‖)) volume :=
    hRadInt.const_mul (differenceBound * ‖y‖)
  have hMeas : Measurable q := by
    have hShift : Measurable (fun x : E4 => x - y) :=
      (continuous_id.sub continuous_const).measurable
    exact continuous_abs.measurable.comp
      (((kernel_measurable i j).comp hShift).sub (kernel_measurable i j))
  have hBound : q ≤ᵐ[(volume : Measure E4).restrict (outside (2 * ‖y‖))] M :=
    (ae_restrict_mem (outside_measurable (2 * ‖y‖))).mono (fun x hx => by
      simpa only [q, M, div_eq_mul_inv] using kernel_difference_pointwise i j y x hx)
  have hQ : IntegrableOn q (outside (2 * ‖y‖)) volume := by
    refine hM.mono' hMeas.aestronglyMeasurable ?_
    exact hBound.mono (fun x hx => by simpa only [q, Real.norm_eq_abs, abs_abs] using hx)
  refine ⟨hQ, ?_⟩
  calc
    _ ≤ ∫ x in outside (2 * ‖y‖), M x := integral_mono_ae hQ hM hBound
    _ = differenceBound * ‖y‖ * (4 * (unitBallMass * (2 * ‖y‖)⁻¹)) := by
      change (∫ x in outside (2 * ‖y‖), (differenceBound * ‖y‖) * (‖x‖ ^ 5)⁻¹) = _
      rw [integral_const_mul, hRadVal]
    _ = totalBound := by
      change differenceBound * ‖y‖ * (4 * (unitBallMass * (2 * ‖y‖)⁻¹)) =
        differenceBound * (2 * unitBallMass)
      field_simp [hPos.ne']
      ring

run_cmd recordBoundary "ACTUAL_UNIFORM_INTEGRATED_KERNEL_DIFFERENCE_END"

theorem original_newton_hessian_kernel_uniform_difference_tail :
    let K := fun (i j : Fin 4) (x : E4) =>
        (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
          (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3);
      let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
      let C := A * (2 * (volume : Measure E4).real (Metric.ball (0 : E4) 1));
      ∀ y : E4, ∀ i j : Fin 4,
        let S := {x : E4 | 2 * ‖y‖ < ‖x‖};
        (∀ x : E4, x ∈ S → |K i j (x - y) - K i j x| ≤ A * ‖y‖ / ‖x‖ ^ 5) ∧
        IntegrableOn (fun x : E4 => |K i j (x - y) - K i j x|) S volume ∧
        (∫ x in S, |K i j (x - y) - K i j x|) ≤ C := by
  intro K A C y i j S
  exact ⟨fun x hx => kernel_difference_pointwise i j y x hx, kernel_difference_integral i j y⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonKernelDifferenceTail

import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientOffSupport
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombNewtonPotential
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombPotentialLpDecay

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B365:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_030bf33d5c32_B365_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B365" then
    IO.FS.withFile "B365_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev EVolume : Measure E4 := volume

private def exterior (R : ℝ) : Set E4 := {x | R < ‖x‖}

private theorem exterior_measurable (R : ℝ) : MeasurableSet (exterior R) :=
  measurableSet_lt measurable_const continuous_norm.measurable

private def coefficient (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ξ : Fin 4 → ℝ := Pi.single k (1 : ℝ)
  !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
     -ξ 1,  ξ 0, -ξ 3,  ξ 2;
     -ξ 2,  ξ 3,  ξ 0, -ξ 1;
     -ξ 3, -ξ 2,  ξ 1,  ξ 0]

private theorem coefficient_abs (k a i : Fin 4) : |coefficient k a i| ≤ 1 := by
  fin_cases k <;> fin_cases a <;> fin_cases i <;>
    norm_num [coefficient, Pi.single_apply]

private theorem inverse_cube_moment_tail (R p : ℝ) (hR : 0 < R) (hp : 4 / 3 < p) :
    IntegrableOn (fun x : E4 => ‖x‖ ^ (-3 * p)) (exterior R) EVolume := by
  let cutoff := (Ioi R).indicator (fun r : ℝ => r ^ (-3 * p))
  let radial := (Ioi R).indicator (fun r : ℝ => r ^ ((3 : ℝ) + (-3 * p)))
  have hExponent : (3 : ℝ) + (-3 * p) < -1 := by linarith
  have hImproper : IntegrableOn (fun r : ℝ => r ^ ((3 : ℝ) + (-3 * p))) (Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt hExponent hR
  have hRadial : Integrable radial volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hImproper
  have hWeightedEq (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : r ^ 3 • cutoff r = radial r := by
    by_cases hm : r ∈ Ioi R
    · have hrPos : 0 < r := hr
      calc
        _ = r ^ (3 : ℝ) * r ^ (-3 * p) := by
          simp only [cutoff, indicator_of_mem hm, smul_eq_mul, Real.rpow_ofNat]
        _ = _ := by
          rw [← Real.rpow_add hrPos]
          simp only [radial, indicator_of_mem hm]
    · simp only [cutoff, radial, indicator_of_notMem hm, smul_zero]
  have hWeighted : IntegrableOn (fun r : ℝ => r ^ 3 • cutoff r) (Ioi (0 : ℝ)) volume :=
    hRadial.integrableOn.congr_fun (fun r hr => (hWeightedEq r hr).symm) measurableSet_Ioi
  have hDim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have hFull : Integrable (fun x : E4 => cutoff ‖x‖) EVolume := by
    apply (integrable_fun_norm_addHaar EVolume).2
    simpa only [hDim, Nat.reduceSub] using hWeighted
  have hIndicator : (fun x : E4 => cutoff ‖x‖) =
      (exterior R).indicator (fun x : E4 => ‖x‖ ^ (-3 * p)) := by
    funext x
    by_cases hx : x ∈ exterior R
    · have hNorm : ‖x‖ ∈ Ioi R := hx
      simp only [cutoff, indicator_of_mem hx, indicator_of_mem hNorm]
    · have hNorm : ‖x‖ ∉ Ioi R := hx
      simp only [cutoff, indicator_of_notMem hx, indicator_of_notMem hNorm]
  rw [hIndicator] at hFull
  exact (integrable_indicator_iff (exterior_measurable R)).1 hFull

run_cmd recordBoundary "ACTUAL_HAAR_INVERSE_CUBE_MOMENT_END"

private theorem memLp_of_inverse_cube_tail
    (f : E4 → ℝ) (hf : Continuous f) (R B p : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B) (hp : 4 / 3 < p)
    (hBound : ∀ x : E4, x ∈ exterior R → |f x| ≤ B / ‖x‖ ^ 3) :
    MemLp f (ENNReal.ofReal p) EVolume := by
  have hpPos : 0 < p := by linarith
  have hContinuous : Continuous (fun x : E4 => ‖f x‖ ^ p) :=
    (Real.continuous_rpow_const hpPos.le).comp hf.norm
  have hNear : IntegrableOn (fun x : E4 => ‖f x‖ ^ p)
      (Metric.closedBall (0 : E4) R) EVolume :=
    hContinuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E4) R)
  have hMajorant : IntegrableOn (fun x : E4 => B ^ p * ‖x‖ ^ (-3 * p))
      (exterior R) EVolume :=
    (inverse_cube_moment_tail R p hR hp).const_mul (B ^ p)
  have hFar : IntegrableOn (fun x : E4 => ‖f x‖ ^ p) (exterior R) EVolume := by
    refine hMajorant.mono' hContinuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := EVolume) (exterior_measurable R)] with x hx
    have hNorm : 0 < ‖x‖ := hR.trans (show R < ‖x‖ from hx)
    calc
      ‖(‖f x‖ ^ p : ℝ)‖ = |f x| ^ p := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
      _ ≤ (B / ‖x‖ ^ 3) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (hBound x hx) hpPos.le
      _ = B ^ p * ‖x‖ ^ (-3 * p) := by
        rw [Real.div_rpow hB (pow_nonneg hNorm.le 3),
          ← Real.rpow_natCast_mul hNorm.le 3 p, div_eq_mul_inv, ← Real.rpow_neg hNorm.le]
        norm_num [neg_mul]
  have hCover : Metric.closedBall (0 : E4) R ∪ exterior R = univ := by
    ext x
    simp only [mem_union, Metric.mem_closedBall, dist_zero_right, exterior, mem_ofPred_eq,
      mem_univ, iff_true]
    exact le_or_gt _ _
  have hAll := hNear.union hFar
  rw [hCover, integrableOn_univ] at hAll
  refine (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (by simp [hpPos]) ENNReal.ofReal_ne_top).1 ?_
  simpa only [ENNReal.toReal_ofReal hpPos.le] using hAll

run_cmd recordBoundary "CONTINUOUS_INTERIOR_AND_INTEGRABLE_TAIL_END"

theorem original_compact_source_coulomb_newton_potential_memLp :
  let μ : Measure E4 := volume;
    let S0 := fun (ξ : Fin 4 → ℝ) =>
      (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
         -ξ 1,  ξ 0, -ξ 3,  ξ 2;
         -ξ 2,  ξ 3,  ξ 0, -ξ 1;
         -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
    let A := fun k : Fin 4 => S0 (Pi.single k (1 : ℝ));
    let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
    let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
    let U := fun (g : Fin 4 → E4 → ℝ) (a : Fin 4) (x : E4) =>
      ∫ y : E4, Φ y * g a (x - y) ∂μ;
    let Q := fun (g : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
      ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (U g a) k x;
    ∀ g : Fin 4 → E4 → ℝ,
      (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
      ∀ p : ℝ, 4 / 3 < p → ∀ i : Fin 4, MemLp (Q g i) (ENNReal.ofReal p) μ := by
  intro μ S0 A Φ D U Q g hg hCompact p hp i
  obtain ⟨_, _, hSmoothLaw, _⟩ :=
    FourCoordinateCoulombNewtonPotential.original_flat_coulomb_newton_right_inverse_and_gradient
  have hContinuous : Continuous (Q g i) := ((hSmoothLaw g hg hCompact).1 i).continuous
  have hCompactUnion : IsCompact (⋃ a : Fin 4, tsupport (g a)) :=
    isCompact_iUnion (fun a => hCompact a)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E4)).mp hCompactUnion.isBounded
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right r 1)
  have hSupport (a : Fin 4) : tsupport (g a) ⊆ Metric.closedBall (0 : E4) R :=
    (subset_iUnion (fun b : Fin 4 => tsupport (g b)) a).trans
      (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 1)))
  let mass (a : Fin 4) := (8 / (2 * Real.pi ^ 2)) * (∫ y : E4, |g a y| ∂μ)
  let B := ∑ k : Fin 4, ∑ a : Fin 4, mass a
  have hMass (a : Fin 4) : 0 ≤ mass a :=
    mul_nonneg (by positivity) (integral_nonneg fun y => abs_nonneg (g a y))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ => hMass a
  have hCoeff (k a : Fin 4) : |A k a i| ≤ 1 := coefficient_abs k a i
  have hTail (x : E4) (hx : x ∈ exterior (2 * R)) (k a : Fin 4) :
      |D (U g a) k x| ≤ mass a / ‖x‖ ^ 3 :=
    (FourCoordinateNewtonGradientOffSupport.original_newton_gradient_convolution_off_support
      (g a) (hg a) (hCompact a)).2 R hR (hSupport a) x
      (le_of_lt (show 2 * R < ‖x‖ from hx)) k
  apply memLp_of_inverse_cube_tail (Q g i) hContinuous (2 * R) B p (by positivity) hB hp
  intro x hx
  change |∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (U g a) k x| ≤ B / ‖x‖ ^ 3
  calc
    _ ≤ ∑ k : Fin 4, |∑ a : Fin 4, A k a i * D (U g a) k x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 4, ∑ a : Fin 4, |A k a i * D (U g a) k x| :=
      Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 4, ∑ a : Fin 4, mass a / ‖x‖ ^ 3 := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      simpa only [one_mul] using
        mul_le_mul (hCoeff k a) (hTail x hx k a) (abs_nonneg _) zero_le_one
    _ = _ := by simp only [B, Finset.sum_div]

run_cmd recordBoundary "ACTUAL_ORIGINAL_COULOMB_POTENTIAL_LP_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombPotentialLpDecay

set_option linter.ambiguousOpen false

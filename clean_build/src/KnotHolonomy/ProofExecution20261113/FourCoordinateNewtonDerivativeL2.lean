import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianOffSupport
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientOffSupport
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonDerivativeL2

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped ContDiff
open scoped MeasureTheory

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B312:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_963f15e3f571_B312_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B312" then
    IO.FS.withFile "B312_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev outside (R : ℝ) : Set E4 := (Metric.closedBall (0 : E4) R)ᶜ

private theorem outside_iff (R : ℝ) (x : E4) : x ∈ outside R ↔ R < ‖x‖ := by
  simp [outside, Metric.mem_closedBall, dist_zero_right, not_le]

private theorem inverse_sixth_integrable_outside (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x : E4 => (‖x‖ ^ 6)⁻¹) (outside R) volume := by
  let cutoff (r : ℝ) := (Ioi R).indicator (fun y : ℝ => (y ^ 6)⁻¹) r
  have hImproper : IntegrableOn (fun r : ℝ => r ^ (-3 : ℝ)) (Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have hInd : Integrable ((Ioi R).indicator (fun r : ℝ => r ^ (-3 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hImproper
  have hRestricted : IntegrableOn ((Ioi R).indicator (fun r : ℝ => r ^ (-3 : ℝ)))
      (Ioi (0 : ℝ)) volume := hInd.integrableOn
  have hWeighted : IntegrableOn (fun r : ℝ => r ^ 3 • cutoff r) (Ioi (0 : ℝ)) volume := by
    refine hRestricted.congr_fun ?_ measurableSet_Ioi
    intro r hr
    by_cases hMem : r ∈ Ioi R
    · have hrPos : 0 < r := hr
      simp only [cutoff, indicator_of_mem hMem, smul_eq_mul, Real.rpow_neg hrPos.le, Real.rpow_ofNat]
      field_simp [hrPos.ne']
    · simp [cutoff, hMem]
  have hDim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have hFull : Integrable (fun x : E4 => cutoff ‖x‖) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure E4)).2
    simpa only [hDim, Nat.reduceSub] using hWeighted
  have hCutoff : (fun x : E4 => cutoff ‖x‖) =
      (outside R).indicator (fun x : E4 => (‖x‖ ^ 6)⁻¹) := by
    funext x
    by_cases hx : x ∈ outside R
    · have hn : ‖x‖ ∈ Ioi R := (outside_iff R x).mp hx
      simp only [cutoff, indicator_of_mem hx, indicator_of_mem hn]
    · have hn : ‖x‖ ∉ Ioi R := fun h => hx ((outside_iff R x).mpr h)
      simp only [cutoff, indicator_of_notMem hx, indicator_of_notMem hn]
  rw [hCutoff] at hFull
  exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl).1 hFull

run_cmd recordBoundary "TRUE_FOUR_DIMENSIONAL_INVERSE_SIXTH_TAIL_END"

private theorem memLp_two_of_inverse_cube_bound (g : E4 → ℝ) (hg : Continuous g)
    (R C : ℝ) (hR : 0 < R) (hBound : ∀ x : E4, R < ‖x‖ → |g x| ≤ C / ‖x‖ ^ 3) :
    MemLp g 2 volume := by
  apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
  have hInside : IntegrableOn (fun x : E4 => g x ^ 2) (Metric.closedBall (0 : E4) R) volume :=
    (hg.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hMajorant : IntegrableOn (fun x : E4 => C ^ 2 * (‖x‖ ^ 6)⁻¹) (outside R) volume :=
    Integrable.const_mul (inverse_sixth_integrable_outside R hR) (C ^ 2)
  have hOutside : IntegrableOn (fun x : E4 => g x ^ 2) (outside R) volume := by
    refine Integrable.mono' hMajorant (hg.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4))
      (show MeasurableSet (outside R) from Metric.isClosed_closedBall.measurableSet.compl)] with x hx
    have hDecay := hBound x ((outside_iff R x).mp hx)
    calc
      ‖g x ^ 2‖ = |g x| ^ 2 := by rw [norm_pow, Real.norm_eq_abs]
      _ ≤ (C / ‖x‖ ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDecay 2
      _ = C ^ 2 * (‖x‖ ^ 6)⁻¹ := by
        rw [div_pow, div_eq_mul_inv, ← pow_mul]
  have hBoth : IntegrableOn (fun x : E4 => g x ^ 2)
      (Metric.closedBall (0 : E4) R ∪ outside R) volume :=
    integrableOn_union.2 ⟨hInside, hOutside⟩
  simpa only [outside, union_compl_self, integrableOn_univ] using hBoth

private abbrev coordinateDerivative (u : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ u x (basis i)

private theorem coordinateDerivative_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (coordinateDerivative u i) := by
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact hDerivative.clm_apply contDiff_const

run_cmd recordBoundary "ACTUAL_COMPACT_AND_TAIL_MEMLP_BRIDGE_END"

theorem original_newton_gradient_and_hessian_memLp_two :
    ∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ w x (basis i);
      let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y);
      (∀ i : Fin 4, MemLp (D u i) 2 volume) ∧
      ∀ i j : Fin 4, MemLp (D (D u i) j) 2 volume := by
  intro f hf hSupport Φ D u
  have hSmooth : ContDiff ℝ ∞ u :=
    (FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian
      f hf hSupport).1
  obtain ⟨R, hRmajor, hRsub⟩ := hSupport.isCompact.isBounded.subset_ball_lt (1 : ℝ) (0 : E4)
  have hR : 0 < R := zero_lt_one.trans hRmajor
  have hClosed : tsupport f ⊆ Metric.closedBall (0 : E4) R := hRsub.trans Metric.ball_subset_closedBall
  have hFirst :=
    (FourCoordinateNewtonGradientOffSupport.original_newton_gradient_convolution_off_support
      f hf hSupport).2 R hR hClosed
  have hSecond :=
    (FourCoordinateNewtonHessianOffSupport.original_newton_hessian_convolution_off_support
      f hf hSupport).2 R hR hClosed
  let C₁ := (8 / (2 * Real.pi ^ 2)) * (∫ z : E4, |f z|)
  let C₂ := (80 / (2 * Real.pi ^ 2)) * (∫ z : E4, |f z|)
  have hC₂ : 0 ≤ C₂ :=
    mul_nonneg (by positivity) (integral_nonneg fun z => abs_nonneg (f z))
  have hRadius : 0 < 2 * R := mul_pos (by norm_num) hR
  constructor
  · intro i
    refine memLp_two_of_inverse_cube_bound (D u i) (coordinateDerivative_smooth hSmooth i).continuous
      (2 * R) C₁ hRadius ?_
    intro x hx
    exact hFirst x hx.le i
  · intro i j
    refine memLp_two_of_inverse_cube_bound (D (D u i) j)
      (coordinateDerivative_smooth (coordinateDerivative_smooth hSmooth i) j).continuous
      (2 * R) C₂ hRadius ?_
    intro x hx
    have hx1 : 1 ≤ ‖x‖ := by linarith
    have hP : ‖x‖ ^ 3 ≤ ‖x‖ ^ 4 := by
      calc
        ‖x‖ ^ 3 = ‖x‖ ^ 3 * 1 := (mul_one _).symm
        _ ≤ ‖x‖ ^ 3 * ‖x‖ := mul_le_mul_of_nonneg_left hx1 (pow_nonneg (norm_nonneg _) _)
        _ = ‖x‖ ^ 4 := (pow_succ _ _).symm
    have hConvert : C₂ / ‖x‖ ^ 4 ≤ C₂ / ‖x‖ ^ 3 :=
      div_le_div_of_nonneg_left hC₂ (pow_pos (lt_of_lt_of_le zero_lt_one hx1) 3) hP
    exact (hSecond x hx.le i j).trans hConvert

run_cmd recordBoundary "ACTUAL_ALL_ORIGINAL_NEWTON_DERIVATIVES_L2_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonDerivativeL2

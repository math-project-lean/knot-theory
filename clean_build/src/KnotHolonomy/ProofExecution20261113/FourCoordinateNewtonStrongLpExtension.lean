import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongAboveTwo
import KnotHolonomy.ProofExecution20261113.FourCoordinateLpCoreExtension

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongLpExtension

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B356:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e2238d0d69f5_B356_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B356" then
    IO.FS.withFile "B356_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev μ : Measure E4 := volume

private abbrev moment (p : ℝ) (f : E4 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E4, ENNReal.ofReal (|f x| ^ p) ∂μ

private theorem eLpNorm_eq_power_moment (p : ℝ) (hp : 0 < p) (f : E4 → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ = moment p f ^ (1 / p) := by
  have hExponent : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hExponent ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  have hIntegrand :
      (∫⁻ x : E4, ‖f x‖ₑ ^ p ∂μ) = moment p f := by
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp.le]
  rw [hIntegrand]

private theorem eLpNorm_from_moment_bound (p : ℝ) (hp : 0 < p) {f g : E4 → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (M : ℝ≥0∞) (hMoment : moment p g ≤ M * moment p f) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ M ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hRecip : 0 ≤ 1 / p := by positivity
  rw [eLpNorm_eq_power_moment p hp f hf, eLpNorm_eq_power_moment p hp g hg]
  calc
    _ ≤ (M * moment p f) ^ (1 / p) := ENNReal.rpow_le_rpow hMoment hRecip
    _ = _ := ENNReal.mul_rpow_of_nonneg M (moment p f) hRecip

run_cmd recordBoundary "ACTUAL_POWER_MOMENT_TO_E_LP_NORM_END"

theorem original_four_coordinate_newton_whole_lp_above_two :
    let μ : Measure E4 := volume;
      let H := Lp ℝ 2 μ;
      let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
      let C := A * (2 * μ.real (Metric.ball (0 : E4) 1));
      ∀ i j : Fin 4, ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧
        (∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
          let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
          let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
          let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y) ∂μ;
          (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D u i) j) ∧
        ∀ (p : ℝ) (hp : 2 < p),
          let q : ℝ := p / (p - 1);
          let K : ℝ := q * (2 * (689 + 4 * C) / (q - 1) + 4 / (2 - q));
          let r := ENNReal.ofReal p;
          letI : Fact (1 ≤ r) := ⟨by
            simpa only [ENNReal.ofReal_one] using
              (ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))⟩;
          let F := Lp ℝ r μ;
          let L := (ENNReal.ofReal (K ^ (p / q))) ^ (1 / p);
          ∃ S : F →L[ℝ] F, ‖S‖ ≤ L.toReal ∧
            ∀ (f : H) (hf : MemLp (fun x : E4 => f x) r μ),
              (fun x : E4 => (S (hf.toLp (fun y : E4 => f y))) x) =ᵐ[μ]
                fun x : E4 => T f x := by
  intro μ H A C i j
  obtain ⟨T, hNorm, hCore, hStrong⟩ :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongAboveTwo.original_newton_hessian_strong_above_two i j
  refine ⟨T, hNorm, hCore, ?_⟩
  intro p hp q K r F L
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hRecip : 0 ≤ 1 / p := by positivity
  have hFinite : L ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hRecip ENNReal.ofReal_ne_top
  refine
    KnotHolonomy.ProofExecution20261113.FourCoordinateLpCoreExtension.original_lp_intersection_core_continuous_extension
      p hp1 L.toReal ENNReal.toReal_nonneg T ?_
  intro f hf
  obtain ⟨hMem, hMoment⟩ := hStrong p hp f hf
  refine ⟨hMem, ?_⟩
  rw [ENNReal.ofReal_toReal hFinite]
  exact eLpNorm_from_moment_bound p hp0 hf.aestronglyMeasurable hMem.aestronglyMeasurable
    (ENNReal.ofReal (K ^ (p / q))) hMoment

run_cmd recordBoundary "SAME_NEWTON_OPERATOR_ACTUAL_WHOLE_LP_EXTENSION_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongLpExtension

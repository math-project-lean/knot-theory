import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongAboveTwo
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonLaplacianInverse

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSmoothHessianLp

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongAboveTwo
open KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonLaplacianInverse
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B355:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_406c453d098c_B355_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B355" then
    IO.FS.withFile "B355_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"









private abbrev μ : Measure E4 := volume

private abbrev D (w : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ := fderiv ℝ w x (basis i)

private abbrev laplacian (w : E4 → ℝ) (x : E4) : ℝ := ∑ i : Fin 4, D (D w i) i x

private theorem moment_congr_ae (p : ℝ) {f g : E4 → ℝ} (h : f =ᵐ[μ] g) :
    (∫⁻ x : E4, ENNReal.ofReal (|f x| ^ p) ∂μ) =
      ∫⁻ x : E4, ENNReal.ofReal (|g x| ^ p) ∂μ :=
  lintegral_congr_ae (h.mono fun _ hx => congrArg (fun t : ℝ => ENNReal.ofReal (|t| ^ p)) hx)

run_cmd recordBoundary "ACTUAL_AE_CONGRUENCE_OF_REAL_MOMENTS_END"


theorem original_compact_smooth_hessian_strong_above_two :
  let μ : Measure E4 := volume;
  let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
  let C := A * (2 * μ.real (Metric.ball (0 : E4) 1));
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  let Δ := fun (w : E4 → ℝ) (x : E4) => ∑ i : Fin 4, D (D w i) i x;
  ∀ (u : E4 → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
    ∀ (p : ℝ), 2 < p → ∀ i j : Fin 4,
      let q : ℝ := p / (p - 1);
      let K : ℝ := q * (2 * (689 + 4 * C) / (q - 1) + 4 / (2 - q));
      MemLp (Δ u) (ENNReal.ofReal p) μ ∧
      MemLp (D (D u i) j) (ENNReal.ofReal p) μ ∧
      (∫⁻ x : E4, ENNReal.ofReal (|D (D u i) j x| ^ p) ∂μ) ≤
        ENNReal.ofReal (K ^ (p / q)) *
          ∫⁻ x : E4, ENNReal.ofReal (|Δ u x| ^ p) ∂μ := by
  dsimp only
  intro u hu huc p hp i j
  have hInverse := original_newton_hessian_recovers_compact_laplacian u hu huc
  have hSmooth : ContDiff ℝ ∞ (laplacian u) := hInverse.1
  have hCompact : HasCompactSupport (laplacian u) := hInverse.2.1
  obtain ⟨hΔ, hRecover⟩ := hInverse.2.2.2
  have hLp : MemLp (laplacian u) (ENNReal.ofReal p) μ :=
    hSmooth.continuous.memLp_of_hasCompactSupport hCompact
  obtain ⟨T, _, hCore, hStrong⟩ := original_newton_hessian_strong_above_two i j
  let f : Lp ℝ 2 μ := hΔ.toLp (laplacian u)
  have hIn : (fun x : E4 => f x) =ᵐ[μ] laplacian u := hΔ.coeFn_toLp
  have hOut : (fun x : E4 => T f x) =ᵐ[μ] D (D u i) j := hRecover i j T hCore
  have hStrongResult := hStrong p hp f (hLp.ae_eq hIn.symm)
  refine ⟨hLp, hStrongResult.1.ae_eq hOut, ?_⟩
  rw [← moment_congr_ae p hOut, ← moment_congr_ae p hIn]
  exact hStrongResult.2

run_cmd recordBoundary "ACTUAL_SAME_T_COMPACT_SMOOTH_HESSIAN_LP_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSmoothHessianLp

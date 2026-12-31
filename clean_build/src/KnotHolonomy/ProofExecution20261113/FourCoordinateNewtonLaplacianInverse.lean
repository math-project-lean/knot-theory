import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonDistribution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonLaplacianInverse

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonDistribution
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B351:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_fae4ad81968c_B351_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B351" then
    IO.FS.withFile "B351_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"







private abbrev μ : Measure E4 := volume

private def potential (x : E4) : ℝ := -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹

private abbrev D (w : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ := fderiv ℝ w x (basis i)

private abbrev laplacian (w : E4 → ℝ) (x : E4) : ℝ := ∑ i : Fin 4, D (D w i) i x

private def U (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ y : E4, potential y * f (x - y) ∂μ

private theorem direction_smooth {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w) (i : Fin 4) :
    ContDiff ℝ ∞ (D w i) := by
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  exact hDerivative.clm_apply contDiff_const

private theorem laplacian_smooth {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (laplacian w) :=
  ContDiff.sum fun i _ => direction_smooth (direction_smooth hw i) i

private theorem laplacian_compact {w : E4 → ℝ} (hw : HasCompactSupport w) :
    HasCompactSupport (laplacian w) := by
  apply hw.mono'
  intro x hx
  by_contra hout
  have hne : laplacian w x ≠ 0 := hx
  apply hne
  dsimp only [laplacian]
  apply Finset.sum_eq_zero
  intro i _
  have hi : x ∉ tsupport (D w i) := fun hmem =>
    hout (tsupport_fderiv_apply_subset ℝ (basis i) hmem)
  simp only [D, fderiv_of_notMem_tsupport ℝ hi, zero_apply]

private abbrev reflect (x : E4) (w : E4 → ℝ) (y : E4) : ℝ := w (x - y)

private theorem reflected_direction {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w)
    (x : E4) (i : Fin 4) : D (reflect x w) i = fun y : E4 => -D w i (x - y) := by
  funext y
  have hIn : HasFDerivAt (fun z : E4 => x - z) (-(ContinuousLinearMap.id ℝ E4)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have hOut : HasFDerivAt w (fderiv ℝ w (x - y)) (x - y) :=
    (hw.differentiable (by simp) (x - y)).hasFDerivAt
  have hComp : HasFDerivAt (reflect x w)
      ((fderiv ℝ w (x - y)).comp (-(ContinuousLinearMap.id ℝ E4))) y :=
    hOut.comp y hIn
  change fderiv ℝ (reflect x w) y (basis i) = -D w i (x - y)
  rw [hComp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg, D]

private theorem reflected_second_direction {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w)
    (x y : E4) (i : Fin 4) :
    D (D (reflect x w) i) i y = D (D w i) i (x - y) := by
  calc
    _ = D (-(reflect x (D w i))) i y :=
      congrArg (fun a : E4 → ℝ => D a i y) (reflected_direction hw x i)
    _ = -D (reflect x (D w i)) i y := by simp only [D, fderiv_neg, neg_apply]
    _ = _ := by
      rw [reflected_direction (direction_smooth hw i) x i]
      exact neg_neg _

private theorem reflected_laplacian {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w) (x : E4) :
    laplacian (reflect x w) = reflect x (laplacian w) := by
  funext y
  exact Finset.sum_congr rfl fun i _ => reflected_second_direction hw x y i

run_cmd recordBoundary "ACTUAL_COMPACT_LAPLACIAN_AND_DOUBLE_REFLECTION_SIGNS_END"

private theorem inverse_at {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (x : E4) :
    Integrable (fun y : E4 => potential y * laplacian w (x - y)) μ ∧
      U (laplacian w) x = w x := by
  let φ := reflect x w
  have hφ : ContDiff ℝ ∞ φ := hw.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hwc.comp_homeomorph (Homeomorph.subLeft x)
  have hTest := original_newton_potential_is_fundamental_solution φ hφ hφc
  change Integrable (fun y : E4 => potential y * laplacian φ y) μ ∧
    (∫ y : E4, potential y * laplacian φ y ∂μ) = φ 0 at hTest
  have hReflect : laplacian φ = reflect x (laplacian w) := reflected_laplacian hw x
  rw [hReflect] at hTest
  have hOrigin : φ 0 = w x := by simp only [φ, reflect, sub_zero]
  exact ⟨hTest.1, hTest.2.trans hOrigin⟩

run_cmd recordBoundary "ACTUAL_B294_FUNDAMENTAL_SOLUTION_NEWTON_INVERSE_END"


theorem original_newton_hessian_recovers_compact_laplacian :
  let μ : Measure E4 := volume;
  let H := Lp ℝ 2 μ;
  let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  let Δ := fun (w : E4 → ℝ) (x : E4) => ∑ i : Fin 4, D (D w i) i x;
  let U := fun (f : E4 → ℝ) (x : E4) => ∫ y : E4, Φ y * f (x - y) ∂μ;
  ∀ u : E4 → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ContDiff ℝ ∞ (Δ u) ∧ HasCompactSupport (Δ u) ∧
    (∀ x : E4, Integrable (fun y : E4 => Φ y * Δ u (x - y)) μ ∧ U (Δ u) x = u x) ∧
    ∃ hΔ : MemLp (Δ u) 2 μ,
      ∀ (i j : Fin 4) (T : H →L[ℝ] H),
        (∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
          (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D (U f) i) j) →
        (fun x : E4 => T (hΔ.toLp (Δ u)) x) =ᵐ[μ] D (D u i) j := by
  dsimp only
  intro u hu huc
  have hSmooth : ContDiff ℝ ∞ (laplacian u) := laplacian_smooth hu
  have hCompact : HasCompactSupport (laplacian u) := laplacian_compact huc
  have hMem : MemLp (laplacian u) 2 μ := hSmooth.continuous.memLp_of_hasCompactSupport hCompact
  have hInverse : U (laplacian u) = u := funext fun x => (inverse_at hu huc x).2
  refine ⟨hSmooth, hCompact, inverse_at hu huc, hMem, ?_⟩
  intro i j T hCore
  have h := hCore (laplacian u) hSmooth hCompact hMem
  change (fun x : E4 => T (hMem.toLp (laplacian u)) x) =ᵐ[μ]
    D (D (U (laplacian u)) i) j at h
  rw [hInverse] at h
  exact h

run_cmd recordBoundary "ACTUAL_SAME_L2_OPERATOR_ON_COMPACT_LAPLACIAN_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonLaplacianInverse

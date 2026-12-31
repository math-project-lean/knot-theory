import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralChart
import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedLocalSpectralSmoothEstimate
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralSmoothEstimate


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B597:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ef278b361fdb_B597_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B597" then
    IO.FS.withFile "B597_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

set_option linter.unusedTactic false in
theorem original_paired_weighted_spectral_equations_have_quantitative_smooth_chart_representatives :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let M := C →L[ℂ] C;
  let μ : Measure E4 := volume;
  let Act := fun (A : Fin 4 → E4 → M) (B : E4 → M) (ψ : E4 → C) (x : E4) =>
    (∑ i : Fin 4, A i x (fderiv ℝ ψ x (basis i))) + B x (ψ x);
  let Field := E4 → C;
  let Test := fun (U : Set E4) (phi : Field) =>
    ContDiff ℝ ∞ phi ∧ HasCompactSupport phi ∧ tsupport phi ⊆ U;
  ∀ (O : Set E4) (c : E4), IsOpen O → c ∈ O →
    ∀ (A : Bool → Fin 4 → E4 → M) (B : Bool → E4 → M),
      (∀ (s : Bool) (i : Fin 4), ContDiffOn ℝ ∞ (A s i) O) →
      (∀ s : Bool, ContDiffOn ℝ ∞ (B s) O) →
      ∀ ell : ℝ, 0 < ell →
        (∀ (s : Bool) (xi : E4) (z : C),
          ell * (∑ i : Fin 4, (xi i) ^ 2) * ‖z‖ ^ 2 ≤
            ‖∑ i : Fin 4, xi i • A s i c z‖ ^ 2) →
        ∀ w : E4 → ℝ, ContDiff ℝ ∞ w → (∀ x : E4, 0 < w x) →
          (∀ psi eta : Field, Test O psi → Test O eta →
            Integrable (fun x : E4 => w x • inner ℂ (eta x) (Act (A false) (B false) psi x)) μ ∧
            Integrable (fun x : E4 => w x • inner ℂ (Act (A true) (B true) eta x) (psi x)) μ ∧
            (∫ x : E4, w x • inner ℂ (eta x) (Act (A false) (B false) psi x) ∂μ) =
              ∫ x : E4, w x • inner ℂ (Act (A true) (B true) eta x) (psi x) ∂μ) →
          let μw := μ.withDensity (fun x : E4 => ENNReal.ofReal (w x));
          ∃ (r : ℝ) (chi : E4 → ℝ) (m : ℕ) (C₀ : ℝ),
            0 < r ∧ Metric.closedBall c r ⊆ O ∧
            ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ O ∧
            (∀ x ∈ Metric.ball c r, chi x = 1) ∧ 0 ≤ C₀ ∧
            ∀ (lam L : ℝ) (u : Bool → Field), 0 ≤ L →
              (∀ (s : Bool) (K : Set E4), IsCompact K → K ⊆ O → MemLp (u s) 2 (μ.restrict K)) →
              (∀ s : Bool, ∃ h : MemLp (u s) 2 (μw.restrict O), ‖h.toLp (u s)‖ ≤ L) →
              (∀ (s : Bool) (eta : Field), Test O eta →
                Integrable (fun x : E4 => w x • inner ℂ (eta x) ((lam : ℂ) • u (Bool.not s) x)) μ ∧
                Integrable (fun x : E4 => w x • inner ℂ (Act (A (Bool.not s)) (B (Bool.not s)) eta x) (u s x)) μ ∧
                (∫ x : E4, w x • inner ℂ (eta x) ((lam : ℂ) • u (Bool.not s) x) ∂μ) =
                  ∫ x : E4, w x • inner ℂ (Act (A (Bool.not s)) (B (Bool.not s)) eta x) (u s x) ∂μ) →
              let v := fun (s : Bool) => 𝓕⁻ (𝓕 (fun x : E4 => chi x • u s x));
              ∀ s : Bool,
                ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s) ∧ tsupport (v s) ⊆ tsupport chi ∧
                v s =ᵐ[μ.restrict (Metric.ball c r)] u s ∧
                ∀ x : E4, ‖v s x‖ ≤ (C₀ * (1 + |lam|) ^ m) * L := by

  intro C M μ Act Field Test O c hO hc A B hA hB ell hEll hSymbol w hw hwPos hGreen μw
  obtain ⟨R, M₀, Cw, A', B', hR, hM₀, hCw, hClosed, hA', hB', hClose, hLower, hConvert⟩ :=
    FourCoordinatePairedWeightedSpectralChart.original_paired_weighted_spectral_tests_give_same_local_unweighted_equations_and_norm
      O c hO hc A B hA hB ell hEll hSymbol w hw hwPos hGreen
  run_tac do
    liftM (recordBoundary "ACTUAL_B591_CHART_EXTENSIONS_AND_DENSITY")
  let r : ℝ := R / 2
  have hr : 0 < r := div_pos hR (by norm_num)
  have hrR : r < R := by dsimp only [r]; linarith
  have hBallO : Metric.ball c R ⊆ O := Metric.ball_subset_closedBall.trans hClosed
  obtain ⟨chi, m, Csm, hChi, hChiC, hChiS, hOne, hCsm, hSmooth⟩ :=
    FourCoordinatePairedLocalSpectralSmoothEstimate.original_paired_local_spectral_equations_have_quantitative_smooth_representatives
      c R hR A' B' (fun s i => ⟨(hA' s i).1, (hA' s i).2.1⟩)
      (fun s => ⟨(hB' s).1, (hB' s).2.1⟩) (fun s i => A s i c)
      ell M₀ hEll hM₀ hSymbol hClose hLower r hr hrR
  run_tac do
    liftM (recordBoundary "ACTUAL_B594_FIXED_HALF_RADIUS_CUTOFF")
  let C₀ : ℝ := Csm * Cw
  have hCw₀ : 0 ≤ Cw := zero_le_one.trans hCw
  refine ⟨r, chi, m, C₀, hr, (Metric.closedBall_subset_ball hrR).trans hBallO,
    hChi, hChiC, hChiS.trans hBallO, hOne, mul_nonneg hCsm hCw₀, ?_⟩
  intro lam L u hL hLocal hMeasured hEq v
  obtain ⟨hUnweighted, hWeak⟩ := hConvert lam L u hL hLocal hMeasured hEq
  have hAt := hSmooth lam (Cw * L) u (mul_nonneg hCw₀ hL) hUnweighted
    (fun s φ hφ hφC hφU => hWeak s φ ⟨hφ,hφC,hφU⟩)
  intro s
  obtain ⟨hVsmooth, hVcompact, hVsupport, hVae, hVbound⟩ := hAt s
  refine ⟨hVsmooth, hVcompact, hVsupport, hVae, ?_⟩
  intro x
  calc
    ‖v s x‖ ≤ (Csm * (1 + |lam|)^m) * (Cw * L) := hVbound x
    _ = (C₀ * (1 + |lam|)^m) * L := by dsimp only [C₀]; ring

run_cmd recordBoundary "SAME_WEIGHTED_PAIR_FOURIER_REPRESENTATIVES"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralSmoothEstimate

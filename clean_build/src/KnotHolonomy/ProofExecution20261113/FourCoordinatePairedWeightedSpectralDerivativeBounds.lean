import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralChart
import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedLocalSpectralSmoothEstimate
import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedSpectralInteriorWordRegularity
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSpectralDerivativeBounds

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000


private def b621Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B621:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7a0db84bf7f0_B621_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B621" then
    IO.FS.withFile "B621_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b621Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralDerivativeBounds



set_option linter.unusedTactic false in
theorem original_paired_weighted_spectral_equations_have_all_order_bounds_on_the_same_chart_representatives :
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
          ∃ (r : ℝ) (chi : E4 → ℝ),
            0 < r ∧ Metric.closedBall c r ⊆ O ∧
            ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ O ∧
            (∀ x ∈ Metric.ball c r, chi x = 1) ∧
            ∀ n : ℕ, ∃ (m : ℕ) (C₀ : ℝ), 0 ≤ C₀ ∧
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
                ∀ (word : List (Fin 4)), word.length ≤ n → ∀ x : E4,
                  ‖(word.foldr (fun i g y => fderiv ℝ g y (basis i)) (v s)) x‖ ≤
                    (C₀ * (1 + |lam|) ^ m) * L
 := by
  intro C M μ Act Field Test O c hO hc A B hA hB ell hell hEll w hw hwpos hPair μw
  obtain ⟨R, M₀, Cw, A', B', hR, hM₀, hCw, hClosed, hA', hB', hSmall, hBoundB, hConvert⟩ :=
    FourCoordinatePairedWeightedSpectralChart.original_paired_weighted_spectral_tests_give_same_local_unweighted_equations_and_norm
      O c hO hc A B hA hB ell hell hEll w hw hwpos hPair
  run_tac do liftM (b621Boundary "ACTUAL_ORIGINAL_WEIGHTED_CHART_CONVERSION")
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hSmoothA' (s : Bool) (i : Fin 4) : ContDiff ℝ ∞ (A' s i) ∧ HasCompactSupport (A' s i) :=
    ⟨(hA' s i).1, (hA' s i).2.1⟩
  have hSmoothB' (s : Bool) : ContDiff ℝ ∞ (B' s) ∧ HasCompactSupport (B' s) :=
    ⟨(hB' s).1, (hB' s).2.1⟩
  let A₀ : Bool → Fin 4 → M := fun s i => A s i c
  obtain ⟨chi, _, _, hchi, hchiC, hchiU, hPlateau, _, hBase⟩ :=
    FourCoordinatePairedLocalSpectralSmoothEstimate.original_paired_local_spectral_equations_have_quantitative_smooth_representatives
      c R hR A' B' hSmoothA' hSmoothB' A₀ ell M₀ hell hM₀ hEll hSmall hBoundB r hr hrR
  have hSmallBall : Metric.closedBall c r ⊆ O :=
    (Metric.closedBall_subset_closedBall hrR.le).trans hClosed
  have hchiO : tsupport chi ⊆ O :=
    hchiU.trans (Metric.ball_subset_closedBall.trans hClosed)
  obtain ⟨CF, hCF, hFourier⟩ :=
    FourCoordinateCompactSpectralDerivativeBounds.same_compact_inverse_fourier_representative_recovers_and_bounds_every_finite_derivative
      (tsupport chi) hchiC
  have hWords :=
    FourCoordinatePairedSpectralInteriorWordRegularity.original_local_paired_spectral_cutoff_has_all_words_and_polynomial_l2_bound
      c R hR A' B' hSmoothA' hSmoothB' A₀ ell M₀ hell hM₀ hEll hSmall hBoundB chi hchi hchiC hchiU
  run_tac do liftM (b621Boundary "SAME_RADIUS_CUTOFF_AND_FOURIER_CONSTANT")
  refine ⟨r, chi, hr, hSmallBall, hchi, hchiC, hchiO, hPlateau, ?_⟩
  intro n
  obtain ⟨m, CW, hCW, hAtOrder⟩ := hWords (n + 6)
  have hCW0 : 0 ≤ CW := zero_le_one.trans hCW
  have hCw0 : 0 ≤ Cw := zero_le_one.trans hCw
  let C₀ : ℝ := CF * CW * Cw
  refine ⟨m, C₀, mul_nonneg (mul_nonneg hCF hCW0) hCw0, ?_⟩
  intro lam L u hL hLocal hWeighted hWeak v
  obtain ⟨huL2, huEq⟩ := hConvert lam L u hL hLocal hWeighted hWeak
  have hEq := fun (s : Bool) (phi : Field) (hphi : ContDiff ℝ ∞ phi)
    (hphiC : HasCompactSupport phi) (hphiU : tsupport phi ⊆ Metric.ball c R) =>
      huEq s phi ⟨hphi, hphiC, hphiU⟩
  have hCL : 0 ≤ Cw * L := mul_nonneg hCw0 hL
  have hBaseResult := hBase lam (Cw * L) u hCL huL2 hEq
  obtain ⟨W, hRoot, hWordNorm, hWordWeak⟩ :=
    hAtOrder lam (Cw * L) u hCL huL2 hEq
  let Lwords := (CW * (1 + |lam|) ^ m) * (Cw * L)
  have hLwords : 0 ≤ Lwords :=
    mul_nonneg (mul_nonneg hCW0 (pow_nonneg (by positivity) _)) hCL
  run_tac do liftM (b621Boundary "SAME_FIELDS_AT_ORIGINAL_ORDER_PLUS_SIX")
  intro s
  obtain ⟨hvs, hvc, hvK, hvAE, _⟩ := hBaseResult s
  refine ⟨hvs, hvc, hvK, hvAE, ?_⟩
  obtain ⟨_, _, _, _, hDerivative⟩ :=
    hFourier n Lwords (fun x => chi x • u s x) hLwords
      (by
        intro k
        obtain ⟨_, _, _, hAtK⟩ := hWords k
        obtain ⟨WK, hRootK, hNormK, hWeakK⟩ :=
          hAtK lam (Cw * L) u hCL huL2 hEq
        refine ⟨WK s, hRootK s, ?_, hWeakK s⟩
        intro a ha
        obtain ⟨hMem, hSupport, _⟩ := hNormK s a ha
        exact ⟨hMem, hSupport⟩)
      (W s) (hRoot s) (hWordNorm s) (hWordWeak s)
  run_tac do liftM (b621Boundary "ACTUAL_B620_SAME_INVERSE_FOURIER_DERIVATIVES")
  intro word hword x
  calc
    ‖(word.foldr (fun i g y => fderiv ℝ g y (basis i)) (v s)) x‖ ≤ CF * Lwords :=
      (hDerivative word hword).2.2 x
    _ = (C₀ * (1 + |lam|) ^ m) * L := by dsimp only [C₀, Lwords]; ring

run_cmd b621Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralDerivativeBounds

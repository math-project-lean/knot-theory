import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralChart
import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralDerivativeBounds
import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedClassicalSpectralEquation

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000


private def b623Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B623:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_627009ff236a_B623_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B623" then
    IO.FS.withFile "B623_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b623Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedChartDirac



set_option linter.unusedTactic false in
theorem original_paired_weighted_spectral_representatives_have_all_order_bounds_and_satisfy_the_chart_dirac_square :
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
                (∀ x ∈ Metric.ball c r, Act (A s) (B s) (v s) x = (lam : ℂ) • v (Bool.not s) x) ∧
                (∀ x ∈ Metric.ball c r,
                  Act (A (Bool.not s)) (B (Bool.not s)) (Act (A s) (B s) (v s)) x =
                    ((lam ^ 2 : ℝ) : ℂ) • v s x) ∧
                ∀ (word : List (Fin 4)), word.length ≤ n → ∀ x : E4,
                  ‖(word.foldr (fun i g y => fderiv ℝ g y (basis i)) (v s)) x‖ ≤
                    (C₀ * (1 + |lam|) ^ m) * L
 := by
  intro C M μ Act Field Test O c hO hc A B hA hB ell hell hEll w hw hwpos hPair μw
  obtain ⟨r₀, chi, hr₀, _, hchi, hchiC, hchiO, hPlateau, hOrders⟩ :=
    FourCoordinatePairedWeightedSpectralDerivativeBounds.original_paired_weighted_spectral_equations_have_all_order_bounds_on_the_same_chart_representatives
      O c hO hc A B hA hB ell hell hEll w hw hwpos hPair
  obtain ⟨R, _, _, A', B', hR, _, _, hClosed, hA', hB', _, _, hConvert⟩ :=
    FourCoordinatePairedWeightedSpectralChart.original_paired_weighted_spectral_tests_give_same_local_unweighted_equations_and_norm
      O c hO hc A B hA hB ell hell hEll w hw hwpos hPair
  let r := min r₀ R
  let U := Metric.ball c r
  have hr : 0 < r := lt_min hr₀ hR
  have hr₀' : r ≤ r₀ := min_le_left _ _
  have hR' : r ≤ R := min_le_right _ _
  have hUr₀ : U ⊆ Metric.ball c r₀ := Metric.ball_subset_ball hr₀'
  have hUR : U ⊆ Metric.ball c R := Metric.ball_subset_ball hR'
  have hU : IsOpen U := Metric.isOpen_ball
  have hSmallClosed : Metric.closedBall c r ⊆ O :=
    (Metric.closedBall_subset_closedBall hR').trans hClosed
  have hSmoothA' (s : Bool) (i : Fin 4) : ContDiff ℝ ∞ (A' s i) ∧ HasCompactSupport (A' s i) :=
    ⟨(hA' s i).1, (hA' s i).2.1⟩
  have hSmoothB' (s : Bool) : ContDiff ℝ ∞ (B' s) ∧ HasCompactSupport (B' s) :=
    ⟨(hB' s).1, (hB' s).2.1⟩
  have hActEq (s : Bool) (g : Field) :
      EqOn (Act (A' s) (B' s) g) (Act (A s) (B s) g) U := by
    intro x hx
    have hEqA (i : Fin 4) : A' s i x = A s i x := (hA' s i).2.2 (hUR hx)
    have hEqB : B' s x = B s x := (hB' s).2.2 (hUR hx)
    simp only [Act, hEqA, hEqB]
  run_tac do liftM (b623Boundary "SAME_CUTOFF_AND_COMMON_OPEN_BALL")
  refine ⟨r, chi, hr, hSmallClosed, hchi, hchiC, hchiO, fun x hx => hPlateau x (hUr₀ hx), ?_⟩
  intro n
  obtain ⟨m, C₀, hC₀, hEstimate⟩ := hOrders n
  refine ⟨m, C₀, hC₀, ?_⟩
  intro lam L u hL hLocal hWeighted hWeak v
  have hBounds := hEstimate lam L u hL hLocal hWeighted hWeak
  obtain ⟨_, hLocalEq⟩ := hConvert lam L u hL hLocal hWeighted hWeak
  have hAE (s : Bool) : v s =ᵐ[μ.restrict U] u s :=
    ((hBounds s).2.2.2.1).filter_mono (ae_mono (Measure.restrict_mono_set μ hUr₀))
  obtain ⟨hFirst, hSquare⟩ :=
    FourCoordinatePairedClassicalSpectralEquation.same_smooth_weighted_pair_representatives_satisfy_native_local_dirac_and_its_square
      U hU A' B' hSmoothA' hSmoothB' lam u v (fun s => (hBounds s).1) hAE
        (fun s phi hphi => hLocalEq s phi ⟨hphi.1, hphi.2.1, hphi.2.2.trans hUR⟩)
  run_tac do liftM (b623Boundary "ACTUAL_B622_SAME_REPRESENTATIVES_ON_COMMON_BALL")
  intro s
  obtain ⟨hvs, hvc, hvK, _, hPointwise⟩ := hBounds s
  refine ⟨hvs, hvc, hvK, hAE s, ?_, ?_, hPointwise⟩
  · intro x hx
    exact (hActEq s (v s) hx).symm.trans (hFirst s x hx)
  · intro x hx
    let original := Act (A s) (B s) (v s)
    let extended := Act (A' s) (B' s) (v s)
    have hAt : original x = extended x := (hActEq s (v s) hx).symm
    have hGerm : original =ᶠ[𝓝 x] extended := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hActEq s (v s) hy).symm
    have hF : fderiv ℝ original x = fderiv ℝ extended x := hGerm.fderiv_eq
    calc
      Act (A (Bool.not s)) (B (Bool.not s)) original x =
          Act (A (Bool.not s)) (B (Bool.not s)) extended x := by
        change
          (∑ i : Fin 4, A (Bool.not s) i x (fderiv ℝ original x (basis i))) +
            B (Bool.not s) x (original x) =
          (∑ i : Fin 4, A (Bool.not s) i x (fderiv ℝ extended x (basis i))) +
            B (Bool.not s) x (extended x)
        rw [hF, hAt]
      _ = Act (A' (Bool.not s)) (B' (Bool.not s)) extended x :=
        (hActEq (Bool.not s) extended hx).symm
      _ = ((lam ^ 2 : ℝ) : ℂ) • v s x := hSquare s x hx

run_cmd b623Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedChartDirac

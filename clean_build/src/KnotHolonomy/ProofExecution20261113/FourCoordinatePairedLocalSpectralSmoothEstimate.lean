import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedSpectralInteriorWordRegularity
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSpectralSmoothL2Bound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
set_option debug.skipKernelTC false
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePairedLocalSpectralSmoothEstimate


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B594:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1d1934de2f70_B594_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B594" then
    IO.FS.withFile "B594_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev volume4 : Measure E4 := volume

private abbrev WeakDirection (i : Fin 4) (u v : E4 → Fiber) : Prop :=
  ∀ φ : E4 → Fiber, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x : E4 => inner ℂ (φ x) (v x)) volume4 ∧
    Integrable (fun x : E4 => inner ℂ (fderiv ℝ φ x (basis i)) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (φ x) (v x) ∂volume4) =
      -(∫ x : E4, inner ℂ (fderiv ℝ φ x (basis i)) (u x) ∂volume4)

private theorem compact_cutoff_on_inner_ball (c : E4) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball c R ∧ EqOn χ (fun _ => 1) (Metric.ball c r) := by
  let χ : ContDiffBump c :=
    { rIn := r
      rOut := (r + R) / 2
      rIn_pos := hr
      rIn_lt_rOut := by linarith }
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, ?_, ?_⟩
  · rw [χ.tsupport_eq]
    apply Metric.closedBall_subset_ball
    change (r + R) / 2 < R
    linarith
  · intro x hx
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

run_cmd recordBoundary "COMMON_FIXED_CUTOFF_PLATEAU"

set_option linter.unusedTactic false in
theorem original_paired_local_spectral_equations_have_quantitative_smooth_representatives :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let F := C →L[ℂ] C;
  let μ : Measure E4 := volume;
  let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
  let adj := fun (A : Fin 4 → E4 → F) (B : E4 → F) (φ : E4 → C) (x : E4) =>
    -(∑ i : Fin 4, d (fun y : E4 => (A i y).adjoint (φ y)) i x) + (B x).adjoint (φ x);
  let Word := List (Fin 4);
  let Field := E4 → C;
  let LocalEqn := fun (U : Set E4) (A : Fin 4 → E4 → F) (B : E4 → F) (u f : Field) =>
    ∀ phi : Field, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x : E4 => inner ℂ (phi x) (f x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (adj A B phi x) (u x)) μ ∧
      (∫ x : E4, inner ℂ (phi x) (f x) ∂μ) =
        ∫ x : E4, inner ℂ (adj A B phi x) (u x) ∂μ;
  ∀ (c : E4) (R : ℝ), 0 < R →
  let U := Metric.ball c R;
  ∀ (A : Bool → Fin 4 → E4 → F) (B : Bool → E4 → F),
    (∀ (s : Bool) (i : Fin 4), ContDiff ℝ ∞ (A s i) ∧ HasCompactSupport (A s i)) →
    (∀ s : Bool, ContDiff ℝ ∞ (B s) ∧ HasCompactSupport (B s)) →
    ∀ (A₀ : Bool → Fin 4 → F) (ellipticity M : ℝ),
      0 < ellipticity → 0 ≤ M →
      (∀ (s : Bool) (xi : E4) (z : C),
        ellipticity * (∑ i : Fin 4, (xi i) ^ 2) * ‖z‖ ^ 2 ≤
          ‖∑ i : Fin 4, xi i • A₀ s i z‖ ^ 2) →
      (∀ (s : Bool) (x : E4), x ∈ U → (∑ i : Fin 4, ‖A s i x - A₀ s i‖ ^ 2) ≤ ellipticity / 4) →
      (∀ (s : Bool) (x : E4), x ∈ U → ‖B s x‖ ≤ M) →
      ∀ r : ℝ, 0 < r → r < R →
        ∃ (chi : E4 → ℝ) (m : ℕ) (C₀ : ℝ),
          ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ U ∧
          (∀ x ∈ Metric.ball c r, chi x = 1) ∧ 0 ≤ C₀ ∧
          ∀ (lam L : ℝ) (u : Bool → Field), 0 ≤ L →
            (∀ s : Bool, ∃ h : MemLp (u s) 2 (μ.restrict U), ‖h.toLp (u s)‖ ≤ L) →
            (∀ s : Bool, LocalEqn U (A s) (B s) (u s)
              (fun x : E4 => (lam : ℂ) • u (Bool.not s) x)) →
            let v := fun (s : Bool) => 𝓕⁻ (𝓕 (fun x : E4 => chi x • u s x));
            ∀ s : Bool,
              ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s) ∧ tsupport (v s) ⊆ tsupport chi ∧
              v s =ᵐ[μ.restrict (Metric.ball c r)] u s ∧
              ∀ x : E4, ‖v s x‖ ≤ (C₀ * (1 + |lam|) ^ m) * L := by

  intro C F μ d adj Word Field LocalEqn c R hR U A B hA hB A₀ ell M hEll hM
    hSymbol hClose hLower r hr hrR
  obtain ⟨chi, hSmoothChi, hCompactChi, hChiU, hOne⟩ := compact_cutoff_on_inner_ball c hr hrR
  let K := tsupport chi
  have hK : IsCompact K := hCompactChi
  have hWord :=
    FourCoordinatePairedSpectralInteriorWordRegularity.original_local_paired_spectral_cutoff_has_all_words_and_polynomial_l2_bound
      c R hR A B hA hB A₀ ell M hEll hM hSymbol hClose hLower chi hSmoothChi hCompactChi hChiU
  obtain ⟨m, Cword, hCword, hAtSix⟩ := hWord 6
  obtain ⟨Cfold, hCfold, hFourier⟩ :=
    FourCoordinateCompactSpectralSmoothL2Bound.same_compact_inverse_fourier_representative_is_bounded_by_actual_l2_words
      K hK
  let C₀ := Cfold * Cword
  have hCword₀ : 0 ≤ Cword := zero_le_one.trans hCword
  refine ⟨chi, m, C₀, hSmoothChi, hCompactChi, hChiU, fun x hx => hOne hx,
    mul_nonneg hCfold hCword₀, ?_⟩
  intro lam L u hL hLp hEq v
  let cut (s : Bool) : Field := fun x => chi x • u s x
  let Lsix := (Cword * (1 + |lam|) ^ m) * L
  have hLsix : 0 ≤ Lsix :=
    mul_nonneg (mul_nonneg hCword₀ (pow_nonneg (by positivity : 0 ≤ 1 + |lam|) _)) hL
  obtain ⟨W, hWbase, hWbound, hWdiff⟩ := hAtSix lam L u hL hLp hEq
  have allOrders (s : Bool) (n : ℕ) :
      ∃ V : List (Fin 4) → Field, V [] = cut s ∧
        (∀ w : List (Fin 4), w.length ≤ n →
          MemLp (V w) 2 μ ∧ Function.support (V w) ⊆ K) ∧
        (∀ (w : List (Fin 4)) (i : Fin 4), w.length < n →
          WeakDirection i (V w) (V (i :: w))) := by
    obtain ⟨_, _, _, hAtOrder⟩ := hWord n
    obtain ⟨V, hVbase, hVbound, hVdiff⟩ := hAtOrder lam L u hL hLp hEq
    refine ⟨V s, hVbase s, ?_, hVdiff s⟩
    intro w hw
    obtain ⟨hmem, hsupp, _⟩ := hVbound s w hw
    exact ⟨hmem, hsupp⟩
  have sixthOrder (s : Bool) :
      ∃ V : List (Fin 4) → Field, V [] = cut s ∧
        (∀ w : List (Fin 4), w.length ≤ 6 →
          ∃ hmem : MemLp (V w) 2 μ, Function.support (V w) ⊆ K ∧ ‖hmem.toLp (V w)‖ ≤ Lsix) ∧
        (∀ (w : List (Fin 4)) (i : Fin 4), w.length < 6 →
          WeakDirection i (V w) (V (i :: w))) :=
    ⟨W s, hWbase s, hWbound s, hWdiff s⟩
  run_tac do
    liftM (recordBoundary "ACTUAL_B587_BOTH_WORD_TABLES_FROM_SAME_CUTOFF")
  intro s
  obtain ⟨hVsmooth, hVeq, hVsupport, hVbound⟩ :=
    hFourier Lsix (cut s) hLsix (allOrders s) (sixthOrder s)
  have hTop : tsupport (v s) ⊆ K := closure_minimal hVsupport isClosed_closure
  have hVcompact : HasCompactSupport (v s) := hK.of_isClosed_subset isClosed_closure hTop
  refine ⟨hVsmooth, hVcompact, hTop, ?_, ?_⟩
  · have hRestrict : v s =ᵐ[μ.restrict (Metric.ball c r)] cut s := hVeq.restrict
    have hMem : ∀ᵐ x ∂μ.restrict (Metric.ball c r), x ∈ Metric.ball c r :=
      ae_restrict_mem Metric.isOpen_ball.measurableSet
    filter_upwards [hRestrict, hMem] with x hx hxr
    rw [hx]
    change chi x • u s x = u s x
    rw [hOne hxr, one_smul]
  · intro x
    calc
      ‖v s x‖ ≤ Cfold * Lsix := hVbound x
      _ = (C₀ * (1 + |lam|)^m) * L := by dsimp only [C₀, Lsix]; ring

run_cmd recordBoundary "BOTH_EXACT_SMOOTH_CUTOFF_REPRESENTATIVES_AND_POLYNOMIAL_BOUND"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePairedLocalSpectralSmoothEstimate

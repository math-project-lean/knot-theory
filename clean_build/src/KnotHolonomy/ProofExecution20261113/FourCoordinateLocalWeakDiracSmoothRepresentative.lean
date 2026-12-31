import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDerivativeFourierMoments
import KnotHolonomy.ProofExecution20261113.FourCoordinateFourierSmoothRepresentative
import KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakDiracKernelWordRegularity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakDiracSmoothRepresentative

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B428:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_79c828de711c_B428_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B428" then
    IO.FS.withFile "B428_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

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

run_cmd recordBoundary "EXACT_INNER_BALL_PLATEAU_COMPACT_CUTOFF"

private theorem smooth_representative_from_cutoff_moments
    {c : E4} {r R : ℝ} {χ : E4 → ℝ} {u : E4 → EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hχ : HasCompactSupport χ) (hχU : tsupport χ ⊆ Metric.ball c R)
    (hχone : EqOn χ (fun _ => 1) (Metric.ball c r))
    (hvSupport : Function.support (fun x => χ x • u x) ⊆ tsupport χ)
    (hvL1 : Integrable (fun x => χ x • u x) (volume : Measure E4))
    (hvMoments : ∀ n : ℕ,
      Integrable (fun ξ : E4 => ‖ξ‖ ^ n * ‖(𝓕 (fun x => χ x • u x)) ξ‖)
        (volume : Measure E4)) :
    ∃ w : E4 → EuclideanSpace ℂ (Fin 2 × Fin 2),
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Metric.ball c R ∧
        w =ᵐ[(volume : Measure E4).restrict (Metric.ball c r)] u := by
  let v : E4 → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun x => χ x • u x
  let w := 𝓕⁻ (𝓕 v)
  have hRep :
      ContDiff ℝ ∞ w ∧ w =ᵐ[(volume : Measure E4)] v ∧
        Function.support w ⊆ tsupport χ :=
    FourCoordinateFourierSmoothRepresentative.original_fourier_inverse_smooth_compact_representative
      (tsupport χ) v hχ hvSupport hvL1 hvMoments
  obtain ⟨hwSmooth, hwAE, hwSupport⟩ := hRep
  have hTop : tsupport w ⊆ tsupport χ :=
    closure_minimal hwSupport isClosed_closure
  have hCompact : HasCompactSupport w := hχ.of_isClosed_subset isClosed_closure hTop
  refine ⟨w, hwSmooth, hCompact, hTop.trans hχU, ?_⟩
  have hwa : w =ᵐ[(volume : Measure E4).restrict (Metric.ball c r)] v := hwAE.restrict
  have hmem : ∀ᵐ x ∂(volume : Measure E4).restrict (Metric.ball c r),
      x ∈ Metric.ball c r :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  filter_upwards [hwa, hmem] with x hx hxr
  rw [hx]
  change χ x • u x = u x
  rw [hχone hxr, one_smul]

run_cmd recordBoundary "FOURIER_REPRESENTATIVE_AND_RESTRICTED_AE_READY"

theorem original_local_weak_dirac_kernel_smooth_representative :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let F := C →L[ℂ] C;
  let μ : Measure E4 := volume;
  let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
  let adj := fun (A : Fin 4 → E4 → F) (B : E4 → F) (φ : E4 → C) (x : E4) =>
    -(∑ i : Fin 4, d (fun y : E4 => (A i y).adjoint (φ y)) i x) + (B x).adjoint (φ x);
  ∀ (c : E4) (R : ℝ), 0 < R →
  let U := Metric.ball c R;
  ∀ (A : Fin 4 → E4 → F) (B : E4 → F),
    (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    ContDiff ℝ ∞ B → HasCompactSupport B →
  ∀ (A₀ : Fin 4 → F) (ellipticity M : ℝ),
    0 < ellipticity → 0 ≤ M →
    (∀ (ξ : E4) (z : C), ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖z‖ ^ 2 ≤
      ‖∑ i : Fin 4, ξ i • A₀ i z‖ ^ 2) →
    (∀ x : E4, x ∈ U → (∑ i : Fin 4, ‖A i x - A₀ i‖ ^ 2) ≤ ellipticity / 4) →
    (∀ x : E4, x ∈ U → ‖B x‖ ≤ M) →
  ∀ u : E4 → C,
    (∀ K : Set E4, IsCompact K → K ⊆ U → MemLp u 2 (μ.restrict K)) →
    (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x : E4 => inner ℂ (adj A B φ x) (u x)) μ ∧
        (∫ x : E4, inner ℂ (adj A B φ x) (u x) ∂μ) = 0) →
  ∀ r : ℝ, 0 < r → r < R →
    ∃ w : E4 → C,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ U ∧
      w =ᵐ[μ.restrict (Metric.ball c r)] u := by
  dsimp only
  intro c R hR A B hA hB hBcompact A₀ ellipticity M hellipticity hM
    helliptic hAclose hBbound u hu hweak r hr hrR
  obtain ⟨χ, hχsmooth, hχcompact, hχU, hχone⟩ :=
    compact_cutoff_on_inner_ball c hr hrR
  let v : E4 → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun x => χ x • u x
  have hWord :=
    FourCoordinateLocalWeakDiracKernelWordRegularity.original_local_weak_dirac_kernel_cutoff_all_l2_orders
      c R hR A B hA hB hBcompact A₀ ellipticity M hellipticity hM helliptic hAclose hBbound
      u hu hweak χ hχsmooth hχcompact hχU
  obtain ⟨Vzero, hVzero, hVbound, _⟩ := hWord 0
  have hvData := hVbound [] (by simp)
  rw [hVzero] at hvData
  obtain ⟨hvMemLp, hvSupport⟩ := hvData
  obtain ⟨hvL1, hvMoments⟩ :=
    FourCoordinateCompactWeakDerivativeFourierMoments.original_compact_weak_derivative_fourier_all_moments
      (tsupport χ) v hχcompact hvSupport hvMemLp hWord
  exact smooth_representative_from_cutoff_moments hχcompact hχU hχone hvSupport hvL1 hvMoments

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakDiracSmoothRepresentative

import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateLocalEllipticEnergy

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Set Filter MeasureTheory
open scoped BigOperators ContDiff MeasureTheory _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateDiracFreezingNeighborhood

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B306:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_233f8330b891_B306_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B306" then
    IO.FS.withFile "B306_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)

private theorem exists_small_coefficient_ball (U : Set E4) (x₀ : E4)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (A : Fin 4 → E4 → Coordinates →L[ℂ] Coordinates)
    (B : E4 → Coordinates →L[ℂ] Coordinates) (ellipticity : ℝ) (hEll : 0 < ellipticity)
    (hA : ∀ i : Fin 4, ContinuousOn (A i) U) (hB : ContinuousOn B U) :
    ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧ Metric.closedBall x₀ r ⊆ U ∧
      (∀ x : E4, x ∈ Metric.closedBall x₀ r →
        (∑ i : Fin 4, ‖A i x - A i x₀‖ ^ 2) ≤ ellipticity / 4 ∧ ‖B x‖ ≤ M) := by
  let variation (x : E4) : ℝ := ∑ i : Fin 4, ‖A i x - A i x₀‖ ^ 2
  let M : ℝ := ‖B x₀‖ + 1
  have hVariationOn : ContinuousOn variation U :=
    continuousOn_finsetSum Finset.univ fun i _ => ((hA i).sub continuousOn_const).norm.pow 2
  have hVariationAt : ContinuousAt variation x₀ := hVariationOn.continuousAt (hU.mem_nhds hx₀)
  have hVariationCenter : variation x₀ = 0 := by simp [variation]
  have hVariationNear : ∀ᶠ x in 𝓝 x₀, variation x < ellipticity / 4 :=
    hVariationAt.eventually_lt (continuousAt_const (y := ellipticity / 4))
      (by rw [hVariationCenter]; exact div_pos hEll (by norm_num))
  have hLowerNear : ∀ᶠ x in 𝓝 x₀, ‖B x‖ < M :=
    ((hB.continuousAt (hU.mem_nhds hx₀)).norm).eventually_lt
      (continuousAt_const (y := M)) (by dsimp [M]; linarith)
  have hNeighborhood : {x : E4 | x ∈ U ∧ variation x < ellipticity / 4 ∧ ‖B x‖ < M} ∈ 𝓝 x₀ := by
    filter_upwards [hU.mem_nhds hx₀, hVariationNear, hLowerNear] with x hx hVariation hLower
    exact ⟨hx, hVariation, hLower⟩
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.1 hNeighborhood
  let r : ℝ := δ / 2
  have hClosed : Metric.closedBall x₀ r ⊆
      {x : E4 | x ∈ U ∧ variation x < ellipticity / 4 ∧ ‖B x‖ < M} :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hBall
  refine ⟨r, M, by dsimp [r]; positivity, by dsimp [M]; positivity, ?_, ?_⟩
  · exact fun _ hx => (hClosed hx).1
  · intro x hx
    have h := hClosed hx
    exact ⟨h.2.1.le, h.2.2.le⟩

run_cmd recordBoundary "ACTUAL_CLOSED_BALL_CONTAINMENT_AND_COEFFICIENT_BOUNDS_END"

theorem exists_actual_small_coefficient_neighborhood_with_energy_estimate :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    ∀ (U : Set E4), IsOpen U → ∀ x₀ : E4, x₀ ∈ U →
    ∀ (A : Fin 4 → E4 → C →L[ℂ] C) (B : E4 → C →L[ℂ] C) (ellipticity : ℝ),
      0 < ellipticity → (∀ i : Fin 4, ContinuousOn (A i) U) → ContinuousOn B U →
      (∀ (ξ : E4) (v : C), ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 ≤
        ‖∑ i : Fin 4, ξ i • A i x₀ v‖ ^ 2) →
      ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧ Metric.closedBall x₀ r ⊆ U ∧
        (∀ x : E4, x ∈ Metric.closedBall x₀ r →
          (∑ i : Fin 4, ‖A i x - A i x₀‖ ^ 2) ≤ ellipticity / 4 ∧ ‖B x‖ ≤ M) ∧
        ∀ f : E4 → C, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Metric.ball x₀ r →
          let P := fun x : E4 => (∑ i : Fin 4, A i x (fderiv ℝ f x (basis i))) + B x (f x);
          Integrable (fun x : E4 => ‖P x‖ ^ 2) volume ∧
          (Real.sqrt ellipticity / 2) *
              Real.sqrt (∑ i : Fin 4, ∫ x : E4, ‖fderiv ℝ f x (basis i)‖ ^ 2) ≤
            Real.sqrt (∫ x : E4, ‖P x‖ ^ 2) + M * Real.sqrt (∫ x : E4, ‖f x‖ ^ 2) := by
  intro C U hU x₀ hx₀ A B ellipticity hEll hA hB hSymbol
  obtain ⟨r, M, hr, hM, hClosed, hLocal⟩ :=
    exists_small_coefficient_ball U x₀ hU hx₀ A B ellipticity hEll hA hB
  have hOpenSubset : Metric.ball x₀ r ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  refine ⟨r, M, hr, hM, hClosed, hLocal, ?_⟩
  exact FourCoordinateLocalEllipticEnergy.local_frozen_symbol_gradient_bound
    (Metric.ball x₀ r) Metric.isOpen_ball A (fun i => A i x₀) B ellipticity M hEll hM
    (fun i => (hA i).mono hOpenSubset) (hB.mono hOpenSubset) hSymbol
    (fun x hx => (hLocal x (Metric.ball_subset_closedBall hx)).1)
    (fun x hx => (hLocal x (Metric.ball_subset_closedBall hx)).2)

run_cmd recordBoundary "ACTUAL_B295_NEIGHBORHOOD_ENERGY_END"

end KnotHolonomy.ProofExecution20261113.FourCoordinateDiracFreezingNeighborhood

run_cmd IO.eprintln "B306:SOURCE_EOF:NOT_PASS"

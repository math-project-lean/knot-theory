import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierUniformError
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollificationCompactImages
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.CompleteSeparated

noncomputable section

open Set Function Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff _root_.Topology MeasureTheory ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4FourCoordinateLocalSmoothRellich

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B387:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem cover_scale (M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r) :
    let ε := r / (2 * (M + 1))
    0 < ε ∧ ε * M < r / 2 := by
  intro ε
  have hMpos : 0 < M + 1 := by linarith
  have hε : 0 < ε := div_pos hr (mul_pos (by norm_num) hMpos)
  have hScale : ε * (M + 1) = r / 2 := by
    change r / (2 * (M + 1)) * (M + 1) = r / 2
    field_simp [hMpos.ne']
    <;> ring
  exact ⟨hε, (mul_lt_mul_of_pos_left (by linarith : M < M + 1) hε).trans_eq hScale⟩

run_cmd recordBoundary "POSITIVE_SMOOTHING_SCALE_END"

theorem actual_four_coordinate_supported_smooth_rellich :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let μ : Measure E4 := volume;
  let H := Lp C 2 μ;
  ∀ (K : Set E4) (M₀ M₁ : ℝ), IsCompact K → 0 ≤ M₀ → 0 ≤ M₁ →
    let A := { v : H | ∃ (u : E4 → C) (hu : MemLp u 2 μ),
      ContDiff ℝ ∞ u ∧ Function.support u ⊆ K ∧
      ‖hu.toLp u‖ ≤ M₀ ∧
      Real.sqrt (∫ x : E4, ‖fderiv ℝ u x‖ ^ 2 ∂μ) ≤ M₁ ∧
      v = hu.toLp u };
    TotallyBounded A ∧ IsCompact (closure A) := by
  intro C μ H K M₀ M₁ hK hM₀ hM₁ A
  obtain ⟨k, T, hk, hkSupp, _, _, _, hT, hTCont, _, _, _, hError⟩ :=
    S4FourCoordinateL2MollifierUniformError.actual_four_coordinate_mollification_uniform_l2_error
  have hTot : TotallyBounded A := by
    apply Metric.totallyBounded_iff.mpr
    intro r hr
    let ε := r / (2 * (M₁ + 1))
    obtain ⟨hε, hSmall⟩ := cover_scale M₁ r hM₁ hr
    let B : Set H := {v | ∃ (u : E4 → C) (hu : MemLp u 2 μ),
      Function.support u ⊆ K ∧ ‖hu.toLp u‖ ≤ M₀ ∧
      v = ∫ z : E4, k z • T (ε • z) (hu.toLp u) ∂μ}
    have hTB : TotallyBounded B :=
      S4FourCoordinateL2MollificationCompactImages.actual_four_coordinate_mollification_totally_bounded
        k T hk hkSupp.le hT hTCont K ε M₀ hK hε hM₀
    obtain ⟨F, hFinite, hCover⟩ := Metric.totallyBounded_iff.mp hTB (r / 2) (half_pos hr)
    refine ⟨F, hFinite, ?_⟩
    rintro _ ⟨u, hu, huSmooth, huSupport, huNorm, huDeriv, rfl⟩
    let w : H := ∫ z : E4, k z • T (ε • z) (hu.toLp u) ∂μ
    have hwB : w ∈ B := ⟨u, hu, huSupport, huNorm, rfl⟩
    have huCompact : HasCompactSupport u := hK.closure_of_subset huSupport
    have hApprox := (hError u hu huSmooth huCompact).2.2 ε
    have hClose : dist (hu.toLp u) w < r / 2 := by
      rw [dist_comm, dist_eq_norm]
      change ‖w - hu.toLp u‖ < r / 2
      have hLe : ‖w - hu.toLp u‖ ≤ ε * M₁ := by
        rw [abs_of_pos hε] at hApprox
        exact hApprox.trans (mul_le_mul_of_nonneg_left huDeriv hε.le)
      exact hLe.trans_lt hSmall
    obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp (hCover hwB)
    have hwClose : dist w c < r / 2 := Metric.mem_ball.mp hwc
    refine Set.mem_iUnion₂.mpr ⟨c, hc, Metric.mem_ball.mpr ?_⟩
    exact (dist_triangle (hu.toLp u) w c).trans_lt
      ((add_lt_add hClose hwClose).trans_eq (add_halves r))
  exact ⟨hTot, (totallyBounded_closure.mpr hTot).isCompact_of_isClosed isClosed_closure⟩

run_cmd recordBoundary "EXACT_SUPPORTED_SMOOTH_RELLICH_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FourCoordinateLocalSmoothRellich

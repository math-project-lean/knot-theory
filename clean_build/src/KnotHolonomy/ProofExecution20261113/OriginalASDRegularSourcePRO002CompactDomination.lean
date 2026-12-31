import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

noncomputable section
open Set Filter Function Metric
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactDomination

/-- A bounded map is compact when each positive remainder is controlled by a
compact read on its same source. This uses no measurability of a matrix field. -/
theorem compact_of_arbitrarily_small_remainder
    {X Y H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : X →L[ℝ] Y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (J : X →L[ℝ] H) (C : ℝ),
      IsCompactOperator (J : X → H) ∧ 0 ≤ C ∧
      ∀ x : X, ‖D x‖ ≤ C * ‖J x‖ + ε * ‖x‖) :
    IsCompactOperator (D : X → Y) := by
  classical
  suffices hb : TotallyBounded (D '' closedBall 0 1) by
    exact (isCompactOperator_iff_isCompact_closure_image_closedBall
      D.toLinearMap zero_lt_one).mpr (hb.closure.isCompact_of_isClosed isClosed_closure)
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨J, C, hJ, hC, hbound⟩ := h (ε / 8) (by positivity)
  have hCp : 0 < C + 1 := by linarith
  let δ : ℝ := ε / (4 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcompact := IsCompactOperator.isCompact_closure_image_closedBall
    (f := J.toLinearMap) hJ 1
  have htotal : TotallyBounded (J '' closedBall 0 1) :=
    hcompact.totallyBounded.subset subset_closure
  obtain ⟨t, htSub, htFinite, htCover⟩ :=
    Metric.finite_approx_of_totallyBounded htotal δ hδ
  letI : Fintype t := htFinite.fintype
  have hpre (z : t) : ∃ x : X, x ∈ closedBall 0 1 ∧ J x = z.val := htSub z.property
  let pick (z : t) : X := Classical.choose (hpre z)
  have hpick (z : t) : pick z ∈ closedBall 0 1 ∧ J (pick z) = z.val :=
    Classical.choose_spec (hpre z)
  refine ⟨Set.range (fun z : t => D (pick z)), Set.finite_range _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hc := htCover (show J x ∈ J '' closedBall 0 1 from ⟨x, hx, rfl⟩)
  simp only [Set.mem_iUnion] at hc
  obtain ⟨z, hz, hdist⟩ := hc
  let zz : t := ⟨z, hz⟩
  have hpx : ‖x - pick zz‖ ≤ 2 := by
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hy' : ‖pick zz‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using (hpick zz).1
    exact (norm_sub_le x (pick zz)).trans (by linarith)
  have hJdist : ‖J (x - pick zz)‖ < δ := by
    simpa only [map_sub, (hpick zz).2, mem_ball, dist_eq_norm, zz] using hdist
  have hCJ : C * ‖J (x - pick zz)‖ < ε / 4 := by
    have hlt := mul_lt_mul_of_pos_left hJdist hCp
    have hid : (C + 1) * δ = ε / 4 := by
      dsimp [δ]
      field_simp
    rw [hid] at hlt
    exact lt_of_le_of_lt (by nlinarith [norm_nonneg (J (x - pick zz))]) hlt
  have hDdist : dist (D x) (D (pick zz)) < ε := by
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖D (x - pick zz)‖ ≤ C * ‖J (x - pick zz)‖ + (ε / 8) * ‖x - pick zz‖ :=
        hbound _
      _ < ε := by
        have hsmall := mul_le_mul_of_nonneg_left hpx (show 0 ≤ ε / 8 by positivity)
        linarith
  simp only [Set.mem_iUnion, Set.mem_range]
  exact ⟨D (pick zz), ⟨zz, rfl⟩, hDdist⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactDomination

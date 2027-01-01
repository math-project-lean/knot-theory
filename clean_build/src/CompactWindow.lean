import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import ChartPulse

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1050000

open Set Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart

theorem rect_norm_toPlane (v : Rect) : ‖(WithLp.toLp 2 v : Plane)‖ ≤ 2 * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ j : Fin 4, ‖v j‖ ^ 2) ≤ (2 * ‖v‖) ^ 2
  calc
    _ ≤ ∑ _j : Fin 4, ‖v‖ ^ 2 :=
      Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring

theorem rect_norm_ofPlane (x : Plane) : ‖x.ofLp‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro j
  change ‖x j‖ ≤ ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ j)

theorem compact_window (U : Set Plane) (hu : IsOpen U) (K : Set Plane) (hk : IsCompact K)
    (hku : K ⊆ U) (R : Plane → Frame4)
    (hr : ContinuousOn (fun y => (R y).toContinuousLinearMap) U) :
    ∃ (V : Set Plane) (L : Set Plane) (a : ℝ) (η : Plane → ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ IsCompact L ∧ L ⊆ U ∧ K ⊆ L ∧ 0 < a ∧
      ContDiff ℝ ∞ η ∧ EqOn η (fun _ => 1) (Metric.ball 0 a) ∧
      tsupport η ⊆ Metric.closedBall 0 (2 * a) ∧
      (∀ y ∈ V, ∀ z ∈ Metric.closedBall 0 (4 * a), y + R y z ∈ U) ∧
      (∀ y ∈ K, ∀ z ∈ Metric.closedBall 0 (2 * a), y + R y z ∈ L) := by
  obtain ⟨δ, hδ, hδU⟩ := hk.exists_cthickening_subset_open hu hku
  let V := Metric.thickening (δ / 2) K
  let L := Metric.cthickening δ K
  have hKV : K ⊆ V := Metric.self_subset_thickening (half_pos hδ) K
  have hKL : K ⊆ L := Metric.self_subset_cthickening K
  have hVL : V ⊆ L := Metric.thickening_subset_cthickening_of_le (by linarith) K
  have hLU : L ⊆ U := hδU
  have hLc : IsCompact L := hk.cthickening
  obtain ⟨B₀, hB₀⟩ := hLc.exists_bound_of_continuousOn (hr.mono hLU)
  let B := max B₀ 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let a := δ / (8 * B)
  have ha : 0 < a := div_pos hδ (mul_pos (by norm_num) hB)
  have hScale : B * (4 * a) = δ / 2 := by
    dsimp only [a]
    field_simp [ne_of_gt hB] <;> ring
  let bump : ContDiffBump (0 : Plane) := ⟨a, 2 * a, ha, by linarith⟩
  have hShift (y : Plane) (hy : y ∈ L) (z : Plane) (hz : z ∈ Metric.closedBall 0 (4 * a)) :
      dist (y + R y z) y ≤ δ / 2 := by
    have hzNorm : ‖z‖ ≤ 4 * a := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hRBound : ‖(R y).toContinuousLinearMap‖ ≤ B := (hB₀ y hy).trans (le_max_left _ _)
    rw [dist_eq_norm, add_sub_cancel_left]
    calc
      ‖R y z‖ ≤ ‖(R y).toContinuousLinearMap‖ * ‖z‖ :=
        (R y).toContinuousLinearMap.le_opNorm z
      _ ≤ B * (4 * a) := mul_le_mul hRBound hzNorm (norm_nonneg z) hB.le
      _ = δ / 2 := hScale
  refine ⟨V, L, a, (bump : Plane → ℝ), Metric.isOpen_thickening, hKV, hVL.trans hLU, hLc,
    hLU, hKL, ha, bump.contDiff, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  · exact (show tsupport (bump : Plane → ℝ) = Metric.closedBall 0 (2 * a) from bump.tsupport_eq).le
  · intro y hy z hz
    obtain ⟨k, hkK, hkDist⟩ := Metric.mem_thickening_iff.mp hy
    apply hLU
    refine Metric.mem_cthickening_of_dist_le (y + R y z) k δ K hkK ?_
    calc
      _ ≤ dist (y + R y z) y + dist y k := dist_triangle _ _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add (hShift y (hVL hy) z hz) hkDist.le
      _ = δ := by ring
  · intro y hy z hz
    have hz' : z ∈ Metric.closedBall 0 (4 * a) :=
      Metric.closedBall_subset_closedBall (by linarith only [ha]) hz
    refine Metric.mem_cthickening_of_dist_le (y + R y z) y δ K hy ?_
    exact (hShift y (hKL hy) z hz').trans (by linarith only [hδ])

#print axioms rect_norm_toPlane
#print axioms rect_norm_ofPlane
#print axioms compact_window

end Knot036.Chart
end

import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Set Function Metric Filter
open scoped InnerProductSpace BigOperators ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualSmoothCapPartition

theorem the_same_unit_ball_p3_sphere_has_its_actual_smooth_cap_partition :
let E4 := S4StereographicMetric.E4
  let S := ↥(Metric.sphere (0 : E4) 1)
  let I := Fin 4 × Bool
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let signed := fun (j : I) (x : E4) => (if j.2 then (1 : ℝ) else -1) * x j.1
  let b := fun (j : I) (x : E4) => expNegInvGlue (signed j x - 1 / 3)
  let den := fun (x : E4) => (∑ j : I, b j x) + (‖x‖ ^ 2 - 1) ^ 2
  let w := fun (j : I) (x : E4) => b j x / den x
  (∀ x : E4, 0 < den x) ∧ (∀ j : I, ContDiff ℝ ∞ (w j)) ∧
  (∀ x : E4, ∀ j : I, w j x ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ q : S, ∑ j : I, w j (q : E4) = 1) ∧
  (∀ j : I, tsupport (w j) ⊆ {x : E4 | 1 / 3 ≤ signed j x}) ∧
  (∀ (j : I) (x y : S), dS x y < 1 / 16 →
    ((x : E4) ∈ tsupport (w j) ∨ (y : E4) ∈ tsupport (w j)) →
    1 / 4 < signed j (x : E4) ∧ 1 / 4 < signed j (y : E4)) ∧
  ∃ L : ℝ, 0 ≤ L ∧ ∀ (j : I) (x y : S),
    |w j (y : E4) - w j (x : E4)| ≤ L * dS x y := by
  intro E4 S I dS signed b den w
  have norm_one (q : S) : ‖(q : E4)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using q.property
  have sphere_dist_zero (q : S) : dS q q = 0 := by
    change Real.arccos (inner ℝ (q : E4) (q : E4)) = 0
    rw [real_inner_self_eq_norm_sq, norm_one q, one_pow, Real.arccos_one]
  have chord_le (x y : S) : dist (x : E4) (y : E4) ≤ dS x y :=
    OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel.the_same_original_sphere_trace_has_its_actual_chord_cap_kernel.1 x y
  have large_coordinate (q : S) : ∃ j : I, (1 / 2 : ℝ) ≤ signed j (q : E4) := by
    have hNear : dS q q < 1 / 4 := by rw [sphere_dist_zero]; norm_num
    obtain ⟨i, s, h, _, _⟩ := KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps.the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps.2.2.2.2.2 q q hNear
    exact ⟨(i, s), h⟩
  have signed_smooth (j : I) : ContDiff ℝ ∞ (signed j) := by
    have h : ContDiff ℝ ∞ (fun x : E4 => x j.1) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) j.1).contDiff
    exact contDiff_const.mul h
  have bump_smooth (j : I) : ContDiff ℝ ∞ (b j) :=
    expNegInvGlue.contDiff.comp ((signed_smooth j).sub contDiff_const)
  have bump_nonneg (j : I) (x : E4) : 0 ≤ b j x := expNegInvGlue.nonneg _
  have bump_le_sum (j : I) (x : E4) : b j x ≤ ∑ k : I, b k x :=
    Finset.single_le_sum (fun k _ => bump_nonneg k x) (Finset.mem_univ j)
  have denominator_pos (x : E4) : 0 < den x := by
    change 0 < (∑ j : I, b j x) + (‖x‖ ^ 2 - 1) ^ 2
    by_cases hNorm : ‖x‖ = 1
    · let q : S := ⟨x, by simpa only [Metric.mem_sphere, dist_zero_right] using hNorm⟩
      obtain ⟨j, hj⟩ := large_coordinate q
      have hPos : 0 < b j x := expNegInvGlue.pos_of_pos (by
        exact sub_pos.mpr ((by norm_num : (1 / 3 : ℝ) < 1 / 2).trans_le hj))
      exact add_pos_of_pos_of_nonneg (hPos.trans_le (bump_le_sum j x)) (sq_nonneg _)
    · have hsq : ‖x‖ ^ 2 ≠ 1 := by
        intro h
        have h' : ‖x‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa only [one_pow] using h
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h' | h'
        · exact hNorm h'
        · linarith [norm_nonneg x]
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => bump_nonneg j x)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hsq))
  have denominator_smooth : ContDiff ℝ ∞ den := by
    have hSum : ContDiff ℝ ∞ (fun x : E4 => ∑ j : I, b j x) :=
      ContDiff.sum (fun j _ => bump_smooth j)
    have hNorm : ContDiff ℝ ∞ (fun x : E4 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    exact hSum.add ((hNorm.sub contDiff_const).pow 2)
  have weight_smooth (j : I) : ContDiff ℝ ∞ (w j) :=
    (bump_smooth j).div denominator_smooth (fun x => (denominator_pos x).ne')
  have weight_bounded (x : E4) (j : I) : w j x ∈ Set.Icc (0 : ℝ) 1 := by
    change 0 ≤ b j x / den x ∧ b j x / den x ≤ 1
    refine ⟨div_nonneg (bump_nonneg j x) (denominator_pos x).le, (div_le_one (denominator_pos x)).2 ?_⟩
    exact (bump_le_sum j x).trans (le_add_of_nonneg_right (sq_nonneg _))
  have sphere_partition (q : S) : ∑ j : I, w j (q : E4) = 1 := by
    change (∑ j : I, b j (q : E4) / den (q : E4)) = 1
    rw [← Finset.sum_div]
    apply (div_eq_iff (denominator_pos (q : E4)).ne').2
    simp only [den, norm_one q, one_pow, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, one_mul]
  have support_in_cap (j : I) : tsupport (w j) ⊆ {x : E4 | 1 / 3 ≤ signed j x} := by
    have hClosed : IsClosed {x : E4 | (1 / 3 : ℝ) ≤ signed j x} :=
      isClosed_le continuous_const (signed_smooth j).continuous
    apply closure_minimal _ hClosed
    intro x hx
    change (1 / 3 : ℝ) ≤ signed j x
    by_contra! h
    have hb : b j x = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.le)
    exact hx (show w j x = 0 by simp only [w, hb, zero_div])
  have signed_diff (j : I) (x y : E4) : |signed j y - signed j x| ≤ dist x y := by
    let a : ℝ := if j.2 then 1 else -1
    change |a * y j.1 - a * x j.1| ≤ dist x y
    have ha : |a| = 1 := by cases h : j.2 <;> norm_num [a, h]
    rw [← mul_sub, abs_mul, ha, one_mul, dist_comm, dist_eq_norm]
    change ‖(y - x) j.1‖ ≤ ‖y - x‖
    exact PiLp.norm_apply_le (y - x) j.1
  have near_in_cap (j : I) (x y : S) (hNear : dS x y < 1 / 16)
      (hSupport : (x : E4) ∈ tsupport (w j) ∨ (y : E4) ∈ tsupport (w j)) :
      1 / 4 < signed j (x : E4) ∧ 1 / 4 < signed j (y : E4) := by
    have hDelta : |signed j (y : E4) - signed j (x : E4)| < 1 / 16 :=
      ((signed_diff j (x : E4) (y : E4)).trans (chord_le x y)).trans_lt hNear
    obtain ⟨hLower, hUpper⟩ := abs_lt.1 hDelta
    rcases hSupport with hs | hs
    · have hx : (1 / 3 : ℝ) ≤ signed j (x : E4) := support_in_cap j hs
      constructor <;> linarith
    · have hy : (1 / 3 : ℝ) ≤ signed j (y : E4) := support_in_cap j hs
      constructor <;> linarith
  refine ⟨denominator_pos, weight_smooth, weight_bounded, sphere_partition, support_in_cap,
    near_in_cap, ?_⟩
  let B := Metric.closedBall (0 : E4) 1
  have hB : B.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have derivative_bounded (j : I) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B, ‖fderiv ℝ (w j) x‖ ≤ C := by
    have hC : Continuous (fun x : E4 => ‖fderiv ℝ (w j) x‖) :=
      ((weight_smooth j).continuous_fderiv (by simp)).norm
    obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : E4) 1).exists_isMaxOn hB hC.continuousOn
    exact ⟨‖fderiv ℝ (w j) x‖, norm_nonneg _, isMaxOn_iff.mp hx⟩
  choose C hC hDerivative using derivative_bounded
  let L := ∑ j : I, C j
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => hC j
  refine ⟨L, hL, ?_⟩
  intro j x y
  have hBound (z : E4) (hz : z ∈ B) : ‖fderiv ℝ (w j) z‖ ≤ L :=
    (hDerivative j z hz).trans (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ j))
  have hx : (x : E4) ∈ B := by simp only [B, Metric.mem_closedBall, dist_zero_right, norm_one, le_rfl]
  have hy : (y : E4) ∈ B := by simp only [B, Metric.mem_closedBall, dist_zero_right, norm_one, le_rfl]
  have hDiff (z : E4) (_ : z ∈ B) : DifferentiableAt ℝ (w j) z :=
    (weight_smooth j).differentiable (by simp) z
  have hMVT := Convex.norm_image_sub_le_of_norm_fderiv_le hDiff hBound
    (convex_closedBall (0 : E4) 1) hx hy
  calc
    _ ≤ L * ‖(y : E4) - (x : E4)‖ := by
      simpa only [Real.norm_eq_abs] using hMVT
    _ = L * dist (x : E4) (y : E4) := by rw [dist_comm (x : E4) (y : E4), dist_eq_norm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (chord_le x y) hL

#print axioms the_same_unit_ball_p3_sphere_has_its_actual_smooth_cap_partition

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualSmoothCapPartition

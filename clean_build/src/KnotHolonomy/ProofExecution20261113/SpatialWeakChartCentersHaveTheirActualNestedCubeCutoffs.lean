import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set
open scoped ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialWeakChartCentersHaveTheirActualNestedCubeCutoffs

def ExpectedWholeB2419 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ (O : Set E), IsOpen O → ∀ a ∈ O,
    ∃ r : ℝ, 0 < r ∧
      let Q := {x : E | ∀ i : Fin 3, x i ∈ Icc (-r) r}
      let A := Metric.ball (0 : E) (r / 2)
      let W := Metric.ball (0 : E) (3 * r)
      let centered := fun x : E => a + x
      let outer := centered ⁻¹' O
      IsCompact Q ∧ A ⊆ Q ∧ Q ⊆ W ∧
      Metric.closedBall (0 : E) (4 * r) ⊆ outer ∧
      (∀ x ∈ W, Metric.closedBall x r ⊆ outer) ∧
      ∃ χ ξ η : E → ℝ,
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ outer ∧
        (∀ x ∈ W, χ x = 1) ∧
        ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ Q ∧
        (∀ x ∈ A, ξ x = 1) ∧
        ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ W ∧
        (∀ x ∈ Q, η x = 1)


set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev cube (r : ℝ) : Set E3 := {x | ∀ i : Fin 3, x i ∈ Icc (-r) r}

private theorem compact_cube (r : ℝ) : IsCompact (cube r) := by
  let B : Set (Fin 3 → ℝ) := {x | ∀ i : Fin 3, x i ∈ Icc (-r) r}
  have hB : IsCompact B := isCompact_pi_infinite fun _ => isCompact_Icc
  have hImage : (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) '' B = cube r := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hx
      exact ⟨WithLp.ofLp x, hx, WithLp.toLp_ofLp 2 x⟩
  rw [← hImage]
  exact hB.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

private theorem closedBall_subset_cube (r : ℝ) :
    Metric.closedBall (0 : E3) r ⊆ cube r := by
  intro x hx i
  have hNorm : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have h : ‖x i‖ ≤ r := (PiLp.norm_apply_le x i).trans hNorm
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h)

private theorem cube_subset_double_closedBall (r : ℝ) (hr : 0 ≤ r) :
    cube r ⊆ Metric.closedBall (0 : E3) (2 * r) := by
  intro x hx
  have hs (i : Fin 3) : (x i) ^ 2 ≤ r ^ 2 := by
    have hi : |x i| ≤ r := abs_le.mpr (hx i)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hr).2 hi
  have hSum : ‖x‖ ^ 2 ≤ ∑ _i : Fin 3, r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum (fun i _ => hs i)
  have hSq : ‖x‖ ^ 2 ≤ (2 * r) ^ 2 := hSum.trans (by
    simp only [Fin.sum_univ_three]
    nlinarith only [sq_nonneg r])
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_sq_le_sq hSq (mul_nonneg (by norm_num) hr)

/-- A translated neighborhood admits the same cube and the three required cutoffs. -/
theorem the_spatial_weak_chart_centers_have_their_actual_nested_cube_cutoffs :
    ExpectedWholeB2419 := by
  intro O hO a ha
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hO a ha
  let r := ε / 8
  have hr : 0 < r := div_pos hε (by norm_num)
  have h4r : 4 * r < ε := by dsimp only [r]; linarith
  refine ⟨r, hr, ?_⟩
  intro Q A W centered outer
  have hQ : IsCompact Q := compact_cube r
  have hAIn : A ⊆ Q :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      (closedBall_subset_cube r)
  have hQ2 : Q ⊆ Metric.closedBall (0 : E3) (2 * r) :=
    cube_subset_double_closedBall r hr.le
  have hQW : Q ⊆ W := hQ2.trans (Metric.closedBall_subset_ball (by linarith))
  have hOuter : Metric.closedBall (0 : E3) (4 * r) ⊆ outer := by
    intro x hx
    have hn : ‖x‖ ≤ 4 * r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change a + x ∈ O
    apply hBall
    change dist (a + x) a < ε
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hn.trans_lt h4r
  have hBuffer (x : E3) (hx : x ∈ W) : Metric.closedBall x r ⊆ outer := by
    intro y hy
    apply hOuter
    have hx' : dist x (0 : E3) < 3 * r := hx
    have hy' : dist y x ≤ r := hy
    change dist y (0 : E3) ≤ 4 * r
    linarith only [hx', hy', dist_triangle y x (0 : E3)]
  let χ : ContDiffBump (0 : E3) :=
    ⟨3 * r, 4 * r, mul_pos (by norm_num) hr, by linarith⟩
  let ξ : ContDiffBump (0 : E3) :=
    ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let η : ContDiffBump (0 : E3) :=
    ⟨2 * r, (5 / 2 : ℝ) * r, mul_pos (by norm_num) hr, by linarith⟩
  refine ⟨hQ, hAIn, hQW, hOuter, hBuffer,
    χ, ξ, η, χ.contDiff, χ.hasCompactSupport, ?_, ?_,
    ξ.contDiff, ξ.hasCompactSupport, ?_, ?_, η.contDiff, η.hasCompactSupport, ?_, ?_⟩
  · exact χ.tsupport_eq.le.trans hOuter
  · exact fun x hx => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  · exact ξ.tsupport_eq.le.trans (closedBall_subset_cube r)
  · exact fun x hx => ξ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  · exact η.tsupport_eq.le.trans
      (Metric.closedBall_subset_ball (show (5 / 2 : ℝ) * r < 3 * r by linarith))
  · exact fun x hx => η.one_of_mem_closedBall (hQ2 hx)

end KnotHolonomy.ProofExecution20261113.SpatialWeakChartCentersHaveTheirActualNestedCubeCutoffs

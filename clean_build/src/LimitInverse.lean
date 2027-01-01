import MovingCore
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Filter Topology
open scoped Topology RealInnerProductSpace InnerProductSpace

namespace Knot036.Excision

theorem limit_inverse {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (D : X →L[ℝ] Y) (P : ℕ → Y →L[ℝ] X) (M : ℝ) (hM : 0 ≤ M)
    (hP : ∀ n y, ‖P n y‖ ≤ M * ‖y‖)
    (hPD : ∀ x z, Tendsto (fun n => ⟪P n (D x), z⟫_ℝ) atTop (𝓝 ⟪x, z⟫_ℝ))
    (hDP : ∀ y z, Tendsto (fun n => ⟪D (P n y), z⟫_ℝ) atTop (𝓝 ⟪y, z⟫_ℝ)) :
    Function.Bijective D ∧ D.toLinearMap.index = 0 := by
  have hLower (x : X) : ‖x‖ ≤ M * ‖D x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hInner : ⟪x, x⟫_ℝ ≤ (M * ‖D x‖) * ‖x‖ :=
      le_of_tendsto_of_tendsto (hPD x x) tendsto_const_nhds
        (Eventually.of_forall (fun n =>
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hP n (D x)) (norm_nonneg x))))
    rw [real_inner_self_eq_norm_sq, pow_two] at hInner
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp hInner
  have hAnti : AntilipschitzWith ⟨M, hM⟩ D := D.antilipschitz_of_bound hLower
  have hClosed : IsClosed (Set.range D) := hAnti.isClosed_range D.uniformContinuous
  let R := D.range
  letI : CompleteSpace R := hClosed.completeSpace_coe
  have hPerp : Rᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff Rᗮ).mpr
    intro y hy
    have hInRange (n : ℕ) : D (P n y) ∈ R := ⟨P n y, rfl⟩
    have hEqual : (fun n => ⟪D (P n y), y⟫_ℝ) = fun _ : ℕ => 0 := by
      funext n
      exact (R.mem_orthogonal y).mp hy _ (hInRange n)
    have hLimit := hDP y y
    rw [hEqual] at hLimit
    have hSq : ‖y‖ ^ 2 = 0 :=
      (real_inner_self_eq_norm_sq y).symm.trans (tendsto_nhds_unique hLimit tendsto_const_nhds)
    by_contra hy0
    exact (pow_ne_zero 2 (norm_pos_iff.mpr hy0).ne') hSq
  have hRange : R = ⊤ := by
    simpa only [hPerp, sup_bot_eq] using R.isCompl_orthogonal.sup_eq_top
  have hBij : Function.Bijective D := ⟨hAnti.injective, LinearMap.range_eq_top.mp hRange⟩
  exact ⟨hBij, LinearMap.index_of_bijective hBij⟩

theorem compact_moving_weak_zero {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (K : X →L[ℝ] X) (hK : IsCompactOperator K) (U : ℕ → X →L[ℝ] X)
    (M : ℝ) (hM : 0 ≤ M) (hU : ∀ n x, ‖U n x‖ ≤ M * ‖x‖)
    (hu : ∀ x z, Tendsto (fun n => ⟪U n x, z⟫_ℝ) atTop (𝓝 0))
    (b : ℕ → X) (B : ℝ) (hb : ∀ n, ‖b n‖ ≤ B) (z : X) :
    Tendsto (fun n => ⟪U n (K (b n)), z⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨Q, hQ, hImage⟩ := hK.image_closedBall_subset_compact (f := K.toLinearMap) B
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := (M + 1) * (‖z‖ + 1)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hWeight : M * ‖z‖ ≤ c := by
    dsimp [c]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg z) (by positivity)
  let δ := (ε / 2) / c
  have hδ : 0 < δ := div_pos (half_pos hε) hc
  obtain ⟨t, _, hFinite, hCover⟩ := Metric.finite_approx_of_totallyBounded hQ.totallyBounded δ hδ
  letI : Finite t := hFinite.to_subtype
  have hCenters : ∀ᶠ n : ℕ in atTop, ∀ y : t, |⟪U n (y : X), z⟫_ℝ| < ε / 2 := by
    apply Filter.eventually_all.mpr
    intro y
    exact (Metric.tendsto_nhds.mp (hu (y : X) z) (ε / 2) (half_pos hε)).mono
      (fun n hn => by simpa only [Real.dist_eq, sub_zero] using hn)
  filter_upwards [hCenters] with n hn
  have hbBall : b n ∈ Metric.closedBall (0 : X) B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb n
  have hMem : K (b n) ∈ Q := hImage ⟨b n, hbBall, rfl⟩
  obtain ⟨x, hx, hNear⟩ := mem_iUnion₂.mp (hCover hMem)
  let y : t := ⟨x, hx⟩
  have hDiff : ‖K (b n) - (y : X)‖ < δ := by
    simpa only [y, Metric.mem_ball, dist_eq_norm_sub] using hNear
  have hError : |⟪U n (K (b n) - (y : X)), z⟫_ℝ| < ε / 2 := by
    calc
      _ ≤ (M * ‖K (b n) - (y : X)‖) * ‖z‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hU n _) (norm_nonneg z))
      _ = (M * ‖z‖) * ‖K (b n) - (y : X)‖ := mul_right_comm _ _ _
      _ ≤ c * ‖K (b n) - (y : X)‖ :=
        mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)
      _ < ε / 2 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hc).mp hDiff
  have hSplit : ⟪U n (K (b n)), z⟫_ℝ =
      ⟪U n (K (b n) - (y : X)), z⟫_ℝ + ⟪U n (y : X), z⟫_ℝ := by
    rw [map_sub, inner_sub_left, sub_add_cancel]
  rw [Real.dist_eq, sub_zero, hSplit]
  exact (abs_add_le _ _).trans_lt (by linarith only [hError, hn y])

#print axioms limit_inverse
#print axioms compact_moving_weak_zero

end Knot036.Excision

end

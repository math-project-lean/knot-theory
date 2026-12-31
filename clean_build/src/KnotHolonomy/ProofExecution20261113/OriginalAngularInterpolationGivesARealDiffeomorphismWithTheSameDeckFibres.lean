import KnotHolonomy.ProofExecution20261113.OriginalTriangularSourceChangesHaveSmoothActualInverses
import KnotHolonomy.ProofExecution20261113.OriginalSourceLiftHasItsTrueSignedUnitPeriod

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
open KnotHolonomy.ProofExecution20261113
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11200000
set_option maxRecDepth 8192
open OriginalTriangularSourceChangesHaveSmoothActualInverses
open OriginalSourceLiftHasItsTrueSignedUnitPeriod
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularInterpolationGivesARealDiffeomorphismWithTheSameDeckFibres

private theorem positive_period (g : ℝ → ℝ) (hd : ∀ t, 0 < deriv g t)
    (hp : ∀ t, g (t + 2 * Real.pi) = g t + 2 * Real.pi) :
    Bijective g ∧ ∀ t s : ℝ, Circle.exp (g t) = Circle.exp (g s) ↔ Circle.exp t = Circle.exp s := by
  have hinj := (strictMono_of_deriv_pos hd).injective
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_of_deriv_ne_zero (hd t).ne').continuousAt
  let P := 2 * Real.pi
  have hP : 0 < P := mul_pos (by norm_num) Real.pi_pos
  have hper : Periodic (fun t => g t - t) P := by
    intro t
    change g (t + 2 * Real.pi) - (t + 2 * Real.pi) = g t - t
    rw [hp]
    abel
  have shift (t : ℝ) (m : ℤ) : g (t + m * P) = g t + m * P := by
    have he : g (t + m * P) - (t + m * P) = g t - t := hper.int_mul m t
    linarith only [he]
  refine ⟨⟨hinj, ?_⟩, ?_⟩
  · intro y
    obtain ⟨n, hn⟩ := exists_nat_gt (|y - g 0| / P)
    have hb := abs_lt.mp ((div_lt_iff₀ hP).mp hn)
    have hlow : g (-(n : ℝ) * P) = g 0 + -(n : ℝ) * P := by
      simpa only [Int.cast_neg, Int.cast_natCast, zero_add] using shift 0 (-(n : ℤ))
    have hhigh : g ((n : ℝ) * P) = g 0 + (n : ℝ) * P := by
      simpa only [Int.cast_natCast, zero_add] using shift 0 (n : ℤ)
    have hle : -(n : ℝ) * P ≤ (n : ℝ) * P :=
      mul_le_mul_of_nonneg_right (neg_le_self (Nat.cast_nonneg n)) hP.le
    have hy : y ∈ Icc (g (-(n : ℝ) * P)) (g ((n : ℝ) * P)) := by
      rw [hlow, hhigh]
      constructor <;> linarith only [hb.1, hb.2]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hc.continuousOn hy
    exact ⟨x, hx⟩
  · intro t s
    rw [Circle.exp_eq_exp, Circle.exp_eq_exp]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, hinj (hm.trans (shift s m).symm)⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, shift s m⟩

theorem the_actual_cylinder_interpolation_has_a_smooth_inverse_and_preserves_circle_fibres_in_both_orientations :
  ∀ (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
    ∃ (H : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ r t : ℝ, (H (r,t)).1 = r) ∧
      (∀ r t s : ℝ, Circle.exp (H (r,t)).2 = Circle.exp (H (r,s)).2 ↔
        Circle.exp t = Circle.exp s) ∧
      (∀ r t : ℝ, r ≤ 1/4 → (H (r,t)).2 = σ * t) ∧
      (∀ r t : ℝ, 1/2 ≤ r → Circle.exp (H (r,t)).2 = e (Circle.exp t)) := by
  intro e
  obtain ⟨f, σ, hf, he, hσ, hpos, hp⟩ :=
    the_actual_angular_lift_of_any_source_change_has_period_exactly_one_in_its_derivative_orientation e
  have hsq : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hne : σ ≠ 0 := by
    intro hz
    simp [hz] at hsq
  let χ := fun r : ℝ => Real.smoothTransition (4 * r - 1)
  let g := fun r t : ℝ => (1 - χ r) * t + χ r * (σ * f t)
  let F := fun p : ℝ × ℝ => σ * g p.1 p.2
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hF : ContDiff ℝ ∞ F := by
    have hχ' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => χ p.1) := hχ.comp contDiff_fst
    unfold F g
    exact contDiff_const.mul (((contDiff_const.sub hχ').mul contDiff_snd).add
      (hχ'.mul (contDiff_const.mul (hf.comp contDiff_snd))))
  have hg (r t : ℝ) : 0 < deriv (g r) t := by
    have hft := ((hf.differentiable (by simp)) t).hasDerivAt
    have hder : HasDerivAt (g r) (1 - χ r + χ r * (σ * deriv f t)) t := by
      have hsum := ((hasDerivAt_id t).const_mul (1 - χ r)).add
        ((hft.const_mul σ).const_mul (χ r))
      rw [mul_one] at hsum
      exact hsum
    rw [hder.deriv]
    have h0 : 0 ≤ χ r := Real.smoothTransition.nonneg _
    have h1 : χ r ≤ 1 := Real.smoothTransition.le_one _
    rcases h0.eq_or_lt with hz | ht
    · rw [← hz, zero_mul, sub_zero, add_zero]
      exact zero_lt_one
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1) (mul_pos ht (hpos t))
  have hper (r t : ℝ) : g r (t + 2 * Real.pi) = g r t + 2 * Real.pi := by
    unfold g
    rw [hp, mul_add σ, ← mul_assoc σ σ, hsq, one_mul]
    ring
  have hbij (r : ℝ) : Bijective (fun t => F (r,t)) := by
    have hb := (positive_period (g r) (hg r) (hper r)).1
    constructor
    · intro t s h
      change σ * g r t = σ * g r s at h
      exact hb.1 (mul_left_cancel₀ hne h)
    · intro y
      obtain ⟨t, ht⟩ := hb.2 (σ * y)
      refine ⟨t, ?_⟩
      change σ * g r t = y
      rw [ht, ← mul_assoc, hsq, one_mul]
  have hd (r t : ℝ) : deriv (fun s => F (r,s)) t ≠ 0 := by
    have h := (differentiableAt_of_deriv_ne_zero (hg r t).ne').hasDerivAt.const_mul σ
    change deriv (fun s => σ * g r s) t ≠ 0
    rw [h.deriv]
    exact mul_ne_zero hne (hg r t).ne'
  obtain ⟨H, hH⟩ :=
    a_bijective_smooth_angular_change_with_nonvanishing_angular_derivative_gives_a_genuine_diffeomorphism
      F hF hbij hd
  refine ⟨H, σ, hσ, fun r t => congrArg Prod.fst (hH r t), ?_, ?_, ?_⟩
  · intro r t s
    rw [hH, hH]
    change Circle.exp (σ * g r t) = Circle.exp (σ * g r s) ↔ _
    have hh := (positive_period (g r) (hg r) (hper r)).2 t s
    rcases hσ with h | h
    · simpa only [h, one_mul] using hh
    · simpa only [h, neg_one_mul, Circle.exp_neg, inv_inj] using hh
  · intro r t hr
    have hz : χ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hH]
    simp [F, g, hz]
  · intro r t hr
    have ho : χ r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hH]
    change Circle.exp (σ * g r t) = _
    simp only [g, ho, sub_self, zero_mul, zero_add, one_mul, ← mul_assoc, hsq]
    exact he t

end KnotHolonomy.ProofExecution20261113.OriginalAngularInterpolationGivesARealDiffeomorphismWithTheSameDeckFibres

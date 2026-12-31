import KnotHolonomy.ProofExecution20261113.OriginalBoundaryReparametrizationHasASmoothLiftWithStrictDerivative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Handoff20261011
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261021.Task0304CircleDiffeomorphAngularSign
open private expPullback expPullback_deriv_ne_zero from
  KnotHolonomy.ProofExecution20261021.Task0304CircleDiffeomorphAngularSign
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9700000
set_option maxRecDepth 8192
open OriginalBoundaryReparametrizationHasASmoothLiftWithStrictDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalSourceLiftHasItsTrueSignedUnitPeriod

private theorem increasing_period (g : ℝ → ℝ) (hc : Continuous g) (hm : StrictMono g)
    (hp : ∀ x y, Circle.exp (g x) = Circle.exp (g y) ↔ Circle.exp x = Circle.exp y)
    (t : ℝ) : g (t + 2 * Real.pi) = g t + 2 * Real.pi := by
  have hπ : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have ht : t < t + 2 * Real.pi := lt_add_of_pos_right _ hπ
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp ((hp _ _).mpr (Circle.exp_add_two_pi t))
  apply le_antisymm
  · by_contra h
    have hx : g t + 2 * Real.pi ∈ Ioo (g t) (g (t + 2 * Real.pi)) :=
      ⟨lt_add_of_pos_right _ hπ, lt_of_not_ge h⟩
    obtain ⟨x, hxt, he⟩ := intermediate_value_Ioo ht.le hc.continuousOn hx
    have hsame : Circle.exp x = Circle.exp t := by
      apply (hp x t).mp
      rw [he, Circle.exp_add_two_pi]
    have hinj : InjOn Circle.exp (Ico t (t + 2 * Real.pi)) :=
      Circle.exp_injOn_Ico (by rw [add_sub_cancel_left])
    exact hxt.1.ne (hinj ⟨le_rfl, ht⟩ ⟨hxt.1.le, hxt.2⟩ hsame.symm)
  · have hpos := hm ht
    rw [hn] at hpos
    have hnpos : 0 < (n : ℝ) :=
      (mul_pos_iff_of_pos_right hπ).mp (by linarith only [hpos])
    have hn1 : (1 : ℤ) ≤ n := by
      have hn0 : 0 < n := Int.cast_pos.mp hnpos
      omega
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [hn]
    exact add_le_add le_rfl (le_mul_of_one_le_left hπ.le hn1')

theorem the_actual_angular_lift_of_any_source_change_has_period_exactly_one_in_its_derivative_orientation :
  ∀ (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
    ∃ (f : ℝ → ℝ) (σ : ℝ), ContDiff ℝ ∞ f ∧ (∀ t, Circle.exp (f t) = e (Circle.exp t)) ∧
      (σ = 1 ∨ σ = -1) ∧ (∀ t, 0 < σ * deriv f t) ∧
      ∀ t, f (t + 2 * Real.pi) = f t + σ * (2 * Real.pi) := by
  intro e
  obtain ⟨f, hf, hp, hsign⟩ :=
    every_smooth_source_circle_change_has_an_actual_smooth_phase_with_one_strict_derivative_sign e
  have hsame (x y : ℝ) : Circle.exp (f x) = Circle.exp (f y) ↔ Circle.exp x = Circle.exp y := by
    rw [hp, hp]
    exact ⟨fun h => e.injective h, fun h => congrArg e h⟩
  rcases hsign with hpos | hneg
  · refine ⟨f, 1, hf, hp, Or.inl rfl, ?_, ?_⟩
    · simpa only [one_mul] using hpos
    · intro t
      rw [one_mul]
      exact increasing_period f hf.continuous (strictMono_of_deriv_pos hpos) hsame t
  · refine ⟨f, -1, hf, hp, Or.inr rfl, ?_, ?_⟩
    · intro t
      rw [neg_one_mul]
      exact neg_pos.mpr (hneg t)
    · intro t
      have hm : StrictMono (fun x => -f x) :=
        fun _ _ h => neg_lt_neg ((strictAnti_of_deriv_neg hneg) h)
      have hnegexp (x y : ℝ) :
          Circle.exp (-f x) = Circle.exp (-f y) ↔ Circle.exp x = Circle.exp y := by
        rw [Circle.exp_neg, Circle.exp_neg, inv_inj, hsame]
      have h := increasing_period (fun x => -f x) hf.continuous.neg hm hnegexp t
      simpa only [neg_neg, neg_add, neg_one_mul] using congrArg Neg.neg h

end KnotHolonomy.ProofExecution20261113.OriginalSourceLiftHasItsTrueSignedUnitPeriod

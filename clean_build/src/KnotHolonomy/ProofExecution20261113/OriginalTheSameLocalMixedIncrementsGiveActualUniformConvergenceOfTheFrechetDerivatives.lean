import KnotHolonomy.ProofExecution20261113.OriginalTheMixedInteriorIncrementsGiveAnActualHolderDerivativeWithOneUniformRemainder

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 39000000
set_option synthInstance.maxSize 4096
open KnotHolonomy.ProofExecution20261113.OriginalTheMixedInteriorIncrementsGiveAnActualHolderDerivativeWithOneUniformRemainder

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameLocalMixedIncrementsGiveActualUniformConvergenceOfTheFrechetDerivatives

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p q d M A C : ℝ} {U V : Set E} {a : ℕ → E → F} {b : E → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem pass_bounds_to_buffer_limit
    (hd : 0 < d)
    (hV : ∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2*d → x+h ∈ V)
    (hval : ∀ n, ∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2*d → ‖a n (x + h)‖ ≤ M)
    (hmix : ∀ n, ∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
      ‖(a n ((x + k) + h) - a n (x + k)) - (a n (x + h) - a n x)‖ ≤
        A * ‖h‖ ^ p * ‖k‖ ^ q)
    (hu : TendstoUniformlyOn a b atTop V) :
    (∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2*d → ‖b (x + h)‖ ≤ M) ∧
    (∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
      ‖(b ((x + k) + h) - b (x + k)) - (b (x + h) - b x)‖ ≤
        A * ‖h‖ ^ p * ‖k‖ ^ q) := by
  constructor
  · intro x hx h hh
    have lim := hu.tendsto_at (hV x hx h hh)
    exact le_of_tendsto' lim.norm (fun n => hval n x hx h hh)
  intro x hx h k hh hk
  have hxV : x ∈ V := by
    simpa using hV x hx 0 (by rw [norm_zero]; positivity)
  have hhV : x+h ∈ V := hV x hx h (by linarith)
  have hkV : x+k ∈ V := hV x hx k (by linarith)
  have hkhV : (x+k)+h ∈ V := by
    rw [add_assoc]
    apply hV x hx
    exact (norm_add_le k h).trans (by linarith)
  have left := (hu.tendsto_at hkhV).sub (hu.tendsto_at hkV)
  have right := (hu.tendsto_at hhV).sub (hu.tendsto_at hxV)
  exact le_of_tendsto' (left.sub right).norm (fun n => hmix n x hx h k hh hk)

private theorem compare_displaced_values
    (f g : E → F) (x h : E) (ε R : ℝ)
    (hbase : ‖f x - g x‖ ≤ ε)
    (hshift : ‖f (x+h) - g (x+h)‖ ≤ ε)
    (hf : ‖f (x+h) - f x - fderiv ℝ f x h‖ ≤ R)
    (hg : ‖g (x+h) - g x - fderiv ℝ g x h‖ ≤ R) :
    ‖(fderiv ℝ f x - fderiv ℝ g x) h‖ ≤ 2*ε + 2*R := by
  let u := f (x+h) - f x
  let v := g (x+h) - g x
  have hdist : dist u v ≤ ε + ε := by
    dsimp only [u, v]
    rw [dist_eq_norm, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hshift hbase)
  have hleft : dist (fderiv ℝ f x h) u ≤ R := by
    rw [dist_comm, dist_eq_norm]
    exact hf
  have hright : dist v (fderiv ℝ g x h) ≤ R := by
    rw [dist_eq_norm]
    exact hg
  rw [sub_apply, ← dist_eq_norm]
  calc
    dist (fderiv ℝ f x h) (fderiv ℝ g x h)
        ≤ dist (fderiv ℝ f x h) u + dist u (fderiv ℝ g x h) :=
      dist_triangle _ _ _
    _ ≤ R + (dist u v + dist v (fderiv ℝ g x h)) :=
      add_le_add hleft (dist_triangle _ _ _)
    _ ≤ R + ((ε + ε) + R) := add_le_add le_rfl (add_le_add hdist hright)
    _ = 2*ε + 2*R := by ring

private theorem compare_operators_at_common_scale
    (hC : 0 < C)
    (f g : E → F) (x : E) (ε t : ℝ) (hε : 0 ≤ ε) (ht : 0 < t) (htd : t ≤ d)
    (hbase : ‖f x - g x‖ ≤ ε)
    (hshift : ∀ h : E, ‖h‖ ≤ d → ‖f (x+h) - g (x+h)‖ ≤ ε)
    (hf : ∀ h : E, ‖h‖ ≤ d →
      ‖f (x+h) - f x - fderiv ℝ f x h‖ ≤ C * ‖h‖ ^ (p+q))
    (hg : ∀ h : E, ‖h‖ ≤ d →
      ‖g (x+h) - g x - fderiv ℝ g x h‖ ≤ C * ‖h‖ ^ (p+q)) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ 2*ε/t + 2*C*t^(p+q-1) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hnorm : ‖t • v‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one]
  have hsmall := hnorm.le.trans htd
  have hcmp := compare_displaced_values f g x (t • v) ε (C * ‖t • v‖ ^ (p+q))
    hbase (hshift _ hsmall) (hf _ hsmall) (hg _ hsmall)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hnorm, mul_comm t] at hcmp
  calc
    ‖(fderiv ℝ f x - fderiv ℝ g x) v‖
        ≤ (2*ε + 2*(C*t^(p+q)))/t := (le_div_iff₀ ht).mpr hcmp
    _ = 2*ε/t + 2*C*t^(p+q-1) := by
      rw [Real.rpow_sub_one ht.ne', add_div, ← mul_div_assoc, mul_assoc 2 C]

private theorem choose_scale_then_accuracy
    (hs : 1 < p + q) (hd : 0 < d) (C η : ℝ) (hη : 0 < η) :
    ∃ t ε : ℝ, 0 < t ∧ t ≤ d ∧ 0 < ε ∧ 2*ε/t + 2*C*t^(p+q-1) < η := by
  have hz : Tendsto (fun t : ℝ => 2*C*t^(p+q-1)) (𝓝 0) (𝓝 0) := by
    have hp := (tendsto_id (x := 𝓝 (0 : ℝ))).rpow_const_nhds_zero (sub_pos.mpr hs)
    simpa using hp.const_mul (2*C)
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, 2*C*t^(p+q-1) < η/2 :=
    (hz.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos hη))
  have inside : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ d :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htd, hrem⟩ := (pos.and (inside.and small)).exists
  refine ⟨t, η*t/4, ht, htd, by positivity, ?_⟩
  have he : 2*(η*t/4)/t = η/2 := by
    apply (div_eq_iff ht.ne').mpr
    ring
  rw [he]
  linarith

private theorem uniform_from_quantitative_comparison
    (hs : 1 < p + q) (hd : 0 < d) (C : ℝ)
    (hu : TendstoUniformlyOn a b atTop V)
    (hcmp : ∀ (n : ℕ) (ε t : ℝ), 0 ≤ ε → 0 < t → t ≤ d →
      (∀ y ∈ V, ‖a n y - b y‖ ≤ ε) →
      ∀ x ∈ U, ‖fderiv ℝ (a n) x - fderiv ℝ b x‖ ≤
        2 * ε / t + 2 * C * t ^ (p + q - 1)) :
    TendstoUniformlyOn (fun n => fderiv ℝ (a n)) (fderiv ℝ b) atTop U := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  obtain ⟨t, ε, ht, htd, hε, hsmall⟩ := choose_scale_then_accuracy hs hd C η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  have hval (y : E) (hy : y ∈ V) : ‖a n y - b y‖ ≤ ε := by
    rw [← dist_eq_norm, dist_comm]
    exact (hn y hy).le
  intro x hx
  rw [dist_comm, dist_eq_norm]
  exact (hcmp n ε t hε.le ht htd hval x hx).trans_lt hsmall

end


theorem uniform_convergence_on_the_buffer_and_superlinear_mixed_increments_control_the_actual_limit_derivative :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    ∀ (p q d M A : ℝ), 0 < p → 0 < q → 1 < p + q → 0 < d → 0 ≤ M → 0 ≤ A →
      ∃ C : ℝ, 0 < C ∧
      ∀ (U : Set E) (a : ℕ → E → F) (b : E → F),
        let V := {y : E | ∃ x ∈ U, ∃ h : E, ‖h‖ ≤ 2*d ∧ y = x + h}
        (∀ n, ∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2*d → ‖a n (x + h)‖ ≤ M) →
        (∀ n, ∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
          ‖(a n ((x + k) + h) - a n (x + k)) - (a n (x + h) - a n x)‖ ≤
            A * ‖h‖ ^ p * ‖k‖ ^ q) →
        TendstoUniformlyOn a b atTop V →
        let regular := fun f : E → F =>
          (∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
            ∀ h : E, ‖h‖ ≤ d →
              ‖f (x + h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (p + q)) ∧
          ∀ x ∈ U, ∀ y ∈ U,
            ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ (p + q - 1)
        (∀ n, regular (a n)) ∧ regular b ∧
        TendstoUniformlyOn (fun n => fderiv ℝ (a n)) (fderiv ℝ b) atTop U ∧
        ∀ (n : ℕ) (ε t : ℝ), 0 ≤ ε → 0 < t → t ≤ d →
          (∀ y ∈ V, ‖a n y - b y‖ ≤ ε) →
          ∀ x ∈ U, ‖fderiv ℝ (a n) x - fderiv ℝ b x‖ ≤
            2 * ε / t + 2 * C * t ^ (p + q - 1) := by
  intro E F _ _ _ _ _ p q d M A hp hq hs hd hM hA
  obtain ⟨C, hC, regularity⟩ :=
    the_superlinear_mixed_increments_give_one_actual_derivative_with_a_uniform_holder_bound
      (E := E) (F := F) p q d M A hp hq hs hd hM hA
  refine ⟨C, hC, ?_⟩
  intro U a b V hval hmix hu regular
  have hV (x : E) (hx : x ∈ U) (h : E) (hh : ‖h‖ ≤ 2*d) : x+h ∈ V :=
    ⟨x, hx, h, hh, rfl⟩
  have hcenter (x : E) (hx : x ∈ U) : x ∈ V := by
    simpa using hV x hx 0 (by rw [norm_zero]; positivity)
  have ha (n : ℕ) : regular (a n) :=
    regularity U (a n) (hval n) (hmix n)
  obtain ⟨hbval, hbmix⟩ := pass_bounds_to_buffer_limit hd hV hval hmix hu
  have hb : regular b := regularity U b hbval hbmix
  have compare (n : ℕ) (ε t : ℝ) (hε : 0 ≤ ε) (ht : 0 < t) (htd : t ≤ d)
      (hclose : ∀ y ∈ V, ‖a n y - b y‖ ≤ ε) (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (a n) x - fderiv ℝ b x‖ ≤
        2 * ε / t + 2 * C * t ^ (p + q - 1) := by
    have close_shift (h : E) (hh : ‖h‖ ≤ d) : ‖a n (x+h) - b (x+h)‖ ≤ ε :=
      hclose (x+h) (hV x hx h (by linarith))
    exact compare_operators_at_common_scale (p := p) (q := q)
      hC (a n) b x ε t hε ht htd (hclose x (hcenter x hx)) close_shift
      ((ha n).1 x hx).2.2 (hb.1 x hx).2.2
  exact ⟨ha, hb, uniform_from_quantitative_comparison hs hd C hu compare, compare⟩


end KnotHolonomy.ProofExecution20261113.OriginalTheSameLocalMixedIncrementsGiveActualUniformConvergenceOfTheFrechetDerivatives

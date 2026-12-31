import KnotHolonomy.ProofExecution20261113.OriginalUniformTranslationsOfTheMixedIncrementsRecoverTheStrongLipschitzDifferenceOnEveryInnerBall

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped _root_.Topology NNReal ENNReal BigOperators Classical
set_option maxHeartbeats 418000000
set_option maxRecDepth 84000
set_option synthInstance.maxHeartbeats 2950000
set_option synthInstance.maxSize 4096
open KnotHolonomy.ProofExecution20261113.OriginalUniformTranslationsOfTheMixedIncrementsRecoverTheStrongLipschitzDifferenceOnEveryInnerBall
set_option maxHeartbeats 510000000
set_option maxRecDepth 126000
set_option synthInstance.maxHeartbeats 3800000

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheTotalForceNeedsAUniformLimitWhenEachColumnHasLocalControlOfTheTranslatedMixedDifferences

section Helpers
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private theorem move {x v a : E} {s b R : ℝ} (h : s + b ≤ R)
    (hx : x ∈ Metric.ball a s) (hv : ‖v‖ ≤ b) : x + v ∈ Metric.ball a R := by
  rw [Metric.mem_ball] at hx ⊢
  have h' := dist_triangle (x + v) x a
  rw [dist_eq_norm (x + v) x, add_sub_cancel_left] at h'
  linarith

private theorem mixed {a x y h : E} {s b R L : ℝ} (hb : 0 < b) (hs : s + b ≤ R)
    (g : E → F) (hd : ∀ w ∈ Metric.ball a R, DifferentiableAt ℝ g w)
    (hl : ∀ w ∈ Metric.ball a R, ∀ z ∈ Metric.ball a R,
      ‖fderiv ℝ g w - fderiv ℝ g z‖ ≤ L * dist w z)
    (hx : x ∈ Metric.ball a s) (hy : y ∈ Metric.ball a s) (hh : ‖h‖ < b) :
    ‖(g (x + h) - g x) - (g (y + h) - g y)‖ ≤ L * dist x y * ‖h‖ := by
  let G := fun z => g (x + z) - g (y + z)
  let A := fun z => fderiv ℝ g (x + z) - fderiv ℝ g (y + z)
  have hm (w) (hw : w ∈ Metric.ball a s) (z) (hz : z ∈ Metric.ball (0 : E) b) :
      w + z ∈ Metric.ball a R :=
    move hs hw (by simpa using (Metric.mem_ball.mp hz).le)
  have deriv (w) (hw : w ∈ Metric.ball a s) (z) (hz : z ∈ Metric.ball (0 : E) b) :
      HasFDerivAt (fun t => g (w + t)) (fderiv ℝ g (w + z)) z := by
    have hid : HasFDerivAt (fun t => w + t) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).const_add w
    exact (hd _ (hm w hw z hz)).hasFDerivAt.comp z hid
  have hderiv : ∀ z ∈ Metric.ball (0 : E) b, HasFDerivWithinAt G (A z)
      (Metric.ball (0 : E) b) z := fun z hz =>
    ((deriv x hx z hz).sub (deriv y hy z hz)).hasFDerivWithinAt
  have hbd : ∀ z ∈ Metric.ball (0 : E) b, ‖A z‖ ≤ L * dist x y := by
    intro z hz
    have hh' := hl _ (hm x hx z hz) _ (hm y hy z hz)
    rwa [dist_eq_norm (x + z), add_sub_add_right_eq_sub, ← dist_eq_norm x y] at hh'
  have H := (convex_ball (0 : E) b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbd (Metric.mem_ball_self hb) (show h ∈ Metric.ball (0 : E) b by simpa using hh)
  simp only [G, add_zero, sub_zero] at H
  rwa [show g (x + h) - g x - (g (y + h) - g y) =
    g (x + h) - g (y + h) - (g x - g y) by abel]

private def changeAt (g : E → F) (x y v h : E) :=
  ((g (x + v + h) - g (x + v)) - (g (y + v + h) - g (y + v))) -
    ((g (x + h) - g x) - (g (y + h) - g y))

private theorem column [ProperSpace E] {a : E} {r s b R L e : ℝ}
    (hb : 0 < b) (hs : s + b ≤ R) (hr : r + b ≤ s) (hL : 0 ≤ L) (he : 0 < e)
    (g : ℕ → E → F) (hd : ∀ n, ∀ w ∈ Metric.ball a R, DifferentiableAt ℝ (g n) w)
    (hl : ∀ n, ∀ w ∈ Metric.ball a R, ∀ z ∈ Metric.ball a R,
      ‖fderiv ℝ (g n) w - fderiv ℝ (g n) z‖ ≤ L * dist w z)
    (hlocal : ∀ z ∈ Metric.closedBall a r, ∃ η : ℝ, 0 < η ∧
      ∀ n, ∀ x ∈ Metric.ball z η, ∀ y ∈ Metric.ball z η, ∀ v : E, ‖v‖ < η →
        ∀ᶠ h : E in 𝓝 0, ‖changeAt (g n) x y v h‖ ≤ e * dist x y * ‖h‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
      ∀ v : E, ‖v‖ < δ → ∀ᶠ h : E in 𝓝 0,
        ‖changeAt (g n) x y v h‖ ≤ e * dist x y * ‖h‖ := by
  choose η hη huse using fun z : Metric.closedBall a r => hlocal z z.property
  let C := fun z : Metric.closedBall a r => Metric.ball (z : E) (η z / 2)
  have hcover : Metric.closedBall a r ⊆ ⋃ z, C z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hη _))⟩
  obtain ⟨d, hd', hsub⟩ := lebesgue_number_lemma_of_metric (c := C)
    (isCompact_closedBall a r) (fun _ => Metric.isOpen_ball) hcover
  refine ⟨min b (min d (e * d / (2 * L + 1))), lt_min hb (lt_min hd' (by positivity)),
    fun n x hx y hy v hv => ?_⟩
  obtain ⟨hv₁, hv₂⟩ := lt_min_iff.mp hv
  obtain ⟨hv₃, hv₄⟩ := lt_min_iff.mp hv₂
  by_cases hxy : dist x y < d
  · obtain ⟨z, hz⟩ := hsub x (Metric.ball_subset_closedBall hx)
    have hx' := Metric.mem_ball.mp (hz (Metric.mem_ball_self hd'))
    have hy' := Metric.mem_ball.mp (hz (show y ∈ Metric.ball x d by
      rw [Metric.mem_ball, dist_comm]; exact hxy))
    have hv' := Metric.mem_ball.mp (hz (show x + v ∈ Metric.ball x d by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv₃))
    have hvz := dist_triangle (x + v) (z : E) x
    rw [dist_eq_norm (x + v) x, add_sub_cancel_left, dist_comm (z : E) x] at hvz
    exact huse z n x (Metric.mem_ball.mpr (hx'.trans (half_lt_self (hη z))))
      y (Metric.mem_ball.mpr (hy'.trans (half_lt_self (hη z)))) v (by linarith)
  have hbnd : 2 * (L * ‖v‖) ≤ e * dist x y := by
    have hv' := (lt_div_iff₀ (by positivity : 0 < 2 * L + 1)).mp hv₄
    linarith [norm_nonneg v, mul_le_mul_of_nonneg_left (le_of_not_gt hxy) he.le]
  filter_upwards [Metric.ball_mem_nhds (0 : E) hb] with h hh
  have hh' : ‖h‖ < b := by simpa using hh
  let B := fun x => (g n (x + v + h) - g n (x + v)) - (g n (x + h) - g n x)
  have hB (w) (hw : w ∈ Metric.ball a r) : ‖B w‖ ≤ L * ‖v‖ * ‖h‖ := by
    have hh'' := mixed hb hs (g n) (hd n) (hl n) (move hr hw hv₁.le)
      (Metric.ball_subset_ball (show r ≤ s by linarith) hw) hh'
    rwa [dist_eq_norm (w + v) w, add_sub_cancel_left] at hh''
  rw [show changeAt (g n) x y v h = B x - B y by unfold changeAt B; abel]
  exact ((norm_sub_le _ _).trans (add_le_add (hB x hx) (hB y hy))).trans
    (by linarith only [mul_le_mul_of_nonneg_right hbnd (norm_nonneg h)])

omit [NormedSpace ℝ F] in
private theorem sum_estimate {ε q e : ℝ} (S : Finset ι) (w d : ι → ℝ)
    (hε : 0 < ε) (hq : 0 ≤ q) (hw : ∀ i, 0 ≤ w i)
    (he : e = ε / 2 / ((∑ i ∈ S, w i) + 1))
    (htail : ∀ T : Finset ι, Disjoint T S → ‖∑ i ∈ T, w i * d i‖ < ε / 4)
    {A : ι → F} {b : F} (hs : HasSum A b)
    (h₁ : ∀ i ∈ S, ‖A i‖ ≤ w i * (e * q))
    (h₂ : ∀ i, ‖A i‖ ≤ w i * d i * (2 * q)) : ‖b‖ ≤ ε * q := by
  classical
  have hw' : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg fun i _ => hw i
  have he' : (∑ i ∈ S, w i) * e ≤ ε / 2 := by
    rw [he, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hhead : ‖∑ i ∈ S, A i‖ ≤ ε / 2 * q := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h₁).trans ?_)
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he' hq
  have ht : Tendsto (fun T : Finset ι => ∑ i ∈ T, A i) atTop (𝓝 b) := hs
  apply le_of_tendsto ht.norm
  filter_upwards [eventually_ge_atTop S] with T hT
  change ‖∑ i ∈ T, A i‖ ≤ ε * q
  have hrest : ‖∑ i ∈ T \ S, A i‖ ≤ ε / 4 * (2 * q) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h₂ i)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (htail (T \ S) Finset.sdiff_disjoint).le) (by positivity)
  rw [← Finset.sum_sdiff hT]
  exact ((norm_add_le _ _).trans (add_le_add hrest hhead)).trans (by linarith)

end Helpers

theorem local_translations_of_each_column_and_one_summable_lipschitz_budget_suffice_for_the_actual_total_force :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [ProperSpace E],
    ∀ (a : E) (r R : ℝ), 0 < r → r < R →
    let U := Metric.ball a r
    let K := Metric.ball a R
    ∀ f : ℕ → E → F,
    let D := fun n => fderiv ℝ (f n)
    let bounds := fun (W : Set E) (b : E → F) (d : E → E →L[ℝ] F) (L : ℝ) =>
      (∀ x ∈ W, ‖b x‖ ≤ L ∧ ‖d x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖d x - d y‖ ≤ L * dist x y
    let diff := fun (u : E → F) (x y h : E) =>
      (u (x + h) - u x) - (u (y + h) - u y)
    (∀ n, ∀ x ∈ K, DifferentiableAt ℝ (f n) x) →
    (∃ L : ℝ, 0 < L ∧ ∀ n, bounds K (f n) (D n) L) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ x ∈ K, ‖f n x - f m x‖ ≤ ε) →
    ∀ {ι : Type} (u : ℕ → ι → E → F) (D₀ : ι → ℝ) (c : ι → ℝ),
    (∀ i, 0 ≤ D₀ i) → Summable (fun i => ‖c i‖ * D₀ i) →
    (∀ n i, (∀ x ∈ K, DifferentiableAt ℝ (u n i) x) ∧
      bounds K (u n i) (fderiv ℝ (u n i)) (D₀ i)) →
    (∀ n, ∀ x ∈ K, f n x = ∑' i, c i • u n i x) →
    (∀ i, ∀ z ∈ Metric.closedBall a r, ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧
        ∀ n, ∀ x ∈ Metric.ball z η, ∀ y ∈ Metric.ball z η, ∀ v : E, ‖v‖ < η →
          ∀ᶠ h : E in 𝓝 0,
            ‖diff (u n i) (x + v) (y + v) h - diff (u n i) x y h‖ ≤
              ε * dist x y * ‖h‖) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      bounds U (fun x => f n x - f m x) (fun x => D n x - D m x) ε := by
  intro E F _ _ _ _ _ _ a r R hr hR U K f D bounds diff hd hb hc ι u D₀ c hD hsum hu hf hlocal
  refine uniformly_cauchy_values_and_uniform_translation_of_the_normalized_second_increments_give_cauchy_first_derivatives_in_lipschitz_norm
    a r R hr hR f hd hb hc ?_
  intro ε hε
  let b := (R - r) / 2
  let s := r + b
  have hb' : 0 < b := by unfold b; linarith
  have hs : s + b ≤ R := by unfold s b; linarith
  have hr' : r + b ≤ s := le_rfl
  have hU : U ⊆ Metric.ball a s := Metric.ball_subset_ball (by linarith)
  have hK : Metric.ball a s ⊆ K := Metric.ball_subset_ball (by linarith)
  obtain ⟨S, htail⟩ := summable_iff_vanishing_norm.mp hsum (ε / 4) (by positivity)
  let e := ε / 2 / ((∑ i ∈ S, ‖c i‖) + 1)
  have he : 0 < e := by unfold e; positivity
  choose δ hδ huse using fun i => column hb' hs hr' (hD i) he (fun n => u n i)
    (fun n => (hu n i).1) (fun n => (hu n i).2.2) (fun z hz => hlocal i z hz e he)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ S, t < δ i :=
    (eventually_all_finset S).mpr fun i _ => (gt_mem_nhds (hδ i) : ∀ᶠ t in 𝓝 (0 : ℝ), t < δ i).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ht, ht'⟩ := (hsmall.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
  refine ⟨min b t, lt_min hb' ht', fun n x hx y hy v hv => ?_⟩
  obtain ⟨hv', hvt⟩ := lt_min_iff.mp hv
  have hxv := move hr' hx hv'.le
  have hyv := move hr' hy hv'.le
  have hfin : ∀ᶠ h : E in 𝓝 0, ∀ i ∈ S,
      ‖changeAt (u n i) x y v h‖ ≤ e * dist x y * ‖h‖ :=
    (eventually_all_finset S).mpr fun i hi => huse i n x hx y hy v (hvt.trans (ht i hi))
  filter_upwards [hfin, Metric.ball_mem_nhds (0 : E) hb'] with h hhead hh
  have hh' : ‖h‖ < b := by simpa using hh
  have H (w) (hw : w ∈ K) : HasSum (fun i => c i • u n i w) (f n w) := by
    rw [hf n w hw]
    apply Summable.hasSum
    apply Summable.of_norm_bounded hsum
    intro i
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (((hu n i).2.1 w hw).1) (norm_nonneg _)
  have I (w) (hw : w ∈ Metric.ball a s) :
      HasSum (fun i => c i • (u n i (w + h) - u n i w)) (f n (w + h) - f n w) := by
    simpa only [smul_sub] using (H _ (move hs hw hh'.le)).sub (H w (hK hw))
  have total : HasSum (fun i => c i • changeAt (u n i) x y v h) (changeAt (f n) x y v h) := by
    simpa only [changeAt, smul_sub] using
      ((I _ hxv).sub (I _ hyv)).sub ((I x (hU hx)).sub (I y (hU hy)))
  change ‖changeAt (f n) x y v h‖ ≤ ε * dist x y * ‖h‖
  rw [mul_assoc]
  refine sum_estimate (e := e) S (fun i => ‖c i‖) D₀ hε (by positivity)
    (fun _ => norm_nonneg _) rfl htail total ?_ ?_
  · intro i hi
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hhead i hi) (norm_nonneg _)
  intro i
  have h₁ := mixed hb' hs (u n i) (hu n i).1 (hu n i).2.2 hxv hyv hh'
  have h₂ := mixed hb' hs (u n i) (hu n i).1 (hu n i).2.2 (hU hx) (hU hy) hh'
  rw [dist_eq_norm (x + v), add_sub_add_right_eq_sub, ← dist_eq_norm x y] at h₁
  rw [norm_smul, mul_assoc ‖c i‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold changeAt
  exact ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans (by linarith)

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheTotalForceNeedsAUniformLimitWhenEachColumnHasLocalControlOfTheTranslatedMixedDifferences

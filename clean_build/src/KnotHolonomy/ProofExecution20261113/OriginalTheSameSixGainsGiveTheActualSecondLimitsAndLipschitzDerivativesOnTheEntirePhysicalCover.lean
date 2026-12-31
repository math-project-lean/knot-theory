import KnotHolonomy.ProofExecution20261113.OriginalLocalBodyAndTimedLimitsDetermineTheSameEntriesOnTheEntireNormalizedGaugeWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheActualFourPhysicalRowsSupplyEveryCompactTimePieceAndEverySharedEndpointWithOneBound
import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
import KnotHolonomy.ProofExecution20261113.OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Filter MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
open OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open scoped BoundedContinuousFunction
open scoped Classical
set_option maxHeartbeats 315000000
set_option maxRecDepth 76000
set_option synthInstance.maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
open OriginalLocalBodyAndTimedLimitsDetermineTheSameEntriesOnTheEntireNormalizedGaugeWindow OriginalTheActualFourPhysicalRowsSupplyEveryCompactTimePieceAndEverySharedEndpointWithOneBound
set_option maxHeartbeats 542000000
set_option maxRecDepth 114000
set_option synthInstance.maxHeartbeats 3890000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSixGainsGiveTheActualSecondLimitsAndLipschitzDerivativesOnTheEntirePhysicalCover

universe u

private theorem derivative_bounds_give_lipschitz_limits
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E4} (ho : IsOpen Ω) (w : ℕ → E4 → F) (z : E4 → F)
    (hw : SameInteriorHolderLimit Ω (1/4) w z)
    (hd : (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (w n) x) ∧
      ∀ x ∈ Ω, DifferentiableAt ℝ z x)
    (hD : SameInteriorHolderLimit Ω (1/4) (fun n => fderiv ℝ (w n)) (fderiv ℝ z)) :
    SameInteriorHolderLimit Ω 1 w z := by
  intro K hK hsub good
  refine ⟨(hw K hK hsub).1, ?_⟩
  have cover :=
    local_common_bounds_and_uniform_limits_pass_to_compact_sets_at_every_lower_positive_exponent
      K hK w z
  obtain ⟨A, _, allExp⟩ := cover.1 1 zero_lt_one (by
    intro a ha
    obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hsub ha))
    have hC := isCompact_closedBall a r
    obtain ⟨L, hL, hvals, hders⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and
        (((hw _ hC hrΩ).2).and (hD _ hC hrΩ).2)).exists
    have estimate (f : E4 → F)
        (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
        (hv : ∀ x ∈ Metric.closedBall a r, ‖f x‖ ≤ L)
        (hb : ∀ x ∈ Metric.closedBall a r, ‖fderiv ℝ f x‖ ≤ L) :
        (∀ x ∈ Metric.ball a r, ‖f x‖ ≤ L) ∧
        ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
          ‖f x - f y‖ ≤ L * dist x y ^ (1 : ℝ) := by
      refine ⟨fun x hx => hv x (Metric.ball_subset_closedBall hx), ?_⟩
      intro x hx y hy
      rw [Real.rpow_one, dist_eq_norm]
      exact (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
        (fun t ht => hf t (hrΩ ht)) hb
        (Metric.ball_subset_closedBall hy) (Metric.ball_subset_closedBall hx)
    exact ⟨r, L, hr, hL,
      fun n => estimate (w n) (hd.1 n) (hvals.1 n).1 (hders.1 n).1,
      estimate z hd.2 hvals.2.1 hders.2.1⟩)
  have fixed : (∀ n, good A (w n)) ∧ good A z := allExp 1 zero_lt_one le_rfl
  filter_upwards [eventually_ge_atTop A] with L hL
  have enlarge (f : E4 → F) (hf : good A f) : good L f :=
    ⟨fun x hx => (hf.1 x hx).trans hL, fun x hx y hy =>
      (hf.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg dist_nonneg _))⟩
  exact ⟨fun n => enlarge (w n) (fixed.1 n), enlarge z fixed.2⟩

theorem the_same_finite_row_estimates_close_the_six_actual_steps_and_supply_the_lipschitz_derivative_stage_on_all_inner_windows :
  ∀ {I : Type u} (Ω : I → Set E4) (read : I → (Fin 4 → V) ≃L[ℝ] C)
      (w : I → ℕ → E4 → C) (z : I → E4 → C)
      (Y : I → Fin 4 → Fin 4 → ℕ → E4 → V),
    let B := Metric.closedBall (0 : E4) (1/8)
    ∀ (W : I → ℕ → Fin 4 → (↥B →ᵇ V)) (Z : I → Fin 4 → (↥B →ᵇ V)),
    (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ Metric.ball (0 : E4) (1/8)) →
    (∀ i n (x : ↥B), w i n x.val = read i (fun j => W i n j x)) →
    (∀ i (x : ↥B), z i x.val = read i (fun j => Z i j x)) →
    let a := fun i n x => (read i).symm (w i n x)
    let b := fun i x => (read i).symm (z i x)
    let Dw := fun i n => fderiv ℝ (w i n)
    let Dz := fun i => fderiv ℝ (z i)
    let stage := fun p : ℝ => p = 1/4 ∨ p = 7/12 ∨ p = 11/12
    let H := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (w i) (z i)
    let J₁ := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (Dw i) (Dz i)
    let first := ∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (w i n) x) ∧
      ∀ x ∈ Ω i, DifferentiableAt ℝ (z i) x
    let entries := fun (p : ℝ) (nextStep : Prop) =>
      ∀ i k l, ∃ f : ℕ → E4 → V,
        (∀ n, f n =ᵐ[(volume : Measure E4).restrict (Ω i)] Y i k l n) ∧
        SameInteriorHolderBounds (Ω i) p f ∧
        (nextStep → (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (f n) x) ∧
          SameInteriorHolderBounds (Ω i) p (fun n => fderiv ℝ (f n)))
    let second := ∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (Dw i n) x) ∧
      (∀ x ∈ Ω i, DifferentiableAt ℝ (Dz i) x) ∧
      SameInteriorHolderLimit (Ω i) (1/4) (fun n => fderiv ℝ (Dw i n)) (fderiv ℝ (Dz i))
    (H (1/4) ∧
     ((∀ p, stage p → H p → entries p False) →
       (∀ p, stage p → H p) ∧ first ∧ J₁ (1/4) ∧
       ((∀ p, stage p → H p → first → J₁ p → entries p True) →
         (∀ p, stage p → J₁ p) ∧ second))) →
    let finiteRows := fun (p : ℝ) (nextStep : Prop) =>
      let rowControl := fun (K : Set E4) (L : ℝ) (f : E4 → Fin 4 → V) =>
        (∀ x ∈ K, ‖f x‖ ≤ L) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ K, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
      (∀ i (K : Set E4), IsCompact K → K ⊆ Ω i →
        TendstoUniformlyOn (a i) (b i) atTop K ∧
        (nextStep → TendstoUniformlyOn (fun n => fderiv ℝ (a i n)) (fderiv ℝ (b i)) atTop K)) ∧
      ∀ {J : Type u} (s : Finset J) (i : J → I) (K : J → Set E4),
        (∀ j ∈ s, IsCompact (K j) ∧ K j ⊆ Ω (i j)) →
        ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ j ∈ s, ∀ D ⊆ K j,
          (∀ n, rowControl D L (a (i j) n)) ∧ rowControl D L (b (i j))
    let control := fun (W : Set E4) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E4 → V) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ (p : ℝ), stage p ∨ p = 1 → ∀ nextStep : Prop,
      finiteRows p nextStep → ∀ i k l,
    (∀ x ∈ Ω i, ∃ (U : Set E4) (L L' : ℝ) (a b : ℕ → E4 → V),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω i ∧ 0 < L ∧ 0 < L' ∧
      (∀ n, control U p nextStep L (a n)) ∧ (∀ n, control U p nextStep L' (b n)) ∧
      (∀ n, Y i k l n =ᵐ[(volume : Measure E4).restrict U] fun z => -(a n z + b n z)))) →
    first ∧ second ∧ H 1 ∧ J₁ 1 ∧ finiteRows 1 True ∧ entries 1 True := by
  intro I Ω read w z Y B W Z hΩ hw hz a b Dw Dz stage H J₁ first entries second
    gains finiteRows control supply
  have rows (p : ℝ) (nextStep : Prop) (h : H p) (d : nextStep → first ∧ J₁ p) :
      finiteRows p nextStep :=
    (the_same_interior_color_limits_supply_the_actual_rows_and_derivatives_on_each_finite_family_of_lifts
      Ω read w z W Z hΩ hw hz).2 p nextStep h d
  have assemble (p : ℝ) (hp : stage p ∨ p = 1) (nextStep : Prop)
      (hr : finiteRows p nextStep) : entries p nextStep := by
    have pos : 0 < p := by
      rcases hp with (h | h | h) | h <;> rw [h] <;> norm_num
    intro i k l
    exact local_almost_everywhere_sums_of_the_two_controlled_limits_supply_one_representative_and_its_true_interior_derivative
      (Ω i) p nextStep (Y i k l) (hΩ i).1 pos (supply p hp nextStep hr i k l)
  obtain ⟨_, hfirst, hJ, improve⟩ := gains.2 (by
    intro p hp h
    exact assemble p (.inl hp) False (rows p False h False.elim))
  obtain ⟨_, hsecond⟩ := improve (by
    intro p hp h d j
    exact assemble p (.inl hp) True (rows p True h (fun _ => ⟨d, j⟩)))
  have hLip : H 1 := fun i =>
    derivative_bounds_give_lipschitz_limits (hΩ i).1 (w i) (z i)
      (gains.1 i) (hfirst i) (hJ i)
  have jLip : J₁ 1 := fun i =>
    derivative_bounds_give_lipschitz_limits (hΩ i).1 (Dw i) (Dz i)
      (hJ i) ⟨(hsecond i).1, (hsecond i).2.1⟩ (hsecond i).2.2
  have endpoint := rows 1 True hLip (fun _ => ⟨hfirst, jLip⟩)
  exact ⟨hfirst, hsecond, hLip, jLip, endpoint, assemble 1 (.inr rfl) True endpoint⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSixGainsGiveTheActualSecondLimitsAndLipschitzDerivativesOnTheEntirePhysicalCover

import KnotHolonomy.ProofExecution20261113.OriginalBufferedLimitsAcrossTheSupportGiveOneHolderColumnBeforeAllTheActualGauges
import KnotHolonomy.ProofExecution20261113.OriginalTheSameDividedColumnSeriesPreservesBothHolderStepsAndTheActualPointwiseLimit
import KnotHolonomy.ProofExecution20261113.OriginalUniformNeighborhoodsForSequencesOfAllowedPhysicalAtomsSupplyTheSingleSharpBodyColumn

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology NNReal BigOperators Classical
open KnotHolonomy.ProofExecution20261113.OriginalBufferedLimitsAcrossTheSupportGiveOneHolderColumnBeforeAllTheActualGauges
open private uniform_pair_of_sequence_pairs restrict_observed_limit from
  KnotHolonomy.ProofExecution20261113.OriginalUniformNeighborhoodsForSequencesOfAllowedPhysicalAtomsSupplyTheSingleSharpBodyColumn
open private series_on_set derivative_on_interior from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameDividedColumnSeriesPreservesBothHolderStepsAndTheActualPointwiseLimit
set_option maxHeartbeats 344000000
set_option maxRecDepth 80000
set_option synthInstance.maxHeartbeats 3400000
set_option synthInstance.maxSize 5100

namespace KnotHolonomy.ProofExecution20261113.OriginalAnArbitraryAllowedTimeFamilyHasOnePriorColumnForItsWholeActualSeriesAndDerivative

private theorem limit_with_pointwise_budget
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : ℕ → ℕ → F) (z : ℕ → F) (u : ℕ → ℝ)
    (hu : Summable u) (hbound : ∀ i n, ‖g i n‖ ≤ u i)
    (hterm : ∀ i, Tendsto (g i) atTop (𝓝 (z i)))
    (hs : HasSum z (∑' i, z i)) :
    Tendsto (fun n => ∑' i, g i n) atTop (𝓝 (∑' i, z i)) := by
  have hunif := tendstoUniformly_tsum (f := g) hu hbound
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  have htails := Metric.tendstoUniformly_iff.mp hunif (ε / 3) hthird
  have htarget : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, z i) atTop
      (𝓝 (∑' i, z i)) := hs
  have hend := Metric.tendsto_nhds.mp htarget (ε / 3) hthird
  obtain ⟨s, hs₁, hs₂⟩ := (htails.and hend).exists
  have hfinite : Tendsto (fun n => ∑ i ∈ s, g i n) atTop
      (𝓝 (∑ i ∈ s, z i)) := by
    exact tendsto_finsetSum s (fun i _ => hterm i)
  filter_upwards [Metric.tendsto_nhds.mp hfinite (ε / 3) hthird] with n hn
  calc
    dist (∑' i, g i n) (∑' i, z i) ≤
        dist (∑' i, g i n) (∑ i ∈ s, g i n) +
        dist (∑ i ∈ s, g i n) (∑' i, z i) := dist_triangle _ _ _
    _ ≤ dist (∑' i, g i n) (∑ i ∈ s, g i n) +
        (dist (∑ i ∈ s, g i n) (∑ i ∈ s, z i) +
        dist (∑ i ∈ s, z i) (∑' i, z i)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add (hs₁ n) (add_lt_add hn hs₂)
    _ = ε := by ring

theorem the_same_cost_before_the_time_coefficients_controls_each_local_limit_and_the_entire_series :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : Set E) (p : ℝ) (nextStep : Prop) (allowed : ℕ → (ℕ → E → F) → Prop),
    IsCompact K → 0 < p → p ≤ 1 →
    let control := fun (W : Set E) (L : ℝ) (f : E → F) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ i, ∀ x ∈ K, ∀ Y : ℕ → ℕ → E → F, (∀ n, allowed i (Y n)) →
      ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ n, ∃ f : E → F,
        (∀ y ∈ Metric.ball x r, Tendsto (fun m => Y n m y) atTop (𝓝 (f y))) ∧
        control (Metric.ball x r) L f) →
    ∃ R : ℕ → ℝ≥0, ∀ c : ℕ → ℝ, Summable (fun i => ‖c i‖ * (R i : ℝ)) →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Y : ℕ → ℕ → ℕ → E → F) (W : ℕ → ℕ → E → F),
        (∀ n i, allowed i (Y n i)) →
        (∀ n, ∀ x ∈ K, ∃ d : ℕ → ℝ, Summable d ∧
          ∀ m i, ‖c i • Y n i m x‖ ≤ d i) →
        (∀ n m, ∀ x ∈ K, HasSum (fun i => c i • Y n i m x) (W n m x)) →
        let f := fun n i x => limUnder atTop (fun m => Y n i m x)
        let L := fun n x => ∑' i, c i • f n i x
        (∀ n i, ∀ x ∈ K, Tendsto (fun m => Y n i m x) atTop (𝓝 (f n i x))) ∧
        (∀ n i, control K (R i : ℝ) (f n i)) ∧
        (∀ n, control (interior K) C (L n)) ∧
        (∀ n, ∀ x ∈ K, Tendsto (fun m => W n m x) atTop (𝓝 (L n x))) := by
  intro E F _ _ _ _ _ K p nextStep allowed hK hp hp1 control hseq
  have hcolumn (i : ℕ) : ∃ R : ℝ≥0, ∀ Z, allowed i Z →
      let v := fun x => limUnder atTop (fun m => Z m x)
      (∀ x ∈ K, Tendsto (fun m => Z m x) atTop (𝓝 (v x))) ∧
      control K (R : ℝ) v := by
    let staged := fun (q : ℝ) (step : Prop) (Z : ℕ → E → F) =>
      q = p ∧ step = nextStep ∧ allowed i Z
    have h := OriginalBufferedLimitsAcrossTheSupportGiveOneHolderColumnBeforeAllTheActualGauges.one_column_controls_the_actual_pointwise_limit_and_its_derivative_after_support_and_patch_gluing
      K Set.univ hK staged (fun x _ hx => (hx (Set.mem_univ x)).elim)
    have hpatch : ∀ x ∈ K ∩ (Set.univ : Set E), ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
        ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ (step : Prop) (Z : ℕ → E → F),
          staged q step Z →
          ∃ v : E → F,
            (∀ y ∈ Metric.ball x r, Tendsto (fun m => Z m y) atTop (𝓝 (v y))) ∧
            control (Metric.ball x r) L v := by
      intro x hx
      let good := fun (r L : ℝ) (Z : ℕ → E → F) =>
        ∃ v : E → F,
          (∀ y ∈ Metric.ball x r, Tendsto (fun m => Z m y) atTop (𝓝 (v y))) ∧
          control (Metric.ball x r) L v
      obtain ⟨r, L, hr, hL, hall⟩ :=
        uniform_pair_of_sequence_pairs (allowed i) good
          (restrict_observed_limit (F := F) x p nextStep) (hseq i x hx.1)
      exact ⟨r, L, hr, hL, fun _ _ _ _ Z hZ => hall Z hZ.2.2⟩
    obtain ⟨D, hD, hglue⟩ := h (by
      intro x hx
      obtain ⟨r, L, hr, hL, hall⟩ := hpatch x hx
      refine ⟨r, L, hr, hL, ?_⟩
      intro q hq hq1 step Z hZ
      have he := hZ.1
      have hs := hZ.2.1
      subst q
      subst step
      exact hall p hq hq1 nextStep Z hZ)
    refine ⟨⟨D, hD.le⟩, ?_⟩
    intro Z hZ
    have hv := hglue p hp hp1 nextStep Z ⟨rfl, rfl, hZ⟩
    exact ⟨hv.1, hv.2.2⟩
  choose R hR using hcolumn
  refine ⟨R, ?_⟩
  intro c hc
  let D := fun i => (R i : ℝ)
  let u := fun i => ‖c i‖ * D i
  let C := max 1 (∑' i, u i)
  have hC : ∑' i, u i ≤ C := le_max_right _ _
  have hbudget : ∀ i, ‖c i‖ * D i ≤ u i := fun _ => le_rfl
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Y W ha hd hw f L
  have hv (n i : ℕ) := hR i (Y n i) (ha n i)
  have hf (n i : ℕ) : control K (D i) (f n i) := (hv n i).2
  have hseries (n : ℕ) :=
    series_on_set c D u C p K (f n) hc hC hbudget
      (fun i => (hf n i).1) (fun i => (hf n i).2.1)
  refine ⟨fun n i => (hv n i).1, hf, ?_, ?_⟩
  · intro n
    refine ⟨fun x hx => ((hseries n).1 x (interior_subset hx)).2,
      fun x hx y hy => (hseries n).2 x (interior_subset hx) y (interior_subset hy), ?_⟩
    intro hnext
    let df := fun i => fderiv ℝ (f n i)
    let Z := fun x => ∑' i, c i • df i x
    have hderiv (i : ℕ) := ((hf n i).2.2 hnext).1
    obtain ⟨hdseries, hdholder⟩ :=
      series_on_set c D u C p K df hc hC hbudget
        (fun i x hx => (hderiv i x hx).2) (fun i => ((hf n i).2.2 hnext).2)
    have hactual (x : E) (hx : x ∈ interior K) :
        HasFDerivAt (L n) (Z x) x :=
      derivative_on_interior c D u K (f n) hc hbudget hderiv x hx
        ((hseries n).1 x (interior_subset hx)).1.summable
    have heq (x : E) (hx : x ∈ interior K) :
        fderiv ℝ (L n) x = Z x := (hactual x hx).fderiv
    constructor
    · intro x hx
      rw [heq x hx]
      exact ⟨hactual x hx, (hdseries x (interior_subset hx)).2⟩
    · intro x hx y hy
      rw [heq x hx, heq y hy]
      exact hdholder x (interior_subset hx) y (interior_subset hy)
  · intro n x hx
    obtain ⟨d, hd', hb⟩ := hd n x hx
    have ht := limit_with_pointwise_budget (fun i m => c i • Y n i m x)
      (fun i => c i • f n i x) d hd' (fun i m => hb m i)
      (fun i => tendsto_const_nhds.smul ((hv n i).1 x hx)) ((hseries n).1 x hx).1
    exact ht.congr' (Eventually.of_forall fun m => (hw n m x hx).tsum_eq)

end KnotHolonomy.ProofExecution20261113.OriginalAnArbitraryAllowedTimeFamilyHasOnePriorColumnForItsWholeActualSeriesAndDerivative

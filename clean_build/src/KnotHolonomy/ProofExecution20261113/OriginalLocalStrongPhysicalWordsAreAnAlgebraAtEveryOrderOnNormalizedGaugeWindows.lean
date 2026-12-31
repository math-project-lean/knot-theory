import KnotHolonomy.ProofExecution20261113.OriginalAllInteriorOrdersOfTheFullLinearAndQuadraticSignedColorForcing
import KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakJetsOfTheActualVariableBilinearProductOnEverySmallerBall

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalStrongOrderedWeakJetsOfTheActualVariableBilinearProductOnEverySmallerBall
open private constant_color_jet from KnotHolonomy.ProofExecution20261113.OriginalAllInteriorOrdersOfTheFullLinearAndQuadraticSignedColorForcing

def KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows.StrongColorAt
    (k : ℕ) (x : V) (f : ℕ → V → C) : Prop :=
  ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Metric.ball (0 : V) 1 ∧
    let O := Metric.ball x R
    (∀ n, ContinuousOn (f n) O) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖f n z‖ ≤ B) ∧
    (∀ z ∈ O, CauchySeq (fun n => f n z)) ∧
    ∃ a : ℕ → Slots O,
      (∀ n, OrderedWeakJets O k (a n) ∧
        ((fun z => a n [] z) =ᵐ[(volume : Measure V).restrict O] f n)) ∧
      ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => a n l)

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows

private def Words (k : ℕ) (O : Set V) (f : ℕ → V → C) : Prop :=
  ∃ a : ℕ → Slots O,
    (∀ n, OrderedWeakJets O k (a n) ∧
      ((fun z => a n [] z) =ᵐ[(volume : Measure V).restrict O] f n)) ∧
    ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => a n l)

private def LocalData (k : ℕ) (O : Set V) (f : ℕ → V → C) : Prop :=
  (∀ n, ContinuousOn (f n) O) ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖f n z‖ ≤ B) ∧
  (∀ z ∈ O, CauchySeq (fun n => f n z)) ∧ Words k O f

private theorem small (x : V) (U : Set V) (h : U ∈ 𝓝 x) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Metric.closedBall x r ⊆ U := by
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have hs : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < R := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)
  filter_upwards [hs] with r hr
  exact (Metric.closedBall_subset_closedBall hr.le).trans hsub

private theorem shrink {k : ℕ} {x : V} {f : ℕ → V → C} (hf : StrongColorAt k x f) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), LocalData k (Metric.ball x r) f := by
  obtain ⟨R, hR, _, ht, ⟨B, hB, hb⟩, hc, a, ha, hca⟩ := hf
  have hs : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < R := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)
  filter_upwards [hs] with r hr
  let U := Metric.ball x R
  let O := Metric.ball x r
  have h : O ⊆ U := Metric.ball_subset_ball hr.le
  refine ⟨fun n => (ht n).mono h, ⟨B, hB, fun n z hz => hb n z (h hz)⟩,
    fun z hz => hc z (h hz), fun n l => physicalRestriction U O h (a n l), ?_, ?_⟩
  · intro n
    exact ⟨same_actual_ordered_weak_jets_restrict_to_the_smaller_patch U O h k (a n) (ha n).1,
      (same_physical_restriction_has_the_literal_read U O h (a n [])).trans
        (ae_mono (Measure.restrict_mono h le_rfl) (ha n).2)⟩
  · intro l hl
    exact (physicalRestriction U O h).uniformContinuous.comp_cauchySeq (hca l hl)

private theorem sumCauchy {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [CompleteSpace E]
    (a : ι → ℕ → E) (h : ∀ i, CauchySeq (a i)) :
    CauchySeq (fun n => ∑ i, a i n) := by
  choose b hb using fun i => cauchySeq_tendsto_of_complete (h i)
  have ht : Tendsto (fun n => ∑ i, a i n) atTop (𝓝 (∑ i, b i)) :=
    tendsto_finsetSum _ fun i _ => hb i
  exact ht.cauchySeq

private theorem sums {ι : Type} [Fintype ι] (k : ℕ) (O : Set V)
    (hO : IsCompact (closure O)) (f : ι → ℕ → V → C)
    (hf : ∀ i, LocalData k O (f i)) :
    LocalData k O (fun n z => ∑ i, f i n z) := by
  choose B hB hb using fun i => (hf i).2.1
  have hw : ∀ i, Words k O (f i) := fun i => (hf i).2.2.2
  unfold Words at hw
  choose a ha hc using hw
  refine ⟨fun n => continuousOn_finsetSum _ fun i _ => (hf i).1 n,
    ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB i, ?_⟩,
    fun z hz => sumCauchy (fun i n => f i n z) (fun i => (hf i).2.2.1 z hz),
    fun n l => ∑ i, a i n l, ?_, ?_⟩
  · intro n z hz
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i n z hz)
  · intro n
    refine ⟨same_finite_sum_of_original_twelve_coordinate_weak_jets O hO k
      (fun i => a i n) (fun i => (ha i n).1), ?_⟩
    refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i n [])).trans ?_
    filter_upwards [ae_all_iff.mpr (fun i => (ha i n).2)] with z hz
    exact Finset.sum_congr rfl fun i _ => hz i
  · intro l hl
    exact sumCauchy (fun i n => a i n l) (fun i => hc i l hl)


theorem bounded_continuous_strong_color_germs_allow_restriction_finite_sums_and_smooth_bilinear_products :
  ∀ (k : ℕ) (x : V), x ∈ Metric.ball (0 : V) 1 →
    (∀ (f : ℕ → V → C), StrongColorAt k x f →
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ j ≤ k,
        let O := Metric.ball x r
        ∃ a : ℕ → Slots O,
          (∀ n, OrderedWeakJets O j (a n) ∧
            ((fun z => a n [] z) =ᵐ[(volume : Measure V).restrict O] f n)) ∧
          ∀ l : List (Fin 4), l.length ≤ j → CauchySeq (fun n => a n l)) ∧
    (∀ (f g : ℕ → V → C), StrongColorAt k x f →
      (∀ᶠ z in 𝓝 x, ∀ n, f n z = g n z) → StrongColorAt k x g) ∧
    (∀ b : C, StrongColorAt k x (fun _ _ => b)) ∧
    (∀ {ι : Type} [Fintype ι] (f : ι → ℕ → V → C), (∀ i, StrongColorAt k x (f i)) →
      StrongColorAt k x (fun n z => ∑ i, f i n z)) ∧
    ∀ (f g : ℕ → V → C) (U : Set V) (T : V → C →L[ℝ] C →L[ℝ] C),
      StrongColorAt k x f → StrongColorAt k x g →
      IsOpen U → x ∈ U → ContDiffOn ℝ ∞ T U →
      StrongColorAt k x (fun n z => T z (f n z) (g n z)) := by
  intro k x hx
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have unit := small x _ (Metric.isOpen_ball.mem_nhds hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    filter_upwards [shrink hf] with r h
    intro j hj
    obtain ⟨a, ha, hc⟩ := h.2.2.2
    exact ⟨a, fun n => ⟨same_original_ordered_weak_jets_restrict_in_order
      _ j k hj (a n) (ha n).1, (ha n).2⟩, fun l hl => hc l (hl.trans hj)⟩
  · intro f g hf he
    obtain ⟨r, hr, hu, hf', he'⟩ :=
      (pos.and (unit.and ((shrink hf).and (small x {z | ∀ n, f n z = g n z} he)))).exists
    obtain ⟨ht, ⟨B, hB, hb⟩, hc, a, ha, hca⟩ := hf'
    have eq (z) (hz : z ∈ Metric.ball x r) : ∀ n, f n z = g n z :=
      he' (Metric.ball_subset_closedBall hz)
    refine ⟨r, hr, hu, fun n => (ht n).congr (fun z hz => (eq z hz n).symm),
      ⟨B, hB, ?_⟩, ?_, a, ?_, hca⟩
    · intro n z hz
      rw [← eq z hz n]
      exact hb n z hz
    · intro z hz
      rw [← funext (eq z hz)]
      exact hc z hz
    · intro n
      refine ⟨(ha n).1, (ha n).2.trans ?_⟩
      filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) (s := Metric.ball x r) Metric.isOpen_ball.measurableSet]
        with z hz using eq z hz n
  · intro b
    obtain ⟨r, hr, hu⟩ := (pos.and unit).exists
    have hm : volume (Metric.ball x r) < ⊤ :=
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        ((isCompact_closedBall x r).measure_lt_top)
    obtain ⟨c, hc, he⟩ := constant_color_jet _ hm k b
    exact ⟨r, hr, hu, fun _ => continuousOn_const, ⟨‖b‖, norm_nonneg _, fun _ _ _ => le_rfl⟩,
      fun _ _ => cauchySeq_const b, fun _ => c, fun _ => ⟨hc, he⟩, fun l _ => cauchySeq_const (c l)⟩
  · intro ι inst f hf
    obtain ⟨r, hr, hu, h⟩ := (pos.and (unit.and
      (Filter.eventually_all.mpr (fun i => shrink (hf i))))).exists
    exact ⟨r, hr, hu, sums k _ ((isCompact_closedBall x r).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall) f h⟩
  · intro f g U T hf hg hU hxU hT
    obtain ⟨R, hR, hunit, hsub, hf', hg'⟩ := (pos.and (unit.and
      ((small x U (hU.mem_nhds hxU)).and ((shrink hf).and (shrink hg))))).exists
    obtain ⟨tf, ⟨A, hA, hfa⟩, cf, a, ha, ca⟩ := hf'
    obtain ⟨tg, ⟨B, hB, hgb⟩, cg, b, hb, cb⟩ := hg'
    let O := Metric.ball x R
    let μ := (volume : Measure V).restrict O
    have hchart : Metric.closedBall x R ⊆
        {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} := by
      intro z hz i
      have hn : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hunit hz
      have hi : ‖z.ofLp i‖ < Real.pi :=
        (PiLp.norm_apply_le z i).trans_lt (hn.trans (by linarith [Real.pi_gt_three]))
      rw [Real.norm_eq_abs] at hi
      exact abs_lt.mp hi
    have he : ∀ᵐ z ∂μ, (∀ n, a n [] z = f n z) ∧ (∀ n, b n [] z = g n z) :=
      (ae_all_iff.mpr (fun n => (ha n).2)).and (ae_all_iff.mpr (fun n => (hb n).2))
    have hm : ∀ᵐ z ∂μ, z ∈ O := ae_restrict_mem Metric.isOpen_ball.measurableSet
    let r := R / 2
    have hr : 0 < r := half_pos hR
    have hrR : r < R := half_lt_self hR
    let D := Metric.ball x r
    have hDO : D ⊆ O := Metric.ball_subset_ball hrR.le
    have hDK : D ⊆ Metric.closedBall x R := hDO.trans Metric.ball_subset_closedBall
    obtain ⟨v, hv, cv⟩ :=
      smooth_variable_bilinear_products_preserve_the_full_actual_order_of_bounded_strong_color_jets_in_the_interior
        x R hR hchart hunit r hr hrR k a b (fun n => ⟨(ha n).1, (hb n).1⟩)
        (fun l hl => ⟨ca l hl, cb l hl⟩)
        ⟨max A B, hA.trans (le_max_left _ _), by
          filter_upwards [he, hm] with z hz hzo
          refine ⟨?_, ?_, ?_⟩
          · intro n
            rw [hz.1 n, hz.2 n]
            exact ⟨(hfa n z hzo).trans (le_max_left _ _),
              (hgb n z hzo).trans (le_max_right _ _)⟩
          · rw [funext hz.1]
            exact cf z hzo
          · rw [funext hz.2]
            exact cg z hzo⟩
        U hU (Metric.closure_ball_subset_closedBall.trans hsub) T hT
    obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn (f := T)
      (hT.continuousOn.mono hsub)
    have hM0 := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hR.le))
    refine ⟨r, hr, (Metric.closedBall_subset_ball hrR).trans
      (Metric.ball_subset_closedBall.trans hunit), fun n =>
      ((hT.continuousOn.mono (hDK.trans hsub)).clm_apply ((tf n).mono hDO)).clm_apply
        ((tg n).mono hDO), ⟨M * A * B, mul_nonneg (mul_nonneg hM0 hA) hB, ?_⟩,
      ?_, v, ?_, cv⟩
    · intro n z hz
      exact ((T z (f n z)).le_opNorm (g n z)).trans
        (mul_le_mul (((T z).le_opNorm (f n z)).trans
          (mul_le_mul (hM z (hDK hz)) (hfa n z (hDO hz)) (norm_nonneg _) hM0))
          (hgb n z (hDO hz)) (norm_nonneg _) (mul_nonneg hM0 hA))
    · intro z hz
      obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (cf z (hDO hz))
      obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (cg z (hDO hz))
      have ht : Continuous (fun p : C × C => T z p.1 p.2) :=
        ((T z).continuous.comp continuous_fst).clm_apply continuous_snd
      exact (ht.continuousAt.tendsto.comp (hu.prodMk_nhds hw)).cauchySeq
    · intro n
      refine ⟨(hv n).1, (hv n).2.trans ?_⟩
      have heD : ∀ᵐ z ∂(volume : Measure V).restrict D,
          (∀ j, a j [] z = f j z) ∧ (∀ j, b j [] z = g j z) :=
        ae_mono (Measure.restrict_mono hDO le_rfl) he
      filter_upwards [heD] with z hz
      exact congrArg₂ (fun u w => T z u w) (hz.1 n) (hz.2 n)

end KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ENNReal NNReal BigOperators
set_option maxHeartbeats 610000000
set_option maxRecDepth 129000
set_option synthInstance.maxHeartbeats 2500000
set_option synthInstance.maxSize 5600
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongLocalRowsWithSmallPositiveAndNegativeTailsGiveTheLiteralFullJetMetric

universe u

private theorem union_bound {P : Type u} [MeasurableSpace P] {μ : Measure P}
    {F : Type} [NormedAddCommGroup F] (f : P → F) {s t : Set P}
    (hs : MeasurableSet s) :
    eLpNorm f 2 (μ.restrict (s ∪ t)) ≤
      eLpNorm f 2 (μ.restrict s) + eLpNorm f 2 (μ.restrict t) := by
  have he : f = s.indicator f + sᶜ.indicator f := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  calc
    _ = eLpNorm (s.indicator f + sᶜ.indicator f) 2 (μ.restrict (s ∪ t)) :=
      congrArg (fun g : P → F => eLpNorm g 2 (μ.restrict (s ∪ t))) he
    _ ≤ eLpNorm (s.indicator f) 2 (μ.restrict (s ∪ t)) +
        eLpNorm (sᶜ.indicator f) 2 (μ.restrict (s ∪ t)) :=
      eLpNorm_add_le (by norm_num)
    _ ≤ _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hs,
        eLpNorm_indicator_eq_eLpNorm_restrict hs.compl,
        Measure.restrict_restrict hs, Measure.restrict_restrict hs.compl]
      refine add_le_add (eLpNorm_mono_measure f
        (Measure.restrict_mono inter_subset_left le_rfl))
        (eLpNorm_mono_measure f (Measure.restrict_mono ?_ le_rfl))
      intro x hx
      exact hx.2.resolve_left hx.1

private theorem combine_halves {ε : ℝ} (hε : 0 < ε) {a b : ℝ≥0∞}
    (ha : a < ENNReal.ofReal (ε / 2)) (hb : b < ENNReal.ofReal (ε / 2)) :
    a + b < ENNReal.ofReal ε := by
  have h := ENNReal.add_lt_add ha hb
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h
  exact h

theorem local_square_integrable_rows_on_a_cover_and_the_same_tight_tails_are_cauchy_in_the_full_unweighted_product :
  ∀ {P M : Type u} [MeasurableSpace P] [TopologicalSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure P) (q : P → M), Measurable q →
    ∀ {ι : Type} [Fintype ι] (E : ι → Type)
      [∀ i, NormedAddCommGroup (E i)] [∀ i, CompleteSpace (E i)]
      (z : ℕ → PiLp 2 (fun i => Lp (E i) 2 μ)),
      (∀ i, ∀ x : M, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          eLpNorm (fun p => z m i p - z n i p) 2 (μ.restrict (q ⁻¹' O)) < ENNReal.ofReal ε) →
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set M, IsCompact K ∧
        ∀ᶠ n in atTop, eLpNorm (z n i) 2 (μ.restrict (q ⁻¹' Kᶜ)) < ENNReal.ofReal ε) →
      CauchySeq z := by
  classical
  intro P M _ _ _ _ _ μ q hq ι _ E _ _ z hlocal htight
  have hc : ∀ i, CauchySeq (fun n => z n i) := by
    intro i
    let D : ℕ → ℕ → P → E i := fun m n p => z m i p - z n i p
    let Good : Set M → Prop := fun S =>
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        eLpNorm (D m n) 2 (μ.restrict (q ⁻¹' S)) < ENNReal.ofReal ε
    obtain ⟨U, hU⟩ := Classical.axiomOfChoice (hlocal i)
    have hfin : ∀ A : Finset M, Good (⋃ x ∈ A, U x) := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        intro ε hε
        refine ⟨0, fun m _ n _ => ?_⟩
        have hemp : (⋃ x ∈ (∅ : Finset M), U x) = ∅ := by simp
        rw [hemp, preimage_empty, ← eLpNorm_indicator_eq_eLpNorm_restrict MeasurableSet.empty]
        simpa using (ENNReal.ofReal_pos.mpr hε)
      | @insert x A _ ih =>
        rw [Finset.set_biUnion_insert]
        intro ε hε
        obtain ⟨L, hL⟩ := (hU x).2.2 (ε / 2) (half_pos hε)
        obtain ⟨R, hR⟩ := ih (ε / 2) (half_pos hε)
        refine ⟨max L R, ?_⟩
        intro m hm n hn
        rw [preimage_union]
        exact (union_bound (D m n) (hq (hU x).1.measurableSet)).trans_lt
          (combine_halves hε
            (hL m (le_max_left _ _ |>.trans hm) n (le_max_left _ _ |>.trans hn))
            (hR m (le_max_right _ _ |>.trans hm) n (le_max_right _ _ |>.trans hn)))
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨K, hK, ht⟩ := htight i (ε / 2 / 2) (half_pos (half_pos hε))
    obtain ⟨A, ha⟩ := hK.elim_finite_subcover U (fun x => (hU x).1)
      (fun x _ => mem_iUnion.mpr ⟨x, (hU x).2.1⟩)
    obtain ⟨L, hL⟩ := hfin A (ε / 2) (half_pos hε)
    obtain ⟨R, hR⟩ := eventually_atTop.1 ht
    refine ⟨max L R, ?_⟩
    intro m hm n hn
    have hmain := (eLpNorm_mono_measure (D m n) (p := 2)
      (Measure.restrict_mono (preimage_mono (f := q) ha) (le_refl μ))).trans_lt
        (hL m (le_max_left _ _ |>.trans hm) n (le_max_left _ _ |>.trans hn))
    have htail : eLpNorm (D m n) 2 (μ.restrict (q ⁻¹' Kᶜ)) < ENNReal.ofReal (ε / 2) :=
      (eLpNorm_sub_le (f := ⇑(z m i)) (g := ⇑(z n i)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_lt
        (combine_halves (half_pos hε)
          (hR m (le_max_right _ _ |>.trans hm)) (hR n (le_max_right _ _ |>.trans hn)))
    have hall := (union_bound (μ := μ) (D m n) (t := q ⁻¹' Kᶜ)
      (hq hK.isClosed.measurableSet)).trans_lt (combine_halves hε hmain htail)
    rw [← preimage_union, union_compl_self, preimage_univ, Measure.restrict_univ] at hall
    change dist (z m i) (z n i) < ε
    rw [Lp.dist_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hall
  have hex : ∀ i, ∃ y : Lp (E i) 2 μ, Tendsto (fun n => z n i) atTop (𝓝 y) :=
    fun i => cauchySeq_tendsto_of_complete (hc i)
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice hex
  have hp : Tendsto (fun n i => z n i) atTop (𝓝 y) := tendsto_pi_nhds.mpr hy
  exact ((PiLp.homeomorph 2 (fun i => Lp (E i) 2 μ)).symm.continuous.continuousAt.tendsto.comp
    hp).cauchySeq

end KnotHolonomy.ProofExecution20261113.OriginalStrongLocalRowsWithSmallPositiveAndNegativeTailsGiveTheLiteralFullJetMetric

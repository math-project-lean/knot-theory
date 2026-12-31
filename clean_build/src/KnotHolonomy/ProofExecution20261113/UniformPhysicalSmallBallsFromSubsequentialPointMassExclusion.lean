import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace KnotHolonomy.ProofExecution20261113.UniformPhysicalSmallBallsFromSubsequentialPointMassExclusion

universe u

theorem the_subsequential_exclusion_of_one_point_mass_gives_uniform_physical_small_balls :
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x : X) (μ : ℕ → FiniteMeasure X),
    (∀ f : ℕ → ℕ, ∃ (g : ℕ → ℕ) (L : FiniteMeasure X),
      StrictMono g ∧ Tendsto (μ ∘ f ∘ g) atTop (𝓝 L) ∧ (L : Measure X) {x} = 0) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ n : ℕ, (μ n : Measure X) (Metric.closedBall x r) < ε) ∧
    ∀ (f : ℕ → ℕ) (y : ℕ → X) (r : ℕ → ℝ), Tendsto y atTop (𝓝 x) →
      Tendsto r atTop (𝓝 0) →
      Tendsto (fun n => (μ (f n) : Measure X) (Metric.closedBall (y n) (r n))) atTop (𝓝 0) := by
  intro X _ _ _ x μ hsub
  have hu : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ n : ℕ, (μ n : Measure X) (Metric.closedBall x r) < ε := by
    intro ε hε
    by_contra hfail
    let ρ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    let B (n : ℕ) := Metric.closedBall x (ρ n)
    have hρ (n : ℕ) : 0 < ρ n := by unfold ρ; positivity
    have hbad (n : ℕ) : ∃ j : ℕ, ε ≤ (μ j : Measure X) (B n) := by
      by_contra hn
      exact hfail ⟨ρ n, hρ n, fun j => lt_of_not_ge fun hj => hn ⟨j, hj⟩⟩
    let f : ℕ → ℕ := fun n => (hbad n).choose
    obtain ⟨g, L, hg, hL, hx⟩ := hsub f
    have hB : Antitone B := by
      intro i j hij
      apply Metric.closedBall_subset_closedBall
      exact one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
        (add_le_add (Nat.cast_le.mpr hij) le_rfl)
    have hcap : (⋂ n, B n) = {x} := by
      ext z
      constructor
      · intro hz
        have hdist : dist z x ≤ 0 :=
          le_of_tendsto_of_tendsto tendsto_const_nhds
            tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun n => Metric.mem_closedBall.mp (mem_iInter.mp hz n))
        exact dist_le_zero.mp hdist
      · intro hz
        have he : z = x := hz
        subst z
        exact mem_iInter.mpr fun n => Metric.mem_closedBall_self (hρ n).le
    have ht := tendsto_measure_iInter_atTop (μ := (L : Measure X)) (s := B)
      (fun _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
      hB ⟨0, measure_ne_top _ _⟩
    rw [hcap, hx] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    have hp := FiniteMeasure.limsup_measure_closed_le_of_tendsto hL
      (F := B k) Metric.isClosed_closedBall
    apply (show (L : Measure X) (B k) < ε from hk).not_ge
    refine le_trans ?_ hp
    refine le_limsup_of_le (by isBoundedDefault) ?_
    intro b hb
    obtain ⟨i, hi, hbi⟩ := ((hg.tendsto_atTop.eventually (eventually_ge_atTop k)).and hb).exists
    exact ((hbad (g i)).choose_spec.trans (measure_mono (hB hi))).trans hbi
  refine ⟨hu, ?_⟩
  intro f y r hy hr
  have ht : Tendsto (fun n => r n + dist (y n) x) atTop (𝓝 0) := by
    simpa only [zero_add] using hr.add (tendsto_iff_dist_tendsto_zero.mp hy)
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun ε hε => ?_⟩
  · exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ b) hb).elim
  · obtain ⟨R, hR, hsmall⟩ := hu ε hε
    refine (ht.eventually (gt_mem_nhds hR)).mono fun n hn => ?_
    exact lt_of_le_of_lt (measure_mono (Metric.closedBall_subset_closedBall' (le_of_lt (show r n + dist (y n) x < R from hn))))
      (hsmall (f n))

end KnotHolonomy.ProofExecution20261113.UniformPhysicalSmallBallsFromSubsequentialPointMassExclusion

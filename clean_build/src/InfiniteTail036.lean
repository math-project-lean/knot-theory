import SignalRule036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Knot036.Tail

open Set Function MeasureTheory
open scoped ENNReal

/-- An unchanged positive slab mass along the tail forces infinite total
mass, by summing slabs with disjoint radial intervals. -/
theorem infinite_tail {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] (r : X → ℝ) (hr : Continuous r)
    (hx : ∃ x, r x = 3 / 2)
    (h : ∀ s : ℝ, 0 ≤ s → μ (slab r (1 + s)) = μ (slab r 1)) :
    μ univ = ⊤ := by
  let V : Set X := {x | 1 < r x ∧ r x < 2}
  have hV : IsOpen V := (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)
  obtain ⟨x, hx⟩ := hx
  have hVne : V.Nonempty := by
    refine ⟨x, ?_⟩
    change 1 < r x ∧ r x < 2
    rw [hx]
    norm_num
  have hVsub : V ⊆ slab r 1 := by
    intro y hy
    have hy₁ : 1 < r y := hy.1
    have hy₂ : r y < 2 := hy.2
    exact ⟨hy₁.le, by change r y ≤ (1 : ℝ) + 1; linarith⟩
  have hpos : 0 < μ (slab r 1) :=
    (IsOpen.measure_pos μ hV hVne).trans_le (measure_mono hVsub)
  let B (n : ℕ) := slab r (1 + 2 * (n : ℝ))
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_le measurable_const hr.measurable).inter
      (measurableSet_le hr.measurable measurable_const)
  have hdis : Pairwise (Disjoint on B) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro y hyi hyj
    change 1 + 2 * (i : ℝ) ≤ r y ∧ r y ≤ 1 + 2 * (i : ℝ) + 1 at hyi
    change 1 + 2 * (j : ℝ) ≤ r y ∧ r y ≤ 1 + 2 * (j : ℝ) + 1 at hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsucc : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith only [hyi.2, hyj.1, hsucc]
    · have hsucc : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith only [hyj.2, hyi.1, hsucc]
  have hsame (n : ℕ) : μ (B n) = μ (slab r 1) :=
    h (2 * (n : ℝ)) (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
  have htop : μ (⋃ n, B n) = ⊤ := by
    calc
      _ = ∑' n, μ (B n) := measure_iUnion hdis hB
      _ = ∑' _ : ℕ, μ (slab r 1) := tsum_congr hsame
      _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  apply top_unique
  rw [← htop]
  exact measure_mono (subset_univ _)

#print axioms infinite_tail

end Knot036.Tail

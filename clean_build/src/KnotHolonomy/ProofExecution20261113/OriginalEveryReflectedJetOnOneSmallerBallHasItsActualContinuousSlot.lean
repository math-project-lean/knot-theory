import KnotHolonomy.ProofExecution20261113.OriginalActualCompactNativeChartJetsHaveTheirContinuousValue
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (E4 Flat OrderedWeakJets)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 900000

local notation "C" => EuclideanSpace ℝ (Fin 3 × Fin 4)
open KnotHolonomy.ProofExecution20261113.OriginalActualCompactNativeChartJetsHaveTheirContinuousValue
open KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (Ball)

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryReflectedJetOnOneSmallerBallHasItsActualContinuousSlot

/-- A test supported in the inner window reads the same integral on the
outer domain. This assertion concerns arbitrary representatives. -/
private theorem supported_integral
    (U : Set E4) (f v : E4 → C) (hs : tsupport v ⊆ U) :
    (∫ z, inner ℝ (f z) (v z) ∂(Flat U)) =
      ∫ z, inner ℝ (f z) (v z) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hout : z ∉ tsupport v := fun h => hz (hs h)
  rw [image_eq_zero_of_notMem_tsupport hout, inner_zero_right]

/-- Transfer the row only where its representative is known. The two
uses of support avoid any assertion about the zero extension of an Lp row. -/
private theorem transfer_pairing
    {B O : Set E4} (hBO : B ⊆ O)
    (g : Lp C 2 (Flat B)) (f : Lp C 2 (Flat O))
    (hgf : (fun z => g z) =ᵐ[Flat B] fun z => f z)
    (v : E4 → C) (hs : tsupport v ⊆ B) :
    (∫ z, inner ℝ (g z) (v z) ∂(Flat B)) =
      ∫ z, inner ℝ (f z) (v z) ∂(Flat O) := by
  calc
    _ = ∫ z, inner ℝ (f z) (v z) ∂(Flat B) := by
      apply integral_congr_ae
      filter_upwards [hgf] with z hz
      rw [hz]
    _ = ∫ z, inner ℝ (f z) (v z) :=
      supported_integral B f v hs
    _ = ∫ z, inner ℝ (f z) (v z) ∂(Flat O) :=
      (supported_integral O f v (hs.trans hBO)).symm

/-- Restrict the whole family once, before choosing a suffix. In particular,
the resulting representatives do not depend on how a word is split. -/
private theorem inner_rows
    {B O : Set E4} (hBO : B ⊆ O)
    (jets : List (Fin 4) → Lp C 2 (Flat O)) :
    ∃ rows : List (Fin 4) → Lp C 2 (Flat B),
      ∀ w, (fun z => rows w z) =ᵐ[Flat B] fun z => jets w z := by
  have hμ : Flat B ≤ Flat O :=
    Measure.restrict_mono hBO le_rfl
  have hm (w : List (Fin 4)) :
      MemLp (fun z => jets w z) 2 (Flat B) :=
    (Lp.memLp (jets w)).mono_measure hμ
  let rows (w : List (Fin 4)) : Lp C 2 (Flat B) :=
    (hm w).toLp (fun z => jets w z)
  refine ⟨rows, ?_⟩
  intro w
  exact (hm w).coeFn_toLp

/-- Restriction commutes with the weak differentiation identity. In the
second integral the support argument applies to the directional derivative. -/
private theorem inner_rows_weak
    {B O : Set E4} (hBO : B ⊆ O) (n : ℕ)
    (jets : List (Fin 4) → Lp C 2 (Flat O))
    (hj : OrderedWeakJets O n jets)
    (rows : List (Fin 4) → Lp C 2 (Flat B))
    (hr : ∀ w, (fun z => rows w z) =ᵐ[Flat B] fun z => jets w z) :
    OrderedWeakJets B n rows := by
  intro w i hw v hv hc hs
  let e : E4 := EuclideanSpace.single i (1 : ℝ)
  let dv : E4 → C := fun z => fderiv ℝ v z e
  have hd : tsupport dv ⊆ tsupport v :=
    tsupport_fderiv_apply_subset ℝ e
  have hds : tsupport dv ⊆ B := hd.trans hs
  have hvo : tsupport v ⊆ O := hs.trans hBO
  calc
    _ = ∫ z, inner ℝ (jets (i :: w) z) (v z) ∂(Flat O) :=
      transfer_pairing hBO (rows (i :: w)) (jets (i :: w)) (hr (i :: w)) v hs
    _ = -(∫ z, inner ℝ (jets w z) (dv z) ∂(Flat O)) :=
      hj w i hw v hv hc hvo
    _ = -(∫ z, inner ℝ (rows w z) (dv z) ∂(Flat B)) :=
      congrArg Neg.neg (transfer_pairing hBO (rows w) (jets w) (hr w) dv hds).symm

/-- Prefixing three further derivatives to a fixed word consumes only the
three spare orders. The identity for a cons is definitional for this append. -/
private theorem three_more_orders
    (B : Set E4) (k : ℕ)
    (rows : List (Fin 4) → Lp C 2 (Flat B))
    (hr : OrderedWeakJets B (k + 3) rows)
    (w : List (Fin 4)) (hw : w.length ≤ k) :
    OrderedWeakJets B 3 (fun a => rows (a ++ w)) := by
  intro a i ha v hv hc hs
  have hlen : (a ++ w).length < k + 3 := by
    rw [List.length_append]
    omega
  exact hr (a ++ w) i hlen v hv hc hs

/-- Fix the chart and the compact core independently of both the weak
family and the maximal order. The bound on the chart radius is absolute. -/
private theorem choose_inner_chart
    (t : ℝ) (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      Metric.ball (0 : E4) (2 * s) ⊆ Metric.ball (0 : E4) (3 * t) ∧
      Metric.closedBall (0 : E4) (2 * s) ⊆ Ball ∧
      Metric.closedBall (0 : E4) s ⊆ Metric.ball (0 : E4) (2 * s) := by
  let s : ℝ := min (t / 2) (1 / 4)
  have hs : 0 < s := lt_min (by linarith) (by norm_num)
  have hs₁ : s ≤ t / 2 := min_le_left _ _
  have hs₂ : s ≤ 1 / 4 := min_le_right _ _
  have hst : s < t := by linarith
  have ho : 2 * s ≤ 3 * t := by linarith
  have hu : 2 * s < 1 := by linarith
  have hq : s < 2 * s := by linarith
  exact ⟨s, hs, hst, Metric.ball_subset_ball ho,
    Metric.closedBall_subset_ball hu, Metric.closedBall_subset_ball hq⟩

/-- The parent produces a single estimate for all third order families.
Only the continuous representative on the compact core is needed here. -/
private theorem chart_representatives
    (s : ℝ) (hs : 0 < s)
    (hu : Metric.closedBall (0 : E4) (2 * s) ⊆ Ball)
    (hq : Metric.closedBall (0 : E4) s ⊆ Metric.ball (0 : E4) (2 * s)) :
    let B := Metric.ball (0 : E4) (2 * s)
    let Q := Metric.closedBall (0 : E4) s
    ∀ a : List (Fin 4) → Lp C 2 (Flat B),
      OrderedWeakJets B 3 a →
      ∃ f : E4 → C, Continuous f ∧ (f =ᵐ[Flat Q] fun z => a [] z) := by
  let Q := Metric.closedBall (0 : E4) s
  have hr : 0 < 2 * s := by linarith
  have hc : IsCompact Q := isCompact_closedBall _ _
  obtain ⟨_, _, hall⟩ :=
    the_actual_ordered_h3_chart_rows_have_their_same_continuous_zero_value
      C (0 : E4) (2 * s) Q hr hu hc hq
  intro _B' _Q' a ha
  obtain ⟨f, hf, he, _, _⟩ := hall a ha
  exact ⟨f, hf, he⟩

/-- At one fixed order, first obtain an individual continuous value for
each admissible suffix. The two almost-everywhere statements refer to
different original measures and must both be transported to the inner ball. -/
private theorem values_at_each_suffix
    {O B Q V : Set E4}
    (hBO : B ⊆ O) (hQB : Q ⊆ B) (hVQ : V ⊆ Q)
    (hchart : ∀ a : List (Fin 4) → Lp C 2 (Flat B),
      OrderedWeakJets B 3 a →
      ∃ f : E4 → C, Continuous f ∧ (f =ᵐ[Flat Q] fun z => a [] z))
    (k : ℕ) (jets : List (Fin 4) → Lp C 2 (Flat O))
    (hj : OrderedWeakJets O (k + 3) jets) :
    ∀ w : List (Fin 4), w.length ≤ k →
      ∃ f : E4 → C, Continuous f ∧ (f =ᵐ[Flat V] fun z => jets w z) := by
  obtain ⟨rows, hr⟩ := inner_rows hBO jets
  have hweak : OrderedWeakJets B (k + 3) rows :=
    inner_rows_weak hBO (k + 3) jets hj rows hr
  have hVQμ : Flat V ≤ Flat Q :=
    Measure.restrict_mono hVQ le_rfl
  have hVBμ : Flat V ≤ Flat B :=
    Measure.restrict_mono (hVQ.trans hQB) le_rfl
  intro w hw
  let a : List (Fin 4) → Lp C 2 (Flat B) := fun b => rows (b ++ w)
  have ha : OrderedWeakJets B 3 a :=
    three_more_orders B k rows hweak w hw
  obtain ⟨f, hf, he⟩ := hchart a ha
  have hfirst : f =ᵐ[Flat V] fun z => rows w z :=
    he.filter_mono (ae_mono hVQμ)
  have hsecond : (fun z => rows w z) =ᵐ[Flat V] fun z => jets w z :=
    (hr w).filter_mono (ae_mono hVBμ)
  exact ⟨f, hf, hfirst.trans hsecond⟩

/-- Totalize the indexing function without imposing any regularity on a
row beyond the specified length. -/
private theorem choose_family
    {O V : Set E4} (k : ℕ)
    (jets : List (Fin 4) → Lp C 2 (Flat O))
    (h : ∀ w : List (Fin 4), w.length ≤ k →
      ∃ f : E4 → C, Continuous f ∧ (f =ᵐ[Flat V] fun z => jets w z)) :
    ∃ G : List (Fin 4) → E4 → C, ∀ w : List (Fin 4), w.length ≤ k →
      Continuous (G w) ∧ (G w =ᵐ[Flat V] fun z => jets w z) := by
  classical
  have hall (w : List (Fin 4)) :
      ∃ f : E4 → C, w.length ≤ k →
        Continuous f ∧ (f =ᵐ[Flat V] fun z => jets w z) := by
    by_cases hw : w.length ≤ k
    · obtain ⟨f, hf⟩ := h w hw
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun hle => (hw hle).elim⟩
  exact ⟨fun w => Classical.choose (hall w),
    fun w => Classical.choose_spec (hall w)⟩

/-- The radius is chosen before the order or the weak rows. All values
are compared to their original outer-domain representatives. -/
theorem every_reflected_jet_on_one_smaller_ball_has_its_actual_continuous_slot :
  ∀ t : ℝ, 0 < t →
    let O := Metric.ball (0 : E4) (3 * t)
    let μ := Flat O
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let V := Metric.ball (0 : E4) s
      ∀ (k : ℕ) (jets : List (Fin 4) → Lp C 2 μ),
        OrderedWeakJets O (k + 3) jets →
        ∃ G : List (Fin 4) → E4 → C, ∀ w : List (Fin 4), w.length ≤ k →
          Continuous (G w) ∧ (G w =ᵐ[Flat V] fun z => jets w z) := by
  intro t ht O μ
  obtain ⟨s, hs, hst, hBO, hu, hQB⟩ := choose_inner_chart t ht
  let B := Metric.ball (0 : E4) (2 * s)
  let Q := Metric.closedBall (0 : E4) s
  have hchart :
      ∀ a : List (Fin 4) → Lp C 2 (Flat B),
        OrderedWeakJets B 3 a →
        ∃ f : E4 → C, Continuous f ∧ (f =ᵐ[Flat Q] fun z => a [] z) :=
    chart_representatives s hs hu hQB
  refine ⟨s, hs, hst, ?_⟩
  intro V k jets hj
  have hVQ : V ⊆ Q := Metric.ball_subset_closedBall
  exact choose_family k jets
    (values_at_each_suffix hBO hQB hVQ hchart k jets hj)

private theorem checkedExpected :
  ∀ t : ℝ, 0 < t →
    let O := Metric.ball (0 : E4) (3 * t)
    let μ := Flat O
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let V := Metric.ball (0 : E4) s
      ∀ (k : ℕ) (jets : List (Fin 4) → Lp C 2 μ),
        OrderedWeakJets O (k + 3) jets →
        ∃ G : List (Fin 4) → E4 → C, ∀ w : List (Fin 4), w.length ≤ k →
          Continuous (G w) ∧ (G w =ᵐ[Flat V] fun z => jets w z) := every_reflected_jet_on_one_smaller_ball_has_its_actual_continuous_slot

end KnotHolonomy.ProofExecution20261113.OriginalEveryReflectedJetOnOneSmallerBallHasItsActualContinuousSlot

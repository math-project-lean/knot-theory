import KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceControlsBothTotalForcesOnEveryWindowOfTheActualCountableCover
import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheTotalForceNeedsAUniformLimitWhenEachColumnHasLocalControlOfTheTranslatedMixedDifferences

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
open scoped BoundedContinuousFunction
set_option maxHeartbeats 520000000
set_option maxRecDepth 94000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open OriginalOneSubsequenceControlsBothTotalForcesOnEveryWindowOfTheActualCountableCover OriginalOnlyTheTotalForceNeedsAUniformLimitWhenEachColumnHasLocalControlOfTheTranslatedMixedDifferences
set_option maxHeartbeats 640000000
set_option maxRecDepth 119000

namespace KnotHolonomy.ProofExecution20261113.OriginalCommonStrongLipschitzDifferencesForTheSixteenEntriesOfTheSameAlmostEverywhereForcing

universe u

theorem one_subsequence_turns_the_two_actual_local_series_into_the_joint_strong_lipschitz_differences_for_all_sixteen_entries :
  ∀ {I : Type u} [Countable I] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F],
    ∀ Ω : I → Set E,
    ∀ (μ : Measure E) (Y : I → Fin 4 → Fin 4 → ℕ → E → F),
    let control := fun (U : Set E) (L : ℝ) (g : E → F) =>
      (∀ x ∈ U, ‖g x‖ ≤ L) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * dist x y ^ (1 : ℝ)) ∧
      (∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ L) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * dist x y ^ (1 : ℝ)
    let diff := fun (u : E → F) (x y h : E) =>
      (u (x + h) - u x) - (u (y + h) - u y)
    let packet := fun (U : Set E) (f : ℕ → E → F) =>
      (∃ L : ℝ, 0 < L ∧ ∀ n, control U L (f n)) ∧
      ∃ (u : ℕ → ℕ → E → F) (D₀ c : ℕ → ℝ),
        (∀ i, 0 ≤ D₀ i) ∧ Summable (fun i => ‖c i‖ * D₀ i) ∧
        (∀ n i, control U (D₀ i) (u n i)) ∧
        (∀ n, ∀ x ∈ U, f n x = ∑' i, c i • u n i x) ∧
    (∀ i, ∀ z ∈ U, ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧
        ∀ n, ∀ x ∈ Metric.ball z η, ∀ y ∈ Metric.ball z η, ∀ v : E, ‖v‖ < η →
          ∀ᶠ h : E in 𝓝 0,
            ‖diff (u n i) (x + v) (y + v) h - diff (u n i) x y h‖ ≤
              ε * dist x y * ‖h‖)
    (∀ i k l, ∀ x ∈ Ω i, ∃ (U : Set E) (a b : ℕ → E → F),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω i ∧ packet U a ∧ packet U b ∧
      ∀ n, Y i k l n =ᵐ[μ.restrict U] fun z => -(a n z + b n z)) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∀ x ∈ Ω i, ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall x δ ⊆ Ω i ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      let O := Metric.ball x r
      let bounds := fun (b : E → F) (d : E → E →L[ℝ] F) (L : ℝ) =>
        (∀ z ∈ O, ‖b z‖ ≤ L ∧ ‖d z‖ ≤ L) ∧
        ∀ z ∈ O, ∀ y ∈ O, ‖d z - d y‖ ≤ L * dist z y
      ∀ k l : Fin 4, ∃ f : ℕ → E → F,
        let DD := fun n => fderiv ℝ (f n)
        (∀ n, f n =ᵐ[μ.restrict O] Y i k l (s n)) ∧
        (∀ n, ∀ z ∈ O, DifferentiableAt ℝ (f n) z) ∧
        (∀ n, ∃ L : ℝ, 0 < L ∧ bounds (f n) (DD n) L) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
          bounds (fun z => f n z - f m z) (fun z => DD n z - DD m z) ε := by
  intro I _ E F _ _ _ _ _ _ _ Ω μ Y control diff packet h
  let J := I × Fin 4 × Fin 4
  let P (j : J) (U : Set E) (a b : ℕ → E → F) :=
    packet U a ∧ packet U b ∧
      ∀ n, Y j.1 j.2.1 j.2.2 n =ᵐ[μ.restrict U] fun z => -(a n z + b n z)
  have lip {U : Set E} {g : ℕ → E → F} (hg : packet U g) :
      ∃ L : ℝ, 0 < L ∧ ∀ n, (∀ x ∈ U, ‖g n x‖ ≤ L) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖g n x - g n y‖ ≤ L * dist x y := by
    obtain ⟨L, hL, hc⟩ := hg.1
    refine ⟨L, hL, fun n => ⟨(hc n).1, ?_⟩⟩
    simpa only [Real.rpow_one] using (hc n).2.1
  have hM := one_countable_choice_of_windows_and_one_subsequence_give_local_cauchy_values_for_both_actual_forces
    (fun j : J => Ω j.1) P
  obtain ⟨s, hs, hwin⟩ := hM (by
    intro j x hx
    obtain ⟨U, a, b, ho, hxU, hU, ha, hb, hy⟩ := h j.1 j.2.1 j.2.2 x hx
    exact ⟨U, a, b, ho, hxU, hU, ⟨ha, hb, hy⟩, lip ha, lip hb⟩)
  refine ⟨s, hs, ?_⟩
  intro i x hx
  choose V A B R hw using fun k l : Fin 4 => hwin (i, k, l) x hx
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k l, t < R k l :=
    Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun l =>
      (gt_mem_nhds (hw k l).2.2.2.1 : ∀ᶠ t : ℝ in 𝓝 0, t < R k l).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hp⟩ := (hsmall.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
  refine ⟨δ, hp, ?_, ?_⟩
  · exact (Metric.closedBall_subset_closedBall (hδ 0 0).le).trans
      ((hw 0 0).2.2.2.2.1.trans (hw 0 0).2.1)
  intro r hr hrd O bounds k l
  obtain ⟨_, _, hP, _, hsub, hca, hcb⟩ := hw k l
  obtain ⟨ha, hb, hy⟩ := hP
  have hR := hrd.trans_lt (hδ k l)
  let K := Metric.ball x (R k l)
  have hK : K ⊆ V k l := Metric.ball_subset_closedBall.trans hsub
  have hclosed : Metric.closedBall x r ⊆ V k l :=
    (Metric.closedBall_subset_closedBall hR.le).trans hsub
  have hO : O ⊆ V k l := Metric.ball_subset_closedBall.trans hclosed
  have upgrade (g : ℕ → E → F) (hg : packet (V k l) g)
      (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        ∀ z ∈ K, ‖g (s n) z - g (s m) z‖ ≤ ε) :
      (∀ n, ∀ z ∈ O, HasFDerivAt (g (s n)) (fderiv ℝ (g (s n)) z) z) ∧
      (∃ L : ℝ, 0 < L ∧ ∀ n, bounds (g (s n)) (fderiv ℝ (g (s n))) L) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        bounds (fun z => g (s n) z - g (s m) z)
          (fun z => fderiv ℝ (g (s n)) z - fderiv ℝ (g (s m)) z) ε := by
    obtain ⟨⟨L, hL, hg'⟩, u, D, c, hD, hsum, hu, heq, hloc⟩ := hg
    have useControl (q : E → F) (d : ℝ) (hq : control (V k l) d q)
        (W : Set E) (hW : W ⊆ V k l) :
        (∀ z ∈ W, DifferentiableAt ℝ q z) ∧
        (∀ z ∈ W, ‖q z‖ ≤ d ∧ ‖fderiv ℝ q z‖ ≤ d) ∧
        ∀ z ∈ W, ∀ y ∈ W, ‖fderiv ℝ q z - fderiv ℝ q y‖ ≤ d * dist z y := by
      refine ⟨fun z hz => (hq.2.2.1 z (hW hz)).1.differentiableAt,
        fun z hz => ⟨hq.1 z (hW hz), (hq.2.2.1 z (hW hz)).2⟩, ?_⟩
      intro z hz y hyy
      simpa only [Real.rpow_one] using hq.2.2.2 z (hW hz) y (hW hyy)
    refine ⟨fun n z hz => ((hg' (s n)).2.2.1 z (hO hz)).1,
      ⟨L, hL, fun n => (useControl _ _ (hg' (s n)) O hO).2⟩, ?_⟩
    refine local_translations_of_each_column_and_one_summable_lipschitz_budget_suffice_for_the_actual_total_force
      x r (R k l) hr hR (fun n => g (s n))
      (fun n => (useControl _ _ (hg' (s n)) K hK).1)
      ⟨L, hL, fun n => (useControl _ _ (hg' (s n)) K hK).2⟩ hc
      (fun n => u (s n)) D c hD hsum
      (fun n j => useControl _ _ (hu (s n) j) K hK)
      (fun n z hz => heq (s n) z (hK hz)) ?_
    intro j z hz ε hε
    obtain ⟨η, hη, hh⟩ := hloc j z (hclosed hz) ε hε
    exact ⟨η, hη, fun n => hh (s n)⟩
  have combine {a b f : E → F} {da db df : E → E →L[ℝ] F} {L M : ℝ}
      (ba : bounds a da L) (bb : bounds b db M)
      (ef : ∀ z ∈ O, f z = -(a z + b z))
      (ed : ∀ z ∈ O, df z = -(da z + db z)) : bounds f df (L + M) := by
    constructor
    · intro z hz
      rw [ef z hz, ed z hz, norm_neg, norm_neg]
      exact ⟨(norm_add_le _ _).trans (add_le_add (ba.1 z hz).1 (bb.1 z hz).1),
        (norm_add_le _ _).trans (add_le_add (ba.1 z hz).2 (bb.1 z hz).2)⟩
    intro z hz y hyy
    rw [ed z hz, ed y hyy, show -(da z + db z) - -(da y + db y) =
      -((da z - da y) + (db z - db y)) by abel, norm_neg, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ba.2 z hz y hyy) (bb.2 z hz y hyy))
  obtain ⟨hda, ⟨L, hL, ba⟩, ca⟩ := upgrade (A k l) ha hca
  obtain ⟨hdb, ⟨M, hM', bb⟩, cb⟩ := upgrade (B k l) hb hcb
  let f (n : ℕ) (z : E) := -(A k l (s n) z + B k l (s n) z)
  have hd (n : ℕ) (z : E) (hz : z ∈ O) :
      HasFDerivAt (f n) (-(fderiv ℝ (A k l (s n)) z + fderiv ℝ (B k l (s n)) z)) z :=
    ((hda n z hz).add (hdb n z hz)).neg
  refine ⟨f, ?_⟩
  intro DD
  refine ⟨fun n => ae_restrict_of_ae_restrict_of_subset hO (hy (s n)).symm,
    fun n z hz => (hd n z hz).differentiableAt,
    fun n => ⟨L + M, add_pos hL hM',
      combine (ba n) (bb n) (fun _ _ => rfl) (fun z hz => (hd n z hz).fderiv)⟩, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := ca (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := cb (ε / 2) (half_pos hε)
  refine ⟨max N T, ?_⟩
  intro n hn m hm
  rw [← add_halves ε]
  refine combine (hN n (le_trans (le_max_left _ _) hn) m (le_trans (le_max_left _ _) hm))
    (hT n (le_trans (le_max_right _ _) hn) m (le_trans (le_max_right _ _) hm)) ?_ ?_
  · intro z _
    unfold f
    abel
  · intro z hz
    unfold DD
    rw [(hd n z hz).fderiv, (hd m z hz).fderiv]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalCommonStrongLipschitzDifferencesForTheSixteenEntriesOfTheSameAlmostEverywhereForcing

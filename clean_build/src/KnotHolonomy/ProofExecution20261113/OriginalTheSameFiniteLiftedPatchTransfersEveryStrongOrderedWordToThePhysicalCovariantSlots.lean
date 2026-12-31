import KnotHolonomy.ProofExecution20261113.OriginalEveryDenseSmoothFrameEstimateControlsTheActualUnweightedNativeSlotOfTheCompletion
import KnotHolonomy.ProofExecution20261113.OriginalStrongLocalRowsWithSmallPositiveAndNegativeTailsGiveTheLiteralFullJetMetric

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
set_option synthInstance.maxHeartbeats 3500000
set_option maxHeartbeats 840000000
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open OriginalEveryDenseSmoothFrameEstimateControlsTheActualUnweightedNativeSlotOfTheCompletion
open private union_bound combine_halves from KnotHolonomy.ProofExecution20261113.OriginalStrongLocalRowsWithSmallPositiveAndNegativeTailsGiveTheLiteralFullJetMetric
open scoped Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFiniteLiftedPatchTransfersEveryStrongOrderedWordToThePhysicalCovariantSlots

universe u

theorem the_actual_dense_native_comparison_and_every_small_lift_give_one_unweighted_local_cauchy_estimate :
  ∀ {P X : Type u} [MeasurableSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Type} [MeasurableSpace V] [TopologicalSpace V] [T2Space V] [BorelSpace V]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (μ : Measure P) (ν : Measure V)
    (U : Set P) (K : Set V) (q : V → P) (c : ℝ≥0∞) (D : ℝ)
    (A : X →L[ℝ] Lp E 2 μ)
    (R : List (Fin 4) → X →L[ℝ] Lp F 2 ν) (s : Set X),
    Dense s → MeasurableSet U → IsCompact K →
    AEMeasurable q (ν.restrict K) → c ≠ ⊤ → 0 ≤ D →
    μ.restrict U ≤ c • Measure.map q (ν.restrict K) →
    (∀ x ∈ s, ∀ᵐ z ∂(ν.restrict K), ‖A x (q z)‖ ≤ D *
      ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖R (List.ofFn a) x z‖) →
    ∀ x : ℕ → X,
      (∀ l : List (Fin 4), l.length ≤ k → ∀ z ∈ K, ∃ O : Set V, IsOpen O ∧ z ∈ O ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          eLpNorm (fun y => R l (x m) y - R l (x n) y) 2 (ν.restrict O) < ENNReal.ofReal ε) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        eLpNorm (fun p => A (x m) p - A (x n) p) 2 (μ.restrict U) < ENNReal.ofReal ε := by
  intro P X _ _ _ V _ _ _ _ E F _ _ _ _ k μ ν U K q c D A R s hs hU hK hq hc hD hμ hcore x hlocal
  let W : (Σ j : Fin (k+1), Fin j.val → Fin 4) → X →L[ℝ] Lp F 2 ν :=
    fun i => R (List.ofFn i.2)
  have hword : ∀ y ∈ s, ∀ᵐ z ∂(ν.restrict K),
      ‖A y (q z)‖ ≤ D * ∑ i, ‖W i y z‖ := by
    intro y hy
    exact (hcore y hy).mono fun z hz => by
      rw [Fintype.sum_sigma]
      exact hz
  obtain ⟨_, _, _, transfer⟩ :=
    the_literal_local_estimate_from_smooth_coordinate_words_passes_to_every_native_jet_without_changing_its_measure
      μ ν U K q c D A W s hs hU hK.measurableSet hq hc hD hμ hword
  apply transfer x
  intro i
  have hlen : (List.ofFn i.2).length ≤ k := by
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ i.1.isLt
  obtain ⟨O, hO⟩ := Classical.axiomOfChoice
    (fun z : K => hlocal (List.ofFn i.2) hlen z.val z.property)
  let f : ℕ → ℕ → V → F := fun m n y => W i (x m) y - W i (x n) y
  let Good : Set V → Prop := fun S =>
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      eLpNorm (f m n) 2 (ν.restrict S) < ENNReal.ofReal ε
  have hfin : ∀ T : Finset K, Good (⋃ z ∈ T, O z) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro ε hε
      refine ⟨0, fun m _ n _ => ?_⟩
      have hemp : (⋃ z ∈ (∅ : Finset K), O z) = ∅ := by simp
      rw [hemp, ← eLpNorm_indicator_eq_eLpNorm_restrict MeasurableSet.empty]
      simpa using (ENNReal.ofReal_pos.mpr hε)
    | @insert z T _ ih =>
      rw [Finset.set_biUnion_insert]
      intro ε hε
      obtain ⟨L, hL⟩ := (hO z).2.2 (ε / 2) (half_pos hε)
      obtain ⟨B, hB⟩ := ih (ε / 2) (half_pos hε)
      refine ⟨max L B, ?_⟩
      intro m hm n hn
      exact (union_bound (f m n) (hO z).1.measurableSet).trans_lt
        (combine_halves hε
          (hL m (le_max_left _ _ |>.trans hm) n (le_max_left _ _ |>.trans hn))
          (hB m (le_max_right _ _ |>.trans hm) n (le_max_right _ _ |>.trans hn)))
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover O (fun z => (hO z).1)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, (hO ⟨z, hz⟩).2.1⟩)
  intro ε hε
  obtain ⟨N, hN⟩ := hfin T ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  exact (eLpNorm_mono_measure (f m n) (p := 2)
    (Measure.restrict_mono hT (le_refl ν))).trans_lt (hN m hm n hn)

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFiniteLiftedPatchTransfersEveryStrongOrderedWordToThePhysicalCovariantSlots

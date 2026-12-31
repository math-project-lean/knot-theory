import KnotHolonomy.ProofExecution20261113.OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision
import KnotHolonomy.ProofExecution20261113.OriginalASDRankedCompactificationHasItsExactBoundary
import KnotHolonomy.ProofExecution20261113.OriginalCompactifiedReducerFindsItsActualBrokenTail

noncomputable section
open Set Filter TopologicalSpace
open scoped _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalReducerForcesItsActualEscapingSequence

universe u w b z c

open OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision (actualAtlas)
open private expToNNRealChart from
    KnotHolonomy.ProofExecution20261113.OriginalASDRankedCompactificationHasItsExactBoundary

set_option maxHeartbeats 1800000 in
theorem the_same_original_reducer_forces_its_actual_sequence_without_unbroken_subsequences :
    ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    (M : Type w) [TopologicalSpace M] [T2Space M] (q : X → M)
    (z₀ : M) (r : OpenPartialHomeomorph M NNReal)
    (h : {m : M // m ≠ z₀} → OpenPartialHomeomorph M ℝ),
    Continuous q → Function.Surjective q →
    z₀ ∈ r.source → r z₀ = 0 →
    (∀ m : {m : M // m ≠ z₀}, m.val ∈ (h m).source ∧ z₀ ∉ (h m).source) →
    ∃ y : ℕ → X,
      (∀ m : M, ∃ U : Set M, IsOpen U ∧ m ∈ U ∧ ∀ᶠ n in atTop, q (y n) ∉ U) ∧
      (∀ f : ℕ → ℕ, StrictMono f → ∀ m : M, ¬ Tendsto ((q ∘ y) ∘ f) atTop (nhds m)) ∧
      ∀ (B : Type b) (Q : Type z) (V : Type c) (left : B → V) (right : Q → V)
        (keep : B → Q → Prop),
        ((∃ f : ℕ → ℕ, StrictMono f ∧ ∃ m : M, Tendsto ((q ∘ y) ∘ f) atTop (nhds m)) ∨
          (∃ b₀ : B, ∃ a₁ : Q, left b₀ = right a₁ ∧ keep b₀ a₁)) →
        ∃ p : ↥{p : B × Q | left p.1 = right p.2}, keep p.val.1 p.val.2 := by
  classical
  intro X _ _ M _ _ q z₀ r h hq hsur hz hr hh
  let chart : M → OpenPartialHomeomorph M NNReal := fun m =>
    if hm : m = z₀ then r else (h ⟨m,hm⟩).trans expToNNRealChart
  have ha : actualAtlas {z₀} chart := by
    intro m
    by_cases hm : m = z₀
    · subst m
      rw [show chart z₀ = r by simp only [chart, dif_pos rfl]]
      refine ⟨hz, ?_⟩
      intro y hy
      rw [Set.mem_singleton_iff]
      exact ⟨fun he => r.injOn hy hz (he.trans hr.symm), fun he => (congrArg r he).trans hr⟩
    · let a : {m : M // m ≠ z₀} := ⟨m, hm⟩
      have hc : chart m = (h a).trans expToNNRealChart := by
        simp only [chart, dif_neg hm]
        <;> rfl
      rw [hc]
      refine ⟨⟨(hh a).1, Set.mem_univ _⟩, ?_⟩
      intro y hy
      constructor
      · intro he
        have hbad : Real.exp (h a y) = 0 :=
          congrArg (fun t : NNReal => (t : ℝ)) he
        exact ((Real.exp_pos _).ne' hbad).elim
      · intro he
        have hy' : y ∈ (h a).source := hy.1
        rw [Set.mem_singleton_iff] at he
        exact ((hh a).2 (he ▸ hy')).elim
  have hnc : ¬ IsCompact (Set.univ : Set M) := by
    intro hcomp
    letI : CompactSpace M := ⟨hcomp⟩
    obtain ⟨n, arcs, V, k, cells, hsub⟩ :=
      OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision.the_actual_compact_atlas_has_its_finite_arc_subdivision
        M {z₀} chart ha
    obtain ⟨_, y, hy, hne, _⟩ :=
      OriginalCompactifiedReducerFindsItsActualBrokenTail.the_same_boundary_component_has_its_actual_second_boundary
        M chart {z₀} n k arcs V cells z₀ ha hsub (Set.mem_singleton _)
    exact hne (Set.mem_singleton_iff.mp hy)
  by_contra hno
  apply hnc
  refine isCompact_iff_finite_subcover.mpr ?_
  intro ι U hUOpen hCov
  obtain ⟨s, hsCount, hsUnion⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun i => q ⁻¹' U i)
      (fun i => (hUOpen i).preimage hq)
  have hcovered (m : M) : ∃ i ∈ s, m ∈ U i := by
    obtain ⟨x,rfl⟩ := hsur m
    have hu : x ∈ ⋃ i ∈ s, q ⁻¹' U i := by
      rw [hsUnion]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCov (Set.mem_univ (q x)))
      exact Set.mem_iUnion.mpr ⟨i,hi⟩
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hu
    exact ⟨i, hi, Set.mem_preimage.mp hxi⟩
  obtain ⟨i₀, hi₀, _⟩ := hcovered z₀
  obtain ⟨g, hgRange⟩ := hsCount.exists_eq_range ⟨i₀, hi₀⟩
  have hCovNat (m : M) : ∃ k : ℕ, m ∈ U (g k) := by
    obtain ⟨i, hi, hmi⟩ := hcovered m
    rw [hgRange] at hi
    obtain ⟨k,rfl⟩ := hi
    exact ⟨k, hmi⟩
  by_contra hNoFin
  have hMiss : ∀ n : ℕ, ∃ x : X, ∀ k ≤ n, q x ∉ U (g k) := by
    intro n
    by_contra hNoMiss
    refine hNoFin ⟨(Finset.range (n + 1)).image g, ?_⟩
    intro z _
    obtain ⟨x,rfl⟩ := hsur z
    have hzHit : ∃ k ≤ n, q x ∈ U (g k) := by
      by_contra hzNone
      exact hNoMiss ⟨x, fun k hk hzk => hzNone ⟨k, hk, hzk⟩⟩
    obtain ⟨k, hkLe, hzk⟩ := hzHit
    refine Set.mem_iUnion₂.mpr ⟨g k, ?_, hzk⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkLe), rfl⟩
  let y : ℕ → X := fun n => Classical.choose (hMiss n)
  have havoid : ∀ n : ℕ, ∀ k ≤ n, q (y n) ∉ U (g k) := fun n => Classical.choose_spec (hMiss n)
  have hn (f : ℕ → ℕ) (hf : StrictMono f) (m : M) :
      ¬ Tendsto ((q ∘ y) ∘ f) atTop (nhds m) := by
    intro ht
    obtain ⟨k, hmk⟩ := hCovNat m
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually ((hUOpen (g k)).mem_nhds hmk))
    exact havoid (f (max N k)) k ((le_max_right N k).trans (hf.id_le _))
      (hN _ (le_max_left N k))
  refine hno ⟨y, ?_, hn, ?_⟩
  · intro m
    obtain ⟨k, hmk⟩ := hCovNat m
    exact ⟨U (g k), hUOpen _, hmk, eventually_atTop.mpr ⟨k, fun n hn' => havoid n k hn'⟩⟩
  · intro B Q V left right keep hex
    rcases hex with ⟨f, hf, m, ht⟩ | ⟨b₀, a₁, he, hm⟩
    · exact (hn f hf m ht).elim
    · exact ⟨⟨(b₀, a₁), he⟩, hm⟩

end KnotHolonomy.ProofExecution20261113.OriginalReducerForcesItsActualEscapingSequence

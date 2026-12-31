import KnotHolonomy.Unknotting.DiagramEquivalence.ProjectionDiagram
import Mathlib.Data.Finset.Sort

/-!
# Actual height orders at a projected multiple point

Distinct points of an actual spatial embedding lying over one planar point
have distinct third coordinates. Sorting these actual real values constructs
the finite height permutation required by a Reidemeister III generator.
Continuity preserves every strict comparison in a common neighborhood.
No height permutation or consistent over-order is assumed as extra data.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CriticalHeightOrder
open PlanarLift

/-- A finite family of distinct real heights has a genuine permutation of ranks. -/
theorem exists_rank {n : ℕ} (h : Fin n → ℝ) (hi : Injective h) :
    ∃ rank : Equiv.Perm (Fin n), ∀ i j, rank i < rank j ↔ h i < h j := by
  classical
  let e : Fin n ≃ Set.range h := Equiv.ofInjective h hi
  letI : Fintype (Set.range h) := Fintype.ofEquiv (Fin n) e
  have hc : Fintype.card (Set.range h) = n := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  let q : Fin n ≃o Set.range h := Fintype.orderIsoFinOfCardEq (Set.range h) hc
  refine ⟨e.trans q.symm.toEquiv, ?_⟩
  intro i j
  change q.symm (e i) < q.symm (e j) ↔ h i < h j
  rw [q.symm.lt_iff_lt]
  change (e i).val < (e j).val ↔ h i < h j
  simp [e]

/-- Every strict height comparison persists, simultaneously, near the base point. -/
theorem exists_uniform_rank {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : Fin n → X → ℝ) (x₀ : X) (hc : ∀ i, ContinuousAt (h i) x₀)
    (hi : Injective (fun i => h i x₀)) :
    ∃ rank : Equiv.Perm (Fin n),
      (∀ i j, rank i < rank j ↔ h i x₀ < h j x₀) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ i j, h i x < h j x ↔ rank i < rank j := by
  obtain ⟨rank, hrank⟩ := exists_rank (fun i => h i x₀) hi
  refine ⟨rank, hrank, ?_⟩
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : i = j
  · subst j
    exact Filter.Eventually.of_forall (by simp)
  have hne : h i x₀ ≠ h j x₀ := fun he => hij (hi he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hn := (hc i).eventually_lt (hc j) hlt
    filter_upwards [hn] with x hx
    simp [hx, (hrank i j).mpr hlt]
  · have hn := (hc j).eventually_lt (hc i) hgt
    filter_upwards [hn] with x hx
    have hnot : ¬ rank i < rank j := by
      intro h
      exact (not_lt_of_gt hgt) ((hrank i j).mp h)
    simp [not_lt_of_gt hx, hnot]

/-- Actual spatial injectivity makes heights distinct on an actual projected fibre. -/
theorem heights_injective_of_projected_fibre {n : ℕ} {f : Circle → Space}
    (hi : Injective f) (nodes : Fin n → Circle) (hn : Injective nodes)
    (hp : ∀ i j, projection (f (nodes i)) = projection (f (nodes j))) :
    Injective (fun i => f (nodes i) 2) := by
  intro i j hh
  apply hn
  apply hi
  funext k
  fin_cases k
  · exact congrFun (hp i j) 0
  · exact congrFun (hp i j) 1
  · exact hh

/-- The local height permutation is derived from an actual embedded fibre. -/
theorem exists_projected_fibre_rank {n : ℕ} {f : Circle → Space}
    (hi : Injective f) (nodes : Fin n → Circle) (hn : Injective nodes)
    (hp : ∀ i j, projection (f (nodes i)) = projection (f (nodes j))) :
    ∃ rank : Equiv.Perm (Fin n),
      ∀ i j, rank j < rank i ↔ f (nodes i) 2 > f (nodes j) 2 := by
  obtain ⟨rank, hr⟩ := exists_rank (fun i => f (nodes i) 2)
    (heights_injective_of_projected_fibre hi nodes hn hp)
  exact ⟨rank, fun i j => hr j i⟩

/-- A genuine triple fibre has the coherent order used by the fixed RIII model. -/
theorem exists_riii_over_order {f : Circle → Space}
    (hi : Injective f) (nodes : Fin 3 → Circle) (hn : Injective nodes)
    (hp : ∀ i j, projection (f (nodes i)) = projection (f (nodes j))) :
    ∃ rank : Equiv.Perm (Fin 3), ∀ i j s t,
      Reidemeister.riiiOver rank i s j t = decide (f (nodes i) 2 > f (nodes j) 2) := by
  classical
  obtain ⟨rank, hr⟩ := exists_projected_fibre_rank hi nodes hn hp
  refine ⟨rank, ?_⟩
  intro i j s t
  simp only [Reidemeister.riiiOver, hr]

end KnotHolonomy.Unknotting.DiagramEquivalence.CriticalHeightOrder

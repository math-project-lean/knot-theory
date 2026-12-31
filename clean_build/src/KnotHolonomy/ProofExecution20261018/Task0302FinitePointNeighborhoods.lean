import KnotHolonomy.Handoff20261011.TargetLinkingGaussMap

/-!
# Actual disjoint open neighborhoods of finitely many distinct points

Inside each prescribed open window, keep the points strictly closer to its
designated point than to every other point.  There are finitely many distance
comparisons, hence the resulting set is open.  Injectivity supplies membership
of the designated point, and opposite strict comparisons give disjointness.

This construction supplies neighborhood separation for finite relative
localization.  No disjoint-neighborhood witness, fibre classification, local
degree, or numerical coefficient is an input.
-/

set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.FinitePointNeighborhoods

universe u
variable {X : Type u} [MetricSpace X] {k : ℕ}

/-- A direct finite distance-comparison construction inside the prescribed
window.  No radius or separation certificate is chosen as an input. -/
def pointNeighborhood (p : Fin k → X) (W : Fin k → Set X) (i : Fin k) : Set X :=
  W i ∩ ⋂ j : Fin k, {x : X | i = j ∨ dist x (p i) < dist x (p j)}

theorem pointNeighborhood_subset (p : Fin k → X) (W : Fin k → Set X) (i : Fin k) :
    pointNeighborhood p W i ⊆ W i := fun _ hx => hx.1

theorem pointNeighborhood_isOpen (p : Fin k → X) (W : Fin k → Set X)
    (hW : ∀ i, IsOpen (W i)) (i : Fin k) : IsOpen (pointNeighborhood p W i) := by
  apply (hW i).inter
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simpa only [hij, true_or, Set.ofPred_true] using (isOpen_univ : IsOpen (univ : Set X))
  · simpa only [hij, false_or, id_eq] using
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Distinctness of the supplied points, together with membership in the
prescribed windows, places each point in its actual constructed neighborhood. -/
theorem point_mem_pointNeighborhood (p : Fin k → X) (hp : Injective p)
    (W : Fin k → Set X) (hmem : ∀ i, p i ∈ W i) (i : Fin k) :
    p i ∈ pointNeighborhood p W i := by
  refine ⟨hmem i, mem_iInter.mpr ?_⟩
  intro j
  by_cases hij : i = j
  · exact Or.inl hij
  · exact Or.inr (by simpa only [dist_self] using dist_pos.mpr (hp.ne hij))

/-- The two opposing strict distance comparisons exclude every possible
intersection; disjointness is proved rather than required. -/
theorem pointNeighborhood_pairwise_disjoint (p : Fin k → X) (W : Fin k → Set X) :
    Pairwise (fun i j => Disjoint (pointNeighborhood p W i) (pointNeighborhood p W j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  have hlt : dist x (p i) < dist x (p j) := (mem_iInter.mp hi.2 j).resolve_left hij
  have hgt : dist x (p j) < dist x (p i) := (mem_iInter.mp hj.2 i).resolve_left hij.symm
  exact lt_asymm hlt hgt

/-- A concrete supplier of the finite open neighborhoods, valid also for
zero or one point without exceptional separation assumptions. -/
theorem exists_disjoint_open_neighborhoods (p : Fin k → X) (hp : Injective p)
    (W : Fin k → Set X) (hW : ∀ i, IsOpen (W i)) (hmem : ∀ i, p i ∈ W i) :
    ∃ U : Fin k → Set X,
      (∀ i, IsOpen (U i)) ∧ (∀ i, p i ∈ U i) ∧ (∀ i, U i ⊆ W i) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) :=
  ⟨pointNeighborhood p W, pointNeighborhood_isOpen p W hW,
    point_mem_pointNeighborhood p hp W hmem, pointNeighborhood_subset p W,
    pointNeighborhood_pairwise_disjoint p W⟩

/-- The same actual construction on the original period-one FIRST/SECOND
torus, with its existing metric topology and the same supplied points. -/
theorem exists_disjoint_open_torus_neighborhoods
    (p : Fin k → KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.Torus) (hp : Injective p)
    (W : Fin k → Set KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.Torus)
    (hW : ∀ i, IsOpen (W i)) (hmem : ∀ i, p i ∈ W i) :
    ∃ U : Fin k → Set KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.Torus,
      (∀ i, IsOpen (U i)) ∧ (∀ i, p i ∈ U i) ∧ (∀ i, U i ⊆ W i) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) :=
  exists_disjoint_open_neighborhoods p hp W hW hmem

end KnotHolonomy.ProofExecution20261018.Task0302.FinitePointNeighborhoods

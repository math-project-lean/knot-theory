import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMoves
import KnotHolonomy.Unknotting.PathCost

/-!
# Independent minimum crossing cost of fixed-template diagram classes

Zero-cost equivalence uses exactly the independent generators in DiagramMoves.
One-cost edges toggle one actual over/under choice. This definition does not
refer to spatial realization or geometric crossing cost. Identifying this
fixed-template quotient and its cost with all classical knots remains part of
the active equivalence goal; no soundness or completeness is assumed here.
-/

noncomputable section
namespace KnotHolonomy.Unknotting.DiagramEquivalence

/-- One diagram crossing switch, allowing all representatives of either free class. -/
def DiagramCrossing (k l : DiagramKnot) : Prop :=
  ∃ (D : Diagram) (c : OrderedDouble D.curve),
    diagramMk D = k ∧ diagramMk (D.flip c) = l

@[symm] theorem DiagramCrossing.symm {k l : DiagramKnot} (h : DiagramCrossing k l) :
    DiagramCrossing l k := by
  obtain ⟨D, c, hD, hE⟩ := h
  refine ⟨D.flip c, c, hE, ?_⟩
  simpa only [Diagram.flip_flip] using hD

theorem diagramCrossing_flip (D : Diagram) (c : OrderedDouble D.curve) :
    DiagramCrossing (diagramMk D) (diagramMk (D.flip c)) :=
  ⟨D, c, rfl, rfl⟩

/-- Extended diagram distance, counting switches and allowing free moves at zero cost. -/
def diagramDistance (k l : DiagramKnot) : ℕ∞ := minCost DiagramCrossing k l

/-- Independently defined extended unknotting cost in the fixed-template diagram quotient. -/
def diagramUnknottingCost (k : DiagramKnot) : ℕ∞ :=
  diagramDistance k (diagramMk Diagram.round)

@[simp] theorem diagramDistance_eq_zero_iff (k l : DiagramKnot) :
    diagramDistance k l = 0 ↔ k = l := minCost_eq_zero_iff

@[simp] theorem diagramUnknottingCost_round :
    diagramUnknottingCost (diagramMk Diagram.round) = 0 :=
  minCost_self _ _

/-- Zero cost for a raw diagram is precisely free-equivalence to the round diagram. -/
theorem diagramUnknottingCost_eq_zero_iff (D : Diagram) :
    diagramUnknottingCost (diagramMk D) = 0 ↔ FreeEquiv D Diagram.round := by
  exact (diagramDistance_eq_zero_iff _ _).trans (diagramMk_eq_iff D Diagram.round)

/-- The independent diagram cost does not depend on a representative of its free class. -/
theorem diagramUnknottingCost_congr {D E : Diagram} (h : FreeEquiv D E) :
    diagramUnknottingCost (diagramMk D) = diagramUnknottingCost (diagramMk E) :=
  congrArg diagramUnknottingCost ((diagramMk_eq_iff D E).mpr h)

theorem diagramDistance_symm (k l : DiagramKnot) :
    diagramDistance k l = diagramDistance l k := minCost_symm (R := DiagramCrossing) (fun h => DiagramCrossing.symm h) k l

theorem diagramDistance_triangle (k l m : DiagramKnot) :
    diagramDistance k m ≤ diagramDistance k l + diagramDistance l m := minCost_triangle DiagramCrossing k l m

/-- An actual switch path supplies a bound for the independent diagram minimum. -/
theorem diagramUnknottingCost_le_of_path {k : DiagramKnot} {n : ℕ}
    (h : ExactPath DiagramCrossing n k (diagramMk Diagram.round)) :
    diagramUnknottingCost k ≤ (n : ℕ∞) := minCost_le_of_exactPath h

/-- No diagram reachability or finiteness is assumed in the definition. -/
theorem diagramUnknottingCost_ne_top_iff (k : DiagramKnot) :
    diagramUnknottingCost k ≠ ⊤ ↔
      Relation.ReflTransGen DiagramCrossing k (diagramMk Diagram.round) :=
  minCost_ne_top_iff

/-- A switch has cost at most one; equality would require different free classes. -/
theorem diagramDistance_flip_le_one (D : Diagram) (c : OrderedDouble D.curve) :
    diagramDistance (diagramMk D) (diagramMk (D.flip c)) ≤ 1 :=
  minCost_le_of_exactPath (ExactPath.single (diagramCrossing_flip D c))

end KnotHolonomy.Unknotting.DiagramEquivalence

import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramBridge
import KnotHolonomy.Unknotting.DiagramEquivalence.GeometricCrossingDiagram

/-!
# Conditional assembly of the independent diagram and geometric costs

Every result below is explicitly conditional on the literal, still-open
Reidemeister completeness theorem
`∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E`.

This module does not prove that hypothesis, turn it into an axiom or a
structure field, or claim that the active full-equivalence goal is complete.
Soundness, diagram coverage, geometric finiteness, and realization of an
actual geometric crossing by a constructed diagram flip are existing proved
inputs. The open hypothesis is used exactly to identify diagram free classes
with equal actual knot realizations.

Under that hypothesis, realization is bijective, the actual crossing relations
and every exact path length agree, and the extended costs agree. Diagram
finiteness and minimum natural path statements are then consequences. No new
unconditional natural-valued diagram unknotting invariant is defined here.
-/

noncomputable section
namespace KnotHolonomy.Unknotting.DiagramEquivalence


/-- Conditional injectivity: this uses the still-open literal completeness theorem. -/
theorem diagramClassRealize_injective_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) :
    Function.Injective diagramClassRealize := by
  intro k l
  refine Quotient.inductionOn₂ k l ?_
  intro D E h
  exact (diagramMk_eq_iff D E).mpr (complete D E h)

/-- Conditional bijectivity combines open completeness with proved diagram coverage. -/
theorem diagramClassRealize_bijective_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) :
    Function.Bijective diagramClassRealize :=
  ⟨diagramClassRealize_injective_of_complete complete, diagramClassRealize_surjective⟩

/-- Conditional reverse crossing bridge, including the reversed flip witness. -/
theorem geometricCrossing_diagram_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) {k l : DiagramKnot}
    (h : Crossing (diagramClassRealize k) (diagramClassRealize l)) :
    DiagramCrossing k l := by
  obtain ⟨D, c, hcases⟩ := GeometricCrossingDiagram.crossing_exists_diagram_flip h
  have hinj := diagramClassRealize_injective_of_complete complete
  rcases hcases with ⟨hk, hl⟩ | ⟨hk, hl⟩
  · have hD : diagramMk D = k := hinj (by simpa only [diagramClassRealize_mk] using hk.symm)
    have hE : diagramMk (D.flip c) = l :=
      hinj (by simpa only [diagramClassRealize_mk] using hl.symm)
    exact ⟨D, c, hD, hE⟩
  · have hE : diagramMk (D.flip c) = k :=
      hinj (by simpa only [diagramClassRealize_mk] using hk.symm)
    have hD : diagramMk D = l := hinj (by simpa only [diagramClassRealize_mk] using hl.symm)
    exact (show DiagramCrossing l k from ⟨D, c, hD, hE⟩).symm

/-- Conditional exact correspondence of quotient-level one-crossing relations. -/
theorem diagramCrossing_iff_geometricCrossing_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k l : DiagramKnot) :
    DiagramCrossing k l ↔ Crossing (diagramClassRealize k) (diagramClassRealize l) :=
  ⟨DiagramCrossing.realize, geometricCrossing_diagram_of_complete complete⟩

/-- Conditional exact path correspondence; the natural length `n` is unchanged. -/
theorem diagramPath_iff_geometricPath_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) {k l : DiagramKnot} {n : ℕ} :
    ExactPath DiagramCrossing n k l ↔
      ExactPath Crossing n (diagramClassRealize k) (diagramClassRealize l) := by
  let e : DiagramKnot ≃ KnotType.Knot :=
    Equiv.ofBijective diagramClassRealize (diagramClassRealize_bijective_of_complete complete)
  exact (exactPath_equiv_iff e
    (fun a b => diagramCrossing_iff_geometricCrossing_of_complete complete a b)).symm

/-- Conditional lifting of an actual geometric path preserves its exact length. -/
theorem geometricPath_diagram_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) {k l : DiagramKnot} {n : ℕ}
    (h : ExactPath Crossing n (diagramClassRealize k) (diagramClassRealize l)) :
    ExactPath DiagramCrossing n k l :=
  (diagramPath_iff_geometricPath_of_complete complete).mpr h

/-- Conditional exact unknotting paths correspond at the same natural length. -/
theorem diagramUnknottingPath_iff_geometricPath_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) (n : ℕ) :
    ExactPath DiagramCrossing n k (diagramMk Diagram.round) ↔
      ExactPath Crossing n (diagramClassRealize k) KnotType.unknot := by
  simpa only [diagramClassRealize_round] using
    (diagramPath_iff_geometricPath_of_complete complete
      (k := k) (l := diagramMk Diagram.round) (n := n))

/-- Conditional reverse distance bound for arbitrary diagram classes. -/
theorem diagramDistance_le_geometricDistance_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k l : DiagramKnot) :
    diagramDistance k l ≤ crossingDistance (diagramClassRealize k) (diagramClassRealize l) := by
  change minCost DiagramCrossing k l ≤
    minCost Crossing (diagramClassRealize k) (diagramClassRealize l)
  apply le_minCost_iff.mpr
  intro n hn
  exact minCost_le_of_exactPath (geometricPath_diagram_of_complete complete hn)

/-- Conditional equality of the full extended crossing distances. -/
theorem geometricDistance_eq_diagramDistance_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k l : DiagramKnot) :
    crossingDistance (diagramClassRealize k) (diagramClassRealize l) = diagramDistance k l := by
  apply le_antisymm
  · exact minCost_map_le diagramClassRealize (fun h => DiagramCrossing.realize h) k l
  · exact diagramDistance_le_geometricDistance_of_complete complete k l

/-- Conditional reverse cost bound to the actual standard unknot. -/
theorem diagramCost_le_geometricCost_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    diagramUnknottingCost k ≤ unknottingCost (diagramClassRealize k) := by
  simpa only [diagramUnknottingCost, unknottingCost, diagramClassRealize_round] using
    diagramDistance_le_geometricDistance_of_complete complete k (diagramMk Diagram.round)

/-- Conditional equality of the independently defined diagram and geometric costs. -/
theorem geometricCost_eq_diagramCost_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    unknottingCost (diagramClassRealize k) = diagramUnknottingCost k :=
  le_antisymm (geometricCost_le_diagramCost k)
    (diagramCost_le_geometricCost_of_complete complete k)

/-- Conditional existence of a finite diagram switch path to the round diagram. -/
theorem exists_diagram_unknotting_path_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    ∃ n : ℕ, ExactPath DiagramCrossing n k (diagramMk Diagram.round) := by
  obtain ⟨n, hn⟩ := exists_geometric_unknotting_path (diagramClassRealize k)
  exact ⟨n, (diagramUnknottingPath_iff_geometricPath_of_complete complete k n).mpr hn⟩

/-- Conditional reachability follows from proved geometric finiteness. -/
theorem diagram_unknot_reachable_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    Relation.ReflTransGen DiagramCrossing k (diagramMk Diagram.round) := by
  obtain ⟨n, hn⟩ := exists_diagram_unknotting_path_of_complete complete k
  exact hn.reachable

/-- Conditional finiteness of the existing extended diagram cost. -/
theorem diagramUnknottingCost_ne_top_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    diagramUnknottingCost k ≠ ⊤ := by
  rw [← geometricCost_eq_diagramCost_of_complete complete k]
  exact geometric_unknottingCost_ne_top (diagramClassRealize k)

/-- Conditional strict finite bound for the existing extended diagram cost. -/
theorem diagramUnknottingCost_lt_top_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    diagramUnknottingCost k < ⊤ :=
  lt_top_iff_ne_top.mpr (diagramUnknottingCost_ne_top_of_complete complete k)

/-- Conditional minimum diagram path: its length attains the existing extended cost. -/
theorem exists_diagram_minimal_path_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    ∃ n : ℕ, ExactPath DiagramCrossing n k (diagramMk Diagram.round) ∧
      (n : ℕ∞) = diagramUnknottingCost k ∧
      ∀ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) → n ≤ m := by
  obtain ⟨n, hn, hcost⟩ := exists_exactPath_length_eq_minCost
    (diagram_unknot_reachable_of_complete complete k)
  have hmin : ∀ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) → n ≤ m :=
    (minCost_eq_nat_iff.mp hcost.symm).2
  exact ⟨n, hn, hcost, hmin⟩

/-- Conditional identification of the diagram cost with the existing natural geometric value. -/
theorem diagramCost_eq_geometricNumber_cast_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    diagramUnknottingCost k = (geometricUnknottingNumber (diagramClassRealize k) : ℕ∞) := by
  rw [geometricUnknottingNumber_cast]
  exact (geometricCost_eq_diagramCost_of_complete complete k).symm

/-- Conditional equality of natural values, without a new diagram-number definition. -/
theorem diagramCost_toNat_eq_geometricNumber_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    (diagramUnknottingCost k).toNat = geometricUnknottingNumber (diagramClassRealize k) := by
  rw [← geometricCost_eq_diagramCost_of_complete complete k]
  rfl

/-- Conditional attainment and minimality at the existing natural geometric value. -/
theorem geometricNumber_diagram_minimal_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    ExactPath DiagramCrossing (geometricUnknottingNumber (diagramClassRealize k))
        k (diagramMk Diagram.round) ∧
      ∀ n, ExactPath DiagramCrossing n k (diagramMk Diagram.round) →
        geometricUnknottingNumber (diagramClassRealize k) ≤ n := by
  exact minCost_eq_nat_iff.mp (diagramCost_eq_geometricNumber_cast_of_complete complete k)

/-- Conditional diagram minimum path at the existing finite cost's `toNat`. -/
theorem diagramCost_toNat_minimal_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) :
    ExactPath DiagramCrossing (diagramUnknottingCost k).toNat k (diagramMk Diagram.round) ∧
      ∀ n, ExactPath DiagramCrossing n k (diagramMk Diagram.round) →
        (diagramUnknottingCost k).toNat ≤ n := by
  rw [diagramCost_toNat_eq_geometricNumber_of_complete complete k]
  exact geometricNumber_diagram_minimal_of_complete complete k

/-- Conditional natural geometric bound iff a diagram path uses at most that many switches. -/
theorem geometricNumber_le_iff_diagram_path_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) (n : ℕ) :
    geometricUnknottingNumber (diagramClassRealize k) ≤ n ↔
      ∃ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) ∧ m ≤ n := by
  rw [← ENat.natCast_le_natCast,
    ← diagramCost_eq_geometricNumber_cast_of_complete complete k]
  exact minCost_le_nat_iff

/-- Conditional natural value iff a diagram path attains that length and is minimal. -/
theorem geometricNumber_eq_iff_diagram_minimal_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) (n : ℕ) :
    geometricUnknottingNumber (diagramClassRealize k) = n ↔
      ExactPath DiagramCrossing n k (diagramMk Diagram.round) ∧
        ∀ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) → n ≤ m := by
  rw [← ENat.natCast_inj,
    ← diagramCost_eq_geometricNumber_cast_of_complete complete k]
  exact minCost_eq_nat_iff

/-- Conditional characterization of every possible minimum diagram path length. -/
theorem diagram_minimal_length_eq_geometricNumber_of_complete
    (complete : ∀ D E : Diagram, D.realize = E.realize → FreeEquiv D E) (k : DiagramKnot) (n : ℕ)
    (hpath : ExactPath DiagramCrossing n k (diagramMk Diagram.round))
    (hminimal : ∀ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) → n ≤ m) :
    n = geometricUnknottingNumber (diagramClassRealize k) :=
  ((geometricNumber_eq_iff_diagram_minimal_of_complete complete k n).mpr
    ⟨hpath, hminimal⟩).symm

end KnotHolonomy.Unknotting.DiagramEquivalence



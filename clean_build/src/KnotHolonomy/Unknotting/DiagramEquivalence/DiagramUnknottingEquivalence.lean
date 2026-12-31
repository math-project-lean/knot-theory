import KnotHolonomy.Unknotting.DiagramEquivalence.CompletenessCostAssembly
import KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterCompleteness

/-!
# Actual equivalence of independent diagram and geometric unknotting costs

The proved actual Reidemeister completeness theorem is applied to the frozen
conditional path/cost assembly. No completeness, geometric move, realization
coverage, or finiteness hypothesis remains in the statements below.

Realization identifies the independent diagram quotient with actual smooth
unoriented S3 knot types, preserves exactly the one-crossing relation and
all finite path lengths, and identifies both extended minimum costs. The
natural diagram value is defined from its own existing cost and agrees with
the existing finite natural geometric value. Both actual minimum paths are
attained at this common natural number.

No exact value for a particular family U(K_m), Chern-Simons calculation, or
instanton bound is concluded here; those remain separate research tasks.
-/

noncomputable section
namespace KnotHolonomy.Unknotting.DiagramEquivalence

/-- Actual completeness makes realization of the independent diagram quotient injective. -/
theorem diagramClassRealize_injective : Function.Injective diagramClassRealize :=
  diagramClassRealize_injective_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq

/-- The independent diagram quotient and all actual smooth knot types are in bijection. -/
theorem diagramClassRealize_bijective : Function.Bijective diagramClassRealize :=
  diagramClassRealize_bijective_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq

/-- Every actual geometric crossing is a one-switch edge of the independent diagram quotient. -/
theorem geometricCrossing_diagram {k l : DiagramKnot}
    (h : Crossing (diagramClassRealize k) (diagramClassRealize l)) : DiagramCrossing k l :=
  geometricCrossing_diagram_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq h

/-- The actual one-crossing relations agree in both directions. -/
theorem diagramCrossing_iff_geometricCrossing (k l : DiagramKnot) :
    DiagramCrossing k l ↔ Crossing (diagramClassRealize k) (diagramClassRealize l) :=
  diagramCrossing_iff_geometricCrossing_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k l

/-- Actual paths correspond with exactly the same natural number of crossing steps. -/
theorem diagramPath_iff_geometricPath {k l : DiagramKnot} {n : ℕ} :
    ExactPath DiagramCrossing n k l ↔
      ExactPath Crossing n (diagramClassRealize k) (diagramClassRealize l) :=
  diagramPath_iff_geometricPath_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq

/-- Every actual geometric path lifts to the independent quotient without changing its length. -/
theorem geometricPath_diagram {k l : DiagramKnot} {n : ℕ}
    (h : ExactPath Crossing n (diagramClassRealize k) (diagramClassRealize l)) :
    ExactPath DiagramCrossing n k l :=
  geometricPath_diagram_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq h

/-- Paths to the actual unknot correspond exactly to paths to the round diagram class. -/
theorem diagramUnknottingPath_iff_geometricPath (k : DiagramKnot) (n : ℕ) :
    ExactPath DiagramCrossing n k (diagramMk Diagram.round) ↔
      ExactPath Crossing n (diagramClassRealize k) KnotType.unknot :=
  diagramUnknottingPath_iff_geometricPath_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k n

/-- Diagram distance is at most the actual geometric distance between its realizations. -/
theorem diagramDistance_le_geometricDistance (k l : DiagramKnot) :
    diagramDistance k l ≤ crossingDistance (diagramClassRealize k) (diagramClassRealize l) :=
  diagramDistance_le_geometricDistance_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k l

/-- Actual extended geometric and independently defined diagram distances agree. -/
theorem geometricDistance_eq_diagramDistance (k l : DiagramKnot) :
    crossingDistance (diagramClassRealize k) (diagramClassRealize l) = diagramDistance k l :=
  geometricDistance_eq_diagramDistance_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k l

/-- The actual reverse unknotting-cost bound has no remaining completeness hypothesis. -/
theorem diagramCost_le_geometricCost (k : DiagramKnot) :
    diagramUnknottingCost k ≤ unknottingCost (diagramClassRealize k) :=
  diagramCost_le_geometricCost_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- The actual geometric and independently defined diagram unknotting costs are equal. -/
theorem geometricCost_eq_diagramCost (k : DiagramKnot) :
    unknottingCost (diagramClassRealize k) = diagramUnknottingCost k :=
  geometricCost_eq_diagramCost_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- Every independent diagram class has an actual finite switch path to the round class. -/
theorem exists_diagram_unknotting_path (k : DiagramKnot) :
    ∃ n : ℕ, ExactPath DiagramCrossing n k (diagramMk Diagram.round) :=
  exists_diagram_unknotting_path_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- Every independent diagram class is finitely reachable to the round class. -/
theorem diagram_unknot_reachable (k : DiagramKnot) :
    Relation.ReflTransGen DiagramCrossing k (diagramMk Diagram.round) :=
  diagram_unknot_reachable_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- The actual independent diagram cost is always finite. -/
theorem diagramUnknottingCost_ne_top (k : DiagramKnot) : diagramUnknottingCost k ≠ ⊤ :=
  diagramUnknottingCost_ne_top_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- Every independent diagram cost lies strictly below the extended top value. -/
theorem diagramUnknottingCost_lt_top (k : DiagramKnot) : diagramUnknottingCost k < ⊤ :=
  diagramUnknottingCost_lt_top_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- The independently defined diagram minimum is attained by an actual finite switch path. -/
theorem exists_diagram_minimal_path (k : DiagramKnot) :
    ∃ n : ℕ, ExactPath DiagramCrossing n k (diagramMk Diagram.round) ∧
      (n : ℕ∞) = diagramUnknottingCost k ∧
      ∀ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) → n ≤ m :=
  exists_diagram_minimal_path_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- The natural actual geometric value casts to the independent diagram cost. -/
theorem diagramCost_eq_geometricNumber_cast (k : DiagramKnot) :
    diagramUnknottingCost k = (geometricUnknottingNumber (diagramClassRealize k) : ℕ∞) :=
  diagramCost_eq_geometricNumber_cast_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- Natural conversion of the finite diagram cost gives the actual geometric value. -/
theorem diagramCost_toNat_eq_geometricNumber (k : DiagramKnot) :
    (diagramUnknottingCost k).toNat = geometricUnknottingNumber (diagramClassRealize k) :=
  diagramCost_toNat_eq_geometricNumber_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- An actual minimum diagram path attains the geometric natural value. -/
theorem geometricNumber_diagram_minimal (k : DiagramKnot) :
    ExactPath DiagramCrossing (geometricUnknottingNumber (diagramClassRealize k))
        k (diagramMk Diagram.round) ∧
      ∀ n, ExactPath DiagramCrossing n k (diagramMk Diagram.round) →
        geometricUnknottingNumber (diagramClassRealize k) ≤ n :=
  geometricNumber_diagram_minimal_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- The natural conversion of the finite diagram minimum is attained and minimal. -/
theorem diagramCost_toNat_minimal (k : DiagramKnot) :
    ExactPath DiagramCrossing (diagramUnknottingCost k).toNat k (diagramMk Diagram.round) ∧
      ∀ n, ExactPath DiagramCrossing n k (diagramMk Diagram.round) →
        (diagramUnknottingCost k).toNat ≤ n :=
  diagramCost_toNat_minimal_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k

/-- A bound on the actual natural value is precisely a bounded-length diagram path. -/
theorem geometricNumber_le_iff_diagram_path (k : DiagramKnot) (n : ℕ) :
    geometricUnknottingNumber (diagramClassRealize k) ≤ n ↔
      ∃ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) ∧ m ≤ n :=
  geometricNumber_le_iff_diagram_path_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k n

/-- The actual natural value is precisely a realized minimal diagram length. -/
theorem geometricNumber_eq_iff_diagram_minimal (k : DiagramKnot) (n : ℕ) :
    geometricUnknottingNumber (diagramClassRealize k) = n ↔
      ExactPath DiagramCrossing n k (diagramMk Diagram.round) ∧
        ∀ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) → n ≤ m :=
  geometricNumber_eq_iff_diagram_minimal_of_complete ReidemeisterCompleteness.freeEquiv_of_realize_eq k n

/-- Every attained minimum diagram length equals the actual natural geometric value. -/
theorem diagram_minimal_length_eq_geometricNumber (k : DiagramKnot) (n : ℕ)
    (hpath : ExactPath DiagramCrossing n k (diagramMk Diagram.round))
    (hminimal : ∀ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) → n ≤ m) :
    n = geometricUnknottingNumber (diagramClassRealize k) :=
  diagram_minimal_length_eq_geometricNumber_of_complete
    ReidemeisterCompleteness.freeEquiv_of_realize_eq k n hpath hminimal

/-- The actual bijection, with realization as its forward map. -/
def diagramKnotEquiv : DiagramKnot ≃ KnotType.Knot :=
  Equiv.ofBijective diagramClassRealize diagramClassRealize_bijective

@[simp] theorem diagramKnotEquiv_apply (k : DiagramKnot) :
    diagramKnotEquiv k = diagramClassRealize k := rfl

/-- The inverse quotient representative realizes to the original actual knot. -/
@[simp] theorem diagramClassRealize_equiv_symm (k : KnotType.Knot) :
    diagramClassRealize (diagramKnotEquiv.symm k) = k := by
  change diagramKnotEquiv (diagramKnotEquiv.symm k) = k
  exact diagramKnotEquiv.apply_symm_apply k

/-- The inverse equivalence sends the actual unknot to the round diagram class. -/
@[simp] theorem diagramKnotEquiv_symm_unknot :
    diagramKnotEquiv.symm KnotType.unknot = diagramMk Diagram.round := by
  apply diagramClassRealize_injective
  rw [diagramClassRealize_equiv_symm, diagramClassRealize_round]

/-- The finite natural value defined from the independent diagram cost itself. -/
def diagramUnknottingNumber (k : DiagramKnot) : ℕ := (diagramUnknottingCost k).toNat

/-- Natural diagram conversion recovers exactly the independent extended cost. -/
@[simp] theorem diagramUnknottingNumber_cast (k : DiagramKnot) :
    (diagramUnknottingNumber k : ℕ∞) = diagramUnknottingCost k := by
  change ((diagramUnknottingCost k).toNat : ℕ∞) = diagramUnknottingCost k
  exact ENat.natCast_toNat (diagramUnknottingCost_ne_top k)

/-- The natural values defined from the two actual costs agree. -/
theorem diagramUnknottingNumber_eq_geometricNumber (k : DiagramKnot) :
    diagramUnknottingNumber k = geometricUnknottingNumber (diagramClassRealize k) :=
  diagramCost_toNat_eq_geometricNumber k

/-- The diagram natural value is attained by an actual minimum diagram switch path. -/
theorem diagramUnknottingNumber_minimal (k : DiagramKnot) :
    ExactPath DiagramCrossing (diagramUnknottingNumber k) k (diagramMk Diagram.round) ∧
      ∀ n, ExactPath DiagramCrossing n k (diagramMk Diagram.round) → diagramUnknottingNumber k ≤ n :=
  diagramCost_toNat_minimal k

/-- The same diagram natural value is attained by an actual minimum geometric path. -/
theorem diagramUnknottingNumber_geometric_minimal (k : DiagramKnot) :
    ExactPath Crossing (diagramUnknottingNumber k) (diagramClassRealize k) KnotType.unknot ∧
      ∀ n, ExactPath Crossing n (diagramClassRealize k) KnotType.unknot →
        diagramUnknottingNumber k ≤ n := by
  rw [diagramUnknottingNumber_eq_geometricNumber]
  exact geometricUnknottingNumber_minimal (diagramClassRealize k)

/-- Natural diagram bounds are exactly bounds realized by actual finite switch paths. -/
theorem diagramUnknottingNumber_le_iff_path (k : DiagramKnot) (n : ℕ) :
    diagramUnknottingNumber k ≤ n ↔
      ∃ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) ∧ m ≤ n := by
  rw [diagramUnknottingNumber_eq_geometricNumber]
  exact geometricNumber_le_iff_diagram_path k n

/-- Natural diagram values are exactly attained minimum switch lengths. -/
theorem diagramUnknottingNumber_eq_iff_minimal (k : DiagramKnot) (n : ℕ) :
    diagramUnknottingNumber k = n ↔
      ExactPath DiagramCrossing n k (diagramMk Diagram.round) ∧
        ∀ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) → n ≤ m := by
  rw [diagramUnknottingNumber_eq_geometricNumber]
  exact geometricNumber_eq_iff_diagram_minimal k n

@[simp] theorem diagramUnknottingNumber_round :
    diagramUnknottingNumber (diagramMk Diagram.round) = 0 := by
  simp [diagramUnknottingNumber, diagramUnknottingCost_round]

/-- Zero natural diagram value means equality with the actual round diagram class. -/
@[simp] theorem diagramUnknottingNumber_eq_zero_iff (k : DiagramKnot) :
    diagramUnknottingNumber k = 0 ↔ k = diagramMk Diagram.round := by
  constructor
  · intro h
    have hz : diagramUnknottingCost k = 0 := by
      rw [← diagramUnknottingNumber_cast k, h]
      rfl
    change diagramDistance k (diagramMk Diagram.round) = 0 at hz
    exact (diagramDistance_eq_zero_iff k (diagramMk Diagram.round)).mp hz
  · rintro rfl
    exact diagramUnknottingNumber_round

/-- Any actual minimum diagram path certifies the independently defined natural value. -/
theorem diagram_minimal_length_eq_diagramUnknottingNumber (k : DiagramKnot) (n : ℕ)
    (hpath : ExactPath DiagramCrossing n k (diagramMk Diagram.round))
    (hminimal : ∀ m, ExactPath DiagramCrossing m k (diagramMk Diagram.round) → n ≤ m) :
    n = diagramUnknottingNumber k := by
  rw [diagramUnknottingNumber_eq_geometricNumber]
  exact diagram_minimal_length_eq_geometricNumber k n hpath hminimal

/-- The common natural value is attained and minimal in both actual path models. -/
theorem commonUnknottingNumber_minimal (k : DiagramKnot) :
    (ExactPath DiagramCrossing (geometricUnknottingNumber (diagramClassRealize k))
        k (diagramMk Diagram.round) ∧
      ∀ n, ExactPath DiagramCrossing n k (diagramMk Diagram.round) →
        geometricUnknottingNumber (diagramClassRealize k) ≤ n) ∧
    (ExactPath Crossing (geometricUnknottingNumber (diagramClassRealize k))
        (diagramClassRealize k) KnotType.unknot ∧
      ∀ n, ExactPath Crossing n (diagramClassRealize k) KnotType.unknot →
        geometricUnknottingNumber (diagramClassRealize k) ≤ n) :=
  ⟨geometricNumber_diagram_minimal k, geometricUnknottingNumber_minimal (diagramClassRealize k)⟩

/-- Every actual knot's natural value equals its independent quotient inverse value. -/
theorem geometricNumber_eq_diagramNumber (k : KnotType.Knot) :
    geometricUnknottingNumber k = diagramUnknottingNumber (diagramKnotEquiv.symm k) := by
  rw [diagramUnknottingNumber_eq_geometricNumber, diagramClassRealize_equiv_symm]

/-- Every actual knot has minimum paths in both models at the same natural length. -/
theorem commonUnknottingNumber_minimal_knot (k : KnotType.Knot) :
    (ExactPath DiagramCrossing (geometricUnknottingNumber k)
        (diagramKnotEquiv.symm k) (diagramMk Diagram.round) ∧
      ∀ n, ExactPath DiagramCrossing n (diagramKnotEquiv.symm k) (diagramMk Diagram.round) →
        geometricUnknottingNumber k ≤ n) ∧
    (ExactPath Crossing (geometricUnknottingNumber k) k KnotType.unknot ∧
      ∀ n, ExactPath Crossing n k KnotType.unknot → geometricUnknottingNumber k ≤ n) := by
  simpa only [diagramClassRealize_equiv_symm] using
    commonUnknottingNumber_minimal (diagramKnotEquiv.symm k)

end KnotHolonomy.Unknotting.DiagramEquivalence


import KnotHolonomy.Unknotting.Crossing
import KnotHolonomy.Unknotting.PathCost

/-!
# Extended geometric crossing cost on actual smooth knot types

`crossingDistance` is the least length of a finite path of the concrete smooth
crossing events defined in `Crossing.lean`. Its values lie in `ℕ∞`: an
unreachable pair has cost `⊤`. `unknottingCost` measures this distance to the
actual great-circle unknot in `S³`.

The results below specialize the proved finite-path calculus to the geometric
relation on `KnotType.Knot`. Finiteness for every knot and agreement with the
classical diagrammatic unknotting number remain mathematical bridges to prove.
Neither bridge is assumed by these definitions or theorems.
-/

noncomputable section
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting
open KnotType

/-- Extended minimum number of witnessed smooth crossing events between two
actual unoriented smooth knot types in `S³`. -/
def crossingDistance (k l : Knot) : ℕ∞ := minCost Crossing k l

/-- Extended geometric crossing cost from a knot type to the standard unknot. -/
def unknottingCost (k : Knot) : ℕ∞ := crossingDistance k unknot

@[simp] theorem crossingDistance_eq_zero_iff (k l : Knot) :
    crossingDistance k l = 0 ↔ k = l :=
  minCost_eq_zero_iff

@[simp] theorem crossingDistance_self (k : Knot) : crossingDistance k k = 0 :=
  minCost_self Crossing k

/-- Zero geometric unknotting cost means equality with the actual unknot class. -/
@[simp] theorem unknottingCost_eq_zero_iff (k : Knot) :
    unknottingCost k = 0 ↔ k = unknot :=
  crossingDistance_eq_zero_iff k unknot

@[simp] theorem unknottingCost_unknot : unknottingCost unknot = 0 :=
  crossingDistance_self unknot

/-- Ambient-equivalent representative images give the same geometric distance. -/
theorem crossingDistance_mk_congr {K K' L L' : Representative}
    (hK : AmbientEquiv K K') (hL : AmbientEquiv L L') :
    crossingDistance (mk K) (mk L) = crossingDistance (mk K') (mk L') := by
  rw [(mk_eq_mk_iff K K').mpr hK, (mk_eq_mk_iff L L').mpr hL]

/-- The cost is independent of the ambient-equivalent representative chosen. -/
theorem unknottingCost_mk_congr {K L : Representative} (h : AmbientEquiv K L) :
    unknottingCost (mk K) = unknottingCost (mk L) :=
  congrArg unknottingCost ((mk_eq_mk_iff K L).mpr h)

/-- Every smooth source reparametrization, in either orientation, preserves cost. -/
@[simp] theorem unknottingCost_compDiffeomorph (K : Representative)
    (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    unknottingCost (mk (K.compDiffeomorph e)) = unknottingCost (mk K) := by
  rw [mk_compDiffeomorph]

@[simp] theorem unknottingCost_reverse (K : Representative) :
    unknottingCost (mk K.reverse) = unknottingCost (mk K) := by
  rw [mk_reverse]

@[simp] theorem unknottingCost_rotate (K : Representative) (a : Circle) :
    unknottingCost (mk (K.rotate a)) = unknottingCost (mk K) := by
  rw [mk_rotate]

/-- An actual ambient isotopy preserves the geometric crossing cost. -/
@[simp] theorem unknottingCost_move
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (K : Representative) :
    unknottingCost (mk (move Φ K)) = unknottingCost (mk K) := by
  rw [mk_move]

/-- Every witnessed finite geometric crossing path gives an upper bound. -/
theorem crossingDistance_le_of_exactPath {k l : Knot} {n : ℕ}
    (p : ExactPath Crossing n k l) : crossingDistance k l ≤ (n : ℕ∞) :=
  minCost_le_of_exactPath p

/-- A witnessed path to the unknot gives a geometric unknotting upper bound. -/
theorem unknottingCost_le_of_exactPath {k : Knot} {n : ℕ}
    (p : ExactPath Crossing n k unknot) : unknottingCost k ≤ (n : ℕ∞) :=
  crossingDistance_le_of_exactPath p

/-- Finite geometric distance is equivalent to actual geometric reachability. -/
theorem crossingDistance_ne_top_iff (k l : Knot) :
    crossingDistance k l ≠ ⊤ ↔ Relation.ReflTransGen Crossing k l :=
  minCost_ne_top_iff

theorem crossingDistance_lt_top_iff (k l : Knot) :
    crossingDistance k l < ⊤ ↔ Relation.ReflTransGen Crossing k l :=
  minCost_lt_top_iff

theorem crossingDistance_eq_top_iff (k l : Knot) :
    crossingDistance k l = ⊤ ↔ ¬ Relation.ReflTransGen Crossing k l :=
  minCost_eq_top_iff

/-- This equivalence does not assume that every knot is geometrically reachable
from the unknot. -/
theorem unknottingCost_ne_top_iff (k : Knot) :
    unknottingCost k ≠ ⊤ ↔ Relation.ReflTransGen Crossing k unknot :=
  crossingDistance_ne_top_iff k unknot

theorem unknottingCost_lt_top_iff (k : Knot) :
    unknottingCost k < ⊤ ↔ Relation.ReflTransGen Crossing k unknot :=
  crossingDistance_lt_top_iff k unknot

theorem unknottingCost_eq_top_iff (k : Knot) :
    unknottingCost k = ⊤ ↔ ¬ Relation.ReflTransGen Crossing k unknot :=
  crossingDistance_eq_top_iff k unknot

/-- A reachable pair has a shortest finite path of actual geometric crossings. -/
theorem exists_exactPath_length_eq_crossingDistance {k l : Knot}
    (h : Relation.ReflTransGen Crossing k l) :
    ∃ n, ExactPath Crossing n k l ∧ (n : ℕ∞) = crossingDistance k l :=
  exists_exactPath_length_eq_minCost h

/-- Whenever the unknot is reachable, a shortest geometric unknotting path exists. -/
theorem exists_exactPath_length_eq_unknottingCost {k : Knot}
    (h : Relation.ReflTransGen Crossing k unknot) :
    ∃ n, ExactPath Crossing n k unknot ∧ (n : ℕ∞) = unknottingCost k :=
  exists_exactPath_length_eq_crossingDistance h

/-- A finite bound is exactly the existence of a path within that many events. -/
theorem crossingDistance_le_nat_iff (k l : Knot) (n : ℕ) :
    crossingDistance k l ≤ (n : ℕ∞) ↔
      ∃ m, ExactPath Crossing m k l ∧ m ≤ n :=
  minCost_le_nat_iff

theorem unknottingCost_le_nat_iff (k : Knot) (n : ℕ) :
    unknottingCost k ≤ (n : ℕ∞) ↔
      ∃ m, ExactPath Crossing m k unknot ∧ m ≤ n :=
  crossingDistance_le_nat_iff k unknot n

/-- An exact finite distance is certified by a path of that length and a lower
bound for every actual geometric crossing path between the same endpoints. -/
theorem crossingDistance_eq_nat_iff (k l : Knot) (n : ℕ) :
    crossingDistance k l = (n : ℕ∞) ↔
      ExactPath Crossing n k l ∧ ∀ m, ExactPath Crossing m k l → n ≤ m :=
  minCost_eq_nat_iff

/-- Exact finite geometric unknotting cost requires both a realizing path and
minimality among all geometric paths to the unknot. -/
theorem unknottingCost_eq_nat_iff (k : Knot) (n : ℕ) :
    unknottingCost k = (n : ℕ∞) ↔
      ExactPath Crossing n k unknot ∧
        ∀ m, ExactPath Crossing m k unknot → n ≤ m :=
  crossingDistance_eq_nat_iff k unknot n

/-- Geometric crossing distance is symmetric, including unreachable pairs. -/
theorem crossingDistance_symm (k l : Knot) : crossingDistance k l = crossingDistance l k :=
  minCost_symm (fun h => Crossing.symm h) k l

/-- Concatenating geometric crossing paths gives the extended triangle inequality. -/
theorem crossingDistance_triangle (k l m : Knot) :
    crossingDistance k m ≤ crossingDistance k l + crossingDistance l m :=
  minCost_triangle Crossing k l m

/-- A single witnessed geometric crossing supplies a unit distance upper bound. -/
theorem crossingDistance_le_one {k l : Knot} (h : Crossing k l) :
    crossingDistance k l ≤ 1 :=
  crossingDistance_le_of_exactPath (ExactPath.single h)

/-- A geometric crossing changes the extended cost by at most one in this direction. -/
theorem unknottingCost_le_of_crossing {k l : Knot} (h : Crossing k l) :
    unknottingCost k ≤ 1 + unknottingCost l := by
  calc
    unknottingCost k ≤ crossingDistance k l + unknottingCost l :=
      crossingDistance_triangle k l unknot
    _ ≤ 1 + unknottingCost l := add_le_add (crossingDistance_le_one h) le_rfl

/-- Both extended inequalities for one actual geometric crossing. -/
theorem unknottingCost_crossing_inequalities {k l : Knot} (h : Crossing k l) :
    unknottingCost k ≤ 1 + unknottingCost l ∧
      unknottingCost l ≤ 1 + unknottingCost k :=
  ⟨unknottingCost_le_of_crossing h, unknottingCost_le_of_crossing h.symm⟩

/-- A concrete smooth crossing homotopy supplies the corresponding cost bound. -/
theorem unknottingCost_le_of_homotopy {K L : Representative}
    (h : CrossingHomotopy K L) :
    unknottingCost (mk K) ≤ 1 + unknottingCost (mk L) :=
  unknottingCost_le_of_crossing (Crossing.of_homotopy h)

end KnotHolonomy.Unknotting


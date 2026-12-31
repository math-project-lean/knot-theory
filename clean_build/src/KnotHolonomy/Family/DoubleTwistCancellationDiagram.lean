import KnotHolonomy.Family.DoubleTwistDiagram
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramBridge

/-!
# Exactly m actual K-box switches in the closed double-twist diagram

The selected crossings are the literal odd half-cells in the physical K box.
The target is an independent diagram with the same actual planar curve and
uniform canceled K over order; the L-box over order is preserved. Exact finite
flip paths give a geometric crossing-distance bound to this target realization.
No unknot or named Conway-family conclusion is asserted.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Family.DoubleTwistCancellationDiagram
attribute [local instance] Classical.propDecidable
open SmoothTwistBox DoubleTwistLayout DoubleTwistEmbedding
open DoubleTwistProjection DoubleTwistCrossingIndex DoubleTwistProjectionRegular DoubleTwistDiagram
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

/-- The j-th selected crossing is the odd half-cell 2j+1 in physical K. -/
def oddKIndex (m : ℕ) (j : Fin m) : CrossingIndex m :=
  (0, TwistCrossings.halfIndex m (j, 1))

theorem oddKIndex_injective (m : ℕ) : Injective (oddKIndex m) := by
  intro j k heq
  have hval := congrArg (fun q : CrossingIndex m => q.2.val) heq
  dsimp [oddKIndex, TwistCrossings.halfIndex] at hval
  exact Fin.ext (by omega)

/-- The explicit Fin m list contains exactly the physical K odd half-cells. -/
theorem oddKIndex_range_iff (m : ℕ) (q : CrossingIndex m) :
    (∃ j : Fin m, oddKIndex m j = q) ↔ q.1 = 0 ∧ q.2.val % 2 = 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    constructor
    · rfl
    · dsimp [oddKIndex, TwistCrossings.halfIndex]
      omega
  · rintro ⟨hbox, hodd⟩
    let j := (TwistCrossings.pairOfHalfIndex m q.2).1
    refine ⟨j, Prod.ext hbox.symm ?_⟩
    apply Fin.ext
    dsimp [oddKIndex, TwistCrossings.halfIndex, j, TwistCrossings.pairOfHalfIndex]
    omega

/-- Distinct literal indices name distinct unordered crossings of the actual diagram. -/
theorem actual_sameCrossing_iff (m : ℕ) (q r : CrossingIndex m) :
    (actualDiagram m).SameCrossing (actualCrossingDouble m q) (actualCrossingDouble m r) ↔ q = r := by
  constructor
  · rintro (h | h)
    · exact (crossingPair_injective m (congrArg Subtype.val h)).symm
    · exact False.elim (crossingPair_ne_swap m r q (congrArg Subtype.val h))
  · rintro rfl
    exact Or.inl rfl

/-- A crossing is selected exactly when its unordered pair is one of the
actual odd K pairs in the given finite set of j indices. -/
def selectedAt (m : ℕ) (S : Finset (Fin m))
    (c : OrderedDouble (actualDiagram m).curve) : Prop :=
  ∃ j ∈ S, (actualDiagram m).SameCrossing (actualCrossingDouble m (oddKIndex m j)) c

theorem selectedAt_swap_iff (m : ℕ) (S : Finset (Fin m))
    (c : OrderedDouble (actualDiagram m).curve) :
    selectedAt m S (swapDouble c) ↔ selectedAt m S c := by
  simp only [selectedAt, Diagram.sameCrossing_swap]

theorem selectedAt_crossing_iff (m : ℕ) (S : Finset (Fin m)) (q : CrossingIndex m) :
    selectedAt m S (actualCrossingDouble m q) ↔ ∃ j ∈ S, oddKIndex m j = q := by
  simp only [selectedAt, actual_sameCrossing_iff]

theorem selectedAt_selected_iff (m : ℕ) (S : Finset (Fin m)) (j : Fin m) :
    selectedAt m S (actualCrossingDouble m (oddKIndex m j)) ↔ j ∈ S := by
  rw [selectedAt_crossing_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    exact (oddKIndex_injective m h) ▸ hk
  · intro hj
    exact ⟨j, hj, rfl⟩

theorem selectedAt_insert_iff (m : ℕ) (S : Finset (Fin m)) (j : Fin m)
    (c : OrderedDouble (actualDiagram m).curve) :
    selectedAt m (insert j S) c ↔
      (actualDiagram m).SameCrossing (actualCrossingDouble m (oddKIndex m j)) c ∨ selectedAt m S c := by
  classical
  simp only [selectedAt, Finset.mem_insert]
  constructor
  · rintro ⟨k, h | h, hc⟩
    · subst k
      exact Or.inl hc
    · exact Or.inr ⟨k, h, hc⟩
  · rintro (h | ⟨k, hk, hc⟩)
    · exact ⟨j, Or.inl rfl, h⟩
    · exact ⟨k, Or.inr hk, hc⟩

/-- Unordered equality transports the literal selection mask. -/
theorem selectedAt_sameCrossing (m : ℕ) (S : Finset (Fin m))
    (c d : OrderedDouble (actualDiagram m).curve)
    (h : (actualDiagram m).SameCrossing c d) : selectedAt m S c ↔ selectedAt m S d := by
  rcases h with rfl | rfl
  · rfl
  · exact (selectedAt_swap_iff m S c).symm

/-- A newly inserted literal crossing is disjoint from all previously selected ones. -/
theorem selectedAt_new_disjoint (m : ℕ) (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S)
    (c : OrderedDouble (actualDiagram m).curve)
    (hc : (actualDiagram m).SameCrossing (actualCrossingDouble m (oddKIndex m j)) c) :
    ¬ selectedAt m S c := by
  intro hS
  have hs := (selectedAt_sameCrossing m S _ c hc).mpr hS
  exact hj ((selectedAt_selected_iff m S j).mp hs)

/-- Switch only the selected actual unordered K crossings, retaining the
entire proved actual planar curve and all its derivative/collision properties. -/
def switchDiagram (m : ℕ) (S : Finset (Fin m)) : Diagram := by
  classical
  exact {
    actualDiagram m with
    «over» := fun c => if selectedAt m S c then !(actualDiagram m).over c else (actualDiagram m).over c
    over_swap := by
      intro c
      by_cases hc : selectedAt m S c
      · have hs := (selectedAt_swap_iff m S c).mpr hc
        simp only [ite_eq_left hc, ite_eq_left hs, Diagram.over_swap, Bool.not_not]
      · have hs : ¬ selectedAt m S (swapDouble c) := by
          simpa only [selectedAt_swap_iff] using hc
        simp only [ite_eq_right hc, ite_eq_right hs, Diagram.over_swap]
  }

@[simp] theorem switchDiagram_curve (m : ℕ) (S : Finset (Fin m)) :
    (switchDiagram m S).curve = (actualDiagram m).curve := rfl

@[simp] theorem switchDiagram_over (m : ℕ) (S : Finset (Fin m))
    (c : OrderedDouble (actualDiagram m).curve) :
    (switchDiagram m S).over c =
      if selectedAt m S c then !(actualDiagram m).over c else (actualDiagram m).over c := rfl

private theorem diagram_eq_of_curve_over (D E : Diagram) (hcurve : D.curve = E.curve)
    (hover : HEq D.over E.over) : D = E := by
  cases D
  cases E
  cases hcurve
  cases hover
  rfl

@[simp] theorem switchDiagram_empty (m : ℕ) : switchDiagram m ∅ = actualDiagram m := by
  apply diagram_eq_of_curve_over (switchDiagram m ∅) (actualDiagram m) rfl
  apply heq_of_eq
  funext c
  change (if selectedAt m ∅ c then !(actualDiagram m).over c else (actualDiagram m).over c) = _
  simp [selectedAt]

/-- Inserting one new selected index is literally one actual Diagram.flip. -/
theorem switchDiagram_insert (m : ℕ) (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) :
    switchDiagram m (insert j S) =
      (switchDiagram m S).flip (actualCrossingDouble m (oddKIndex m j)) := by
  classical
  apply diagram_eq_of_curve_over (switchDiagram m (insert j S))
    ((switchDiagram m S).flip (actualCrossingDouble m (oddKIndex m j))) rfl
  apply heq_of_eq
  funext c
  change (if selectedAt m (insert j S) c then !(actualDiagram m).over c else (actualDiagram m).over c) =
    (if (actualDiagram m).SameCrossing (actualCrossingDouble m (oddKIndex m j)) c then
      !(if selectedAt m S c then !(actualDiagram m).over c else (actualDiagram m).over c) else
      (if selectedAt m S c then !(actualDiagram m).over c else (actualDiagram m).over c))
  by_cases hc : (actualDiagram m).SameCrossing (actualCrossingDouble m (oddKIndex m j)) c
  · have hs := selectedAt_new_disjoint m S j hj c hc
    simp only [selectedAt_insert_iff, hc, true_or, ite_true, hs, ite_false]
  · simp only [selectedAt_insert_iff, hc, false_or, ite_false]

/-- The exact number of actual independent switch edges is the selected set size. -/
theorem switchDiagram_path (m : ℕ) (S : Finset (Fin m)) :
    ExactPath DiagramCrossing S.card (diagramMk (actualDiagram m)) (diagramMk (switchDiagram m S)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [switchDiagram_empty]
      exact .refl
  | @insert j S hj ih =>
      rw [Finset.card_insert_of_notMem hj, switchDiagram_insert m S j hj]
      exact ih.tail (diagramCrossing_flip (switchDiagram m S) (actualCrossingDouble m (oddKIndex m j)))

/-- The independent diagram after switching every actual odd K crossing. -/
def cancelledKDiagram (m : ℕ) : Diagram := switchDiagram m Finset.univ

@[simp] theorem cancelledKDiagram_curve (m : ℕ) :
    (cancelledKDiagram m).curve = (actualDiagram m).curve := rfl

/-- Exactly the physical K odd half-cells are changed by the full selection. -/
theorem selectedAt_univ_crossing_iff (m : ℕ) (q : CrossingIndex m) :
    selectedAt m Finset.univ (actualCrossingDouble m q) ↔ q.1 = 0 ∧ q.2.val % 2 = 1 := by
  rw [selectedAt_crossing_iff]
  simpa only [Finset.mem_univ, true_and] using oddKIndex_range_iff m q

/-- The target's literal upper-branch over bits are uniform false in K and
retain the original actual alternating height order in L. -/
theorem cancelledKDiagram_over_crossing (m : ℕ) (q : CrossingIndex m) :
    (cancelledKDiagram m).over (actualCrossingDouble m q) =
      if q.1 = 0 then false else decide (q.2.val % 2 = 1) := by
  classical
  change (if selectedAt m Finset.univ (actualCrossingDouble m q) then
    !(actualDiagram m).over (actualCrossingDouble m q) else
    (actualDiagram m).over (actualCrossingDouble m q)) = _
  simp only [selectedAt_univ_crossing_iff, actualDiagram_over_crossing]
  rcases q with ⟨p, k⟩
  fin_cases p
  · by_cases hk : k.val % 2 = 1 <;> simp [hk]
  · simp

/-- The K target bits agree with the proved actual canceled-phase strand height order. -/
theorem cancelledKDiagram_over_k_phase (m : ℕ) (k : Fin (2 * m)) :
    (cancelledKDiagram m).over (actualCrossingDouble m (0, k)) =
      TwistCrossings.overAt (cancelledPhase m) (rootParameter m k) := by
  rw [cancelledKDiagram_over_crossing, rootParameter_eq_crossingParameter,
    TwistCrossings.cancelled_over_crossing]
  simp

/-- Exact change characterization for every actual globally ordered crossing. -/
theorem cancelledKDiagram_over_changed_iff (m : ℕ) (c : OrderedDouble (actualDiagram m).curve) :
    (cancelledKDiagram m).over c ≠ (actualDiagram m).over c ↔ selectedAt m Finset.univ c := by
  classical
  by_cases hc : selectedAt m Finset.univ c <;>
    cases hb : (actualDiagram m).over c <;> simp [cancelledKDiagram, switchDiagram_over, hc, hb]

/-- The literal set of changed physical crossing points. -/
def changedCrossingPoints (m : ℕ) : Set Plane :=
  range (fun j : Fin m => crossingLocation m (oddKIndex m j))

theorem changedCrossingPoints_ncard (m : ℕ) : (changedCrossingPoints m).ncard = m := by
  have hinj : Injective (fun j : Fin m => crossingLocation m (oddKIndex m j)) :=
    (crossingLocation_injective m).comp (oddKIndex_injective m)
  rw [changedCrossingPoints, ← image_univ, ncard_image_of_injective _ hinj]
  simp

/-- An explicit exact length-m path of independent diagram crossing switches. -/
theorem cancelledKDiagram_path (m : ℕ) :
    ExactPath DiagramCrossing m (diagramMk (actualDiagram m)) (diagramMk (cancelledKDiagram m)) := by
  simpa only [cancelledKDiagram, Finset.card_univ, Fintype.card_fin] using switchDiagram_path m Finset.univ

/-- The independent diagram distance to the canceled-K target is at most m. -/
theorem cancelledKDiagram_diagramDistance_le (m : ℕ) :
    diagramDistance (diagramMk (actualDiagram m)) (diagramMk (cancelledKDiagram m)) ≤ (m : ℕ∞) :=
  minCost_le_of_exactPath (cancelledKDiagram_path m)

/-- The exact same m switches are witnessed geometric crossing edges between
the actual embedded knot and the canceled-K diagram's actual realization. -/
theorem cancelledKDiagram_geometric_path (m : ℕ) :
    ExactPath Crossing m (actualKnot m) (cancelledKDiagram m).realize := by
  simpa only [diagramClassRealize_mk, actualDiagram_realize] using
    diagramPath_realize (cancelledKDiagram_path m)

/-- Geometric crossing distance to this actual target realization is at most m. -/
theorem cancelledKDiagram_crossingDistance_le (m : ℕ) :
    crossingDistance (actualKnot m) (cancelledKDiagram m).realize ≤ (m : ℕ∞) :=
  crossingDistance_le_of_exactPath (cancelledKDiagram_geometric_path m)

/-- The selected location range is exactly the actual global over-bit change
image, including both possible source orderings of every actual collision. -/
theorem changedCrossingPoints_eq_over_change_image (m : ℕ) :
    changedCrossingPoints m =
      (fun c : OrderedDouble (actualDiagram m).curve => (actualDiagram m).curve c.val.1) ''
        {c | (cancelledKDiagram m).over c ≠ (actualDiagram m).over c} := by
  ext p
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨actualCrossingDouble m (oddKIndex m j), ?_, ?_⟩
    · apply (cancelledKDiagram_over_changed_iff m _).mpr
      exact ⟨j, Finset.mem_univ j, Or.inl rfl⟩
    · exact planarCurve_sourcePoint m (oddKIndex m j) 0
  · rintro ⟨c, hchange, hp⟩
    obtain ⟨j, hj, hc⟩ := (cancelledKDiagram_over_changed_iff m c).mp hchange
    refine ⟨j, ?_⟩
    rcases hc with hc | hc
    · rw [hc] at hp
      exact (planarCurve_sourcePoint m (oddKIndex m j) 0).symm.trans hp
    · rw [hc] at hp
      exact (planarCurve_sourcePoint m (oddKIndex m j) 1).symm.trans hp

/-- Exactly m distinct actual physical crossing points change over order. -/
theorem actual_over_change_points_ncard (m : ℕ) :
    ((fun c : OrderedDouble (actualDiagram m).curve => (actualDiagram m).curve c.val.1) ''
      {c | (cancelledKDiagram m).over c ≠ (actualDiagram m).over c}).ncard = m := by
  rw [← changedCrossingPoints_eq_over_change_image]
  exact changedCrossingPoints_ncard m
end KnotHolonomy.Family.DoubleTwistCancellationDiagram
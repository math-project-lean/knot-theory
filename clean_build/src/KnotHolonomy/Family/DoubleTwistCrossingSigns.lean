import KnotHolonomy.Family.DoubleTwistDiagram

/-!
# Literal oriented over-under determinants of the actual double-twist diagram

The two-plane orientation is the ordered x,y coordinate basis. The source
orientation is actual positive angular displacement x*Circle.exp(t). The
ordered determinant places the actual over tangent before the under tangent.
No named Conway crossing-sign convention or Seifert pairing is asserted.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.DoubleTwistCrossingSigns
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistProjection DoubleTwistProjectionRegular
open DoubleTwistDiagram
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- Actual oriented two-coordinate determinant, with rows u and v. -/
def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

theorem det2_swap (u v : Plane) : det2 v u = -det2 u v := by unfold det2; ring

theorem det2_smul (a b : ℝ) (u v : Plane) :
    det2 (a • u) (b • v) = a * b * det2 u v := by unfold det2; simp; ring

/-- Generic literal determinant in the order actually chosen over, then under. -/
def orderedOverUnderDet (D : Diagram) (c : OrderedDouble D.curve) : ℝ :=
  if D.over c then det2 (angularTangent D.curve c.val.1) (angularTangent D.curve c.val.2)
  else det2 (angularTangent D.curve c.val.2) (angularTangent D.curve c.val.1)

theorem orderedOverUnderDet_swap (D : Diagram) (c : OrderedDouble D.curve) :
    orderedOverUnderDet D (swapDouble c) = orderedOverUnderDet D c := by
  unfold orderedOverUnderDet
  rw [D.over_swap]
  cases h : D.over c <;> simp [swapDouble]

/-- Actual angular tangent of one indexed closed-curve crossing branch. -/
def actualTangent (m : ℕ) (q : CrossingIndex m) (i : Fin 2) : Plane :=
  angularTangent (actualDiagram m).curve (sourcePoint m q i)

theorem actualTangent_eq (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    actualTangent m q i =
      (clockScale m * boxOrientation (physicalBoxTraversal q.1 i)) •
        TwistCrossings.planarTangent m (TwistCrossings.pairOfHalfIndex m q.2) i := by
  rw [actualTangent, actualDiagram_curve, angularTangent_sourcePoint]

/-- The upper/lower labels are fixed physical labels before consulting the over choice. -/
def upperLowerDet (m : ℕ) (q : CrossingIndex m) : ℝ :=
  det2 (actualTangent m q 0) (actualTangent m q 1)

/-- Both physical boxes have exactly the same actual oriented determinant formula. -/
theorem upperLowerDet_eq (m : ℕ) (q : CrossingIndex m) :
    upperLowerDet m q =
      4 * Real.pi * actualHeight m (sourcePoint m q 0) * clockScale m ^ 2 := by
  rw [upperLowerDet, actualTangent_eq, actualTangent_eq, det2_smul,
    actualHeight_sourcePoint, strandSign_zero]
  rcases q with ⟨p, k⟩
  fin_cases p <;>
    simp [physicalBoxTraversal, boxOrientation, TwistCrossings.planarTangent,
      TwistCrossings.pairOfHalfIndex, det2, strandSign] <;> ring

/-- Literal indexed determinant, ordered by the actual diagram over choice. -/
def overUnderDet (m : ℕ) (q : CrossingIndex m) : ℝ :=
  if (actualDiagram m).over (actualCrossingDouble m q) then upperLowerDet m q
  else -upperLowerDet m q

theorem overUnderDet_eq_orderedOverUnderDet (m : ℕ) (q : CrossingIndex m) :
    overUnderDet m q = orderedOverUnderDet (actualDiagram m) (actualCrossingDouble m q) := by
  simp only [overUnderDet, orderedOverUnderDet, upperLowerDet, actualTangent,
    actualCrossingDouble]
  split <;> first | rfl | exact (det2_swap _ _).symm

theorem clockScale_pos (m : ℕ) : 0 < clockScale m :=
  div_pos (period_pos m) (by positivity)

/-- The scale is strictly positive and is computed from the actual source period. -/
def crossingScale (m : ℕ) : ℝ := 4 * Real.pi * clockScale m ^ 2

theorem crossingScale_pos (m : ℕ) : 0 < crossingScale m := by
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos (clockScale_pos m))

/-- Every actual physical crossing has this positive ordered over-under determinant. -/
theorem overUnderDet_eq (m : ℕ) (q : CrossingIndex m) :
    overUnderDet m q = 4 * Real.pi * clockScale m ^ 2 := by
  rw [overUnderDet, actualDiagram_over_crossing, upperLowerDet_eq,
    actualHeight_sourcePoint, strandSign_zero]
  have hp : q.2.val % 2 = 0 ∨ q.2.val % 2 = 1 := by omega
  rcases hp with hp | hp <;> norm_num [hp]

theorem overUnderDet_pos (m : ℕ) (q : CrossingIndex m) : 0 < overUnderDet m q := by
  rw [overUnderDet_eq]
  exact crossingScale_pos m

/-- Exhaustion upgrades the computation to every actual diagram ordered double. -/
theorem actualOrderedDouble_overUnderDet_eq (m : ℕ) (c : OrderedDouble (actualDiagram m).curve) :
    orderedOverUnderDet (actualDiagram m) c = 4 * Real.pi * clockScale m ^ 2 := by
  obtain ⟨q, h | h⟩ := (actualDiagram_double_iff m c.val.1 c.val.2).mp c.property
  · have he : c = actualCrossingDouble m q := Subtype.ext (Prod.ext h.1 h.2)
    rw [he, ← overUnderDet_eq_orderedOverUnderDet, overUnderDet_eq]
  · have he : c = swapDouble (actualCrossingDouble m q) := Subtype.ext (Prod.ext h.1 h.2)
    rw [he, orderedOverUnderDet_swap, ← overUnderDet_eq_orderedOverUnderDet, overUnderDet_eq]

theorem actualOrderedDouble_overUnderDet_pos (m : ℕ) (c : OrderedDouble (actualDiagram m).curve) :
    0 < orderedOverUnderDet (actualDiagram m) c := by
  rw [actualOrderedDouble_overUnderDet_eq]
  exact crossingScale_pos m

/-- Normalization divides only by the proved positive actual source scale. -/
def normalizedOverUnderDet (m : ℕ) (q : CrossingIndex m) : ℝ :=
  overUnderDet m q / crossingScale m

theorem normalizedOverUnderDet_eq_one (m : ℕ) (q : CrossingIndex m) :
    normalizedOverUnderDet m q = 1 := by
  rw [normalizedOverUnderDet, overUnderDet_eq]
  exact div_self (crossingScale_pos m).ne'

end KnotHolonomy.Family.DoubleTwistCrossingSigns



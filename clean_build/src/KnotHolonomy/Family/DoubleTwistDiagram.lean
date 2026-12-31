import KnotHolonomy.Family.DoubleTwistProjectionRegular

/-!
# The actual double-twist diagram and its geometric realization

The independent planar diagram is constructed from the proved actual regular
projection and the actual spatial height. Its canonical diagram realization
has exactly the knot type of the existing concrete sphere embedding.
No named Conway-family identification or orientation claim is assumed.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace KnotHolonomy.Family.DoubleTwistDiagram
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistProjection DoubleTwistCrossingIndex DoubleTwistProjectionRegular
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

/-- The diagram constructed from the actual curve's proved regular projection
and actual third-coordinate crossing order. -/
def actualDiagram (m : ℕ) : Diagram :=
  ProjectionDiagram.ofRegular (circleCurve_smooth m)
    (circleCurve_isSmoothEmbedding m).2.injective (actualRegular m)

@[simp] theorem actualDiagram_curve (m : ℕ) : (actualDiagram m).curve = projectedCurve m := rfl

/-- The actual spatial height is compatible with the constructed diagram. -/
theorem actualDiagram_compatibleHeight (m : ℕ) :
    CompatibleHeight (actualDiagram m) (ProjectionDiagram.height (circleCurve m)) :=
  ProjectionDiagram.ofRegular_compatibleHeight (circleCurve_smooth m)
    (circleCurve_isSmoothEmbedding m).2.injective (actualRegular m)

/-- Lifting the constructed planar curve with its actual height gives exactly
the existing concrete closed spatial curve. -/
theorem actualDiagram_lift (m : ℕ) :
    PlanarLift.lift (actualDiagram m).curve (ProjectionDiagram.height (circleCurve m)) = circleCurve m :=
  ProjectionDiagram.ofRegular_lift (circleCurve_smooth m)
    (circleCurve_isSmoothEmbedding m).2.injective (actualRegular m)

/-- The actual-height representative of the diagram is literally the existing
concrete sphere representative, in the same fixed sphere chart. -/
theorem actualDiagram_realizationWithHeight (m : ℕ) :
    (actualDiagram m).realizationWithHeight (ProjectionDiagram.height (circleCurve m))
      (actualDiagram_compatibleHeight m) = actualRepresentative m := by
  ext z
  rw [Diagram.realizationWithHeight_apply, actualDiagram_lift, actualRepresentative_apply]

/-- The constructed diagram realizes exactly the actual embedded knot type. -/
theorem actualDiagram_realize (m : ℕ) : (actualDiagram m).realize = actualKnot m := by
  calc
    (actualDiagram m).realize = KnotType.mk
      ((actualDiagram m).realizationWithHeight (ProjectionDiagram.height (circleCurve m))
        (actualDiagram_compatibleHeight m)) :=
      (height_realization_eq_canonical (actualDiagram_compatibleHeight m)).symm
    _ = KnotType.mk (actualRepresentative m) :=
      congrArg KnotType.mk (actualDiagram_realizationWithHeight m)
    _ = actualKnot m := rfl

/-- One genuine ordered crossing of the constructed diagram for each actual index. -/
def actualCrossingDouble (m : ℕ) (q : CrossingIndex m) : OrderedDouble (actualDiagram m).curve :=
  ⟨(sourcePoint m q 0, sourcePoint m q 1), sourcePoint_distinct m q, sourcePoint_xy_equal m q⟩

/-- The diagram's over choice is the actual alternating third-coordinate order. -/
theorem actualDiagram_over_crossing (m : ℕ) (q : CrossingIndex m) :
    (actualDiagram m).over (actualCrossingDouble m q) = decide (q.2.val % 2 = 1) := by
  change decide (actualHeight m (sourcePoint m q 1) < actualHeight m (sourcePoint m q 0)) = _
  simp only [actualHeight_order_iff]

/-- Every actual diagram double pair is precisely a listed pair or its swap. -/
theorem actualDiagram_double_iff (m : ℕ) (x y : Circle) :
    (x ≠ y ∧ (actualDiagram m).curve x = (actualDiagram m).curve y) ↔
    ∃ q : CrossingIndex m,
      (x = sourcePoint m q 0 ∧ y = sourcePoint m q 1) ∨
      (x = sourcePoint m q 1 ∧ y = sourcePoint m q 0) :=
  projectedCurve_double_iff m x y

/-- The diagram's full actual crossing-preimage set is the literal indexed range. -/
theorem actualDiagram_crossingPreimages (m : ℕ) :
    (actualDiagram m).crossingPreimages =
      range (fun q : CrossingIndex m × Fin 2 => sourcePoint m q.1 q.2) := by
  ext x
  rw [Diagram.mem_crossingPreimages_iff]
  constructor
  · rintro ⟨y, hne, heq⟩
    obtain ⟨q, h | h⟩ := projectedCurve_double_classify m x y hne heq
    · exact ⟨(q, 0), h.1.symm⟩
    · exact ⟨(q, 1), h.1.symm⟩
  · rintro ⟨⟨q, i⟩, rfl⟩
    fin_cases i
    · exact ⟨sourcePoint m q 1, sourcePoint_distinct m q, sourcePoint_xy_equal m q⟩
    · exact ⟨sourcePoint m q 0, (sourcePoint_distinct m q).symm, (sourcePoint_xy_equal m q).symm⟩

/-- The actual diagram has exactly 8m distinct crossing preimages. -/
theorem actualDiagram_crossingPreimages_ncard (m : ℕ) :
    (actualDiagram m).crossingPreimages.ncard = 8 * m := by
  rw [actualDiagram_crossingPreimages]
  exact sourcePoint_range_ncard m

/-- Every actual crossing location is one of the literal indexed locations. -/
theorem actualDiagram_crossingPoints (m : ℕ) :
    (actualDiagram m).crossingPoints = range (crossingLocation m) := by
  rw [Diagram.crossingPoints, actualDiagram_crossingPreimages]
  ext p
  constructor
  · rintro ⟨z, ⟨⟨q, i⟩, rfl⟩, hp⟩
    exact ⟨q, (planarCurve_sourcePoint m q i).symm.trans hp⟩
  · rintro ⟨q, rfl⟩
    exact ⟨sourcePoint m q 0, ⟨(q, 0), rfl⟩, planarCurve_sourcePoint m q 0⟩

/-- The constructed actual diagram has exactly 4m physical crossing points. -/
theorem actualDiagram_crossingPoints_ncard (m : ℕ) :
    (actualDiagram m).crossingPoints.ncard = 4 * m := by
  rw [actualDiagram_crossingPoints]
  exact crossingLocation_range_ncard m

end KnotHolonomy.Family.DoubleTwistDiagram
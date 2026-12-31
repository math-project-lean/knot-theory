import KnotHolonomy.Family.DoubleTwistCancellationDiagram

/-!
# Explicit actual smooth height after the K-box cancellations

The height is the original literal third coordinate plus the two actual K
phase sine differences. Exact support collars prove smooth Circle descent.
The global actual crossing enumeration proves compatibility with the constructed
cancellation diagram and gives an explicit actual sphere realization bridge.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Family.DoubleTwistCancelledHeight
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistProjection DoubleTwistCrossingIndex DoubleTwistProjectionRegular DoubleTwistDiagram
open DoubleTwistCancellationDiagram
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence
attribute [local instance] Classical.propDecidable

/-- Literal difference between canceled and original strand heights. -/
def heightDelta (m : ℕ) (i : Fin 2) (s : ℝ) : ℝ :=
  strand (cancelledPhase m) i s 2 - strand (fullPhase m) i s 2

theorem heightDelta_smooth (m : ℕ) (i : Fin 2) : ContDiff ℝ ∞ (heightDelta m i) :=
  ((contDiff_pi.mp (strand_smooth (pairPhase_smooth m (-1) 1) i)) 2).sub
    ((contDiff_pi.mp (strand_smooth (pairPhase_smooth m (-1) (-1)) i)) 2)

/-- Both actual phases have the same zero-height straight support collars. -/
theorem heightDelta_zero_collar (m : ℕ) (i : Fin 2) (s : ℝ)
    (hs : s ≤ 0 ∨ 2 * (m : ℝ) ≤ s) : heightDelta m i s = 0 := by
  unfold heightDelta
  rw [cancelled_strand_collar m i hs]
  rcases hs with hs | hs
  · rw [full_strand_left_collar m i hs]
    exact sub_self _
  · rw [full_strand_right_collar m i hs]
    exact sub_self _

/-- Actual canceled raw height changes only the two K box traversals. -/
def rawHeight (m : ℕ) (t : ℝ) : ℝ :=
  rawCurve m t 2 + heightDelta m 0 (boxParameter m 0 t) + heightDelta m 1 (boxParameter m 2 t)

theorem rawHeight_smooth (m : ℕ) : ContDiff ℝ ∞ (rawHeight m) :=
  (((contDiff_pi.mp (rawCurve_smooth m)) 2).add
    ((heightDelta_smooth m 0).comp (boxParameter_smooth m 0))).add
    ((heightDelta_smooth m 1).comp (boxParameter_smooth m 2))

/-- The initial entire seam collar retains the actual original height. -/
theorem rawHeight_left (m : ℕ) (t : ℝ) (ht : t ≤ 1) : rawHeight m t = rawCurve m t 2 := by
  have h0 := heightDelta_zero_collar m 0 (boxParameter m 0 t)
    (boxParameter_before m 0 t (by linarith [boxStart_nonneg m 0]))
  have h2 := heightDelta_zero_collar m 1 (boxParameter m 2 t)
    (boxParameter_before m 2 t (by linarith [boxStart_nonneg m 2]))
  simp only [rawHeight, h0, h2, add_zero]

/-- The final entire seam collar also retains the actual original height. -/
theorem rawHeight_right (m : ℕ) (t : ℝ) (ht : period m - 1 ≤ t) : rawHeight m t = rawCurve m t 2 := by
  have h0 := heightDelta_zero_collar m 0 (boxParameter m 0 t)
    (boxParameter_after m 0 t (by linarith [boxEnd_before_period m 0]))
  have h2 := heightDelta_zero_collar m 1 (boxParameter m 2 t)
    (boxParameter_after m 2 t (by linarith [boxEnd_before_period m 2]))
  simp only [rawHeight, h0, h2, add_zero]

/-- Exact actual seam equality yields smooth periodization, rather than an
assumed smooth closed height certificate. -/
theorem rawHeight_seam (m : ℕ) (t : ℝ) (ht : t ∈ Ioo (-radius) radius) :
    rawHeight m (t + period m) = rawHeight m t := by
  have hl : t ≤ 1 := by dsimp [radius] at ht; linarith [ht.2]
  have hr : period m - 1 ≤ t + period m := by dsimp [radius] at ht; linarith [ht.1]
  rw [rawHeight_right m _ hr, rawHeight_left m t hl]
  exact congrFun (rawCurve_seam m t ht) 2

/-- Actual Circle height is the smooth quotient descent of the actual raw formula. -/
def height (m : ℕ) : Circle → ℝ :=
  PeriodicCircleCurve.descend (period_pos m)
    (PeriodicCircleCurve.periodize_periodic (period_pos m) (rawHeight m))

theorem height_smooth (m : ℕ) : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (height m) :=
  PeriodicCircleCurve.descend_contMDiff (period_pos m)
    (PeriodicCircleCurve.periodize_periodic (period_pos m) (rawHeight m))
    (PeriodicCircleCurve.periodize_contDiff (period_pos m) (rawHeight_smooth m)
      radius_pos (rawHeight_seam m))

theorem height_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    height m (Circle.exp (2 * Real.pi / period m * t)) = rawHeight m t := by
  rw [height, PeriodicCircleCurve.descend_scaled_exp]
  exact PeriodicCircleCurve.periodize_eq_on_Ico (period_pos m) (rawHeight m) ht

/-- Literal zero height of all four actual box translations. -/
theorem boxTranslation_height_zero (m : ℕ) (b : Fin 4) : boxTranslation m b 2 = 0 := by
  fin_cases b <;> rfl

/-- The K height correction for the other traversal vanishes throughout every
actual whole box source interval, by the actual disjoint support clocks. -/
theorem heightDelta_zero_other_box (m : ℕ) (b : Fin 4) (j : Fin 2) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m))
    (hne : b ≠ physicalBoxTraversal 0 j) :
    heightDelta m j (boxParameter m (physicalBoxTraversal 0 j) t) = 0 := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  fin_cases b <;> fin_cases j
  all_goals first
    | exact False.elim (hne rfl)
    | (apply heightDelta_zero_collar
       norm_num [physicalBoxTraversal, boxParameter, boxOrientation, boxStart, boxPhaseStart] at ht ⊢
       dsimp [width] at ht ⊢
       first | (left; linarith [ht.1, ht.2]) | (right; linarith [ht.1, ht.2]))

/-- Exactly physical K uses the canceled phase; physical L uses the actual full phase. -/
def phaseForBox (m : ℕ) (b : Fin 4) : ℝ → ℝ :=
  if b = 0 ∨ b = 2 then cancelledPhase m else fullPhase m

/-- The explicit raw height has the actual canceled/full strand formula on
each whole prescribed box interval, including all attachment collars. -/
theorem rawHeight_box_source (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    rawHeight m t = strand (phaseForBox m b) (boxLabel b) (boxParameter m b t) 2 := by
  have hold : rawCurve m t 2 = strand (fullPhase m) (boxLabel b) (boxParameter m b t) 2 := by
    rw [rawCurve_box_source m b t ht]
    change boxTranslation m b 2 + _ = _
    rw [boxTranslation_height_zero, zero_add]
  fin_cases b
  · have hz := heightDelta_zero_other_box m 0 1 t ht (by decide)
    change heightDelta m 1 (boxParameter m 2 t) = 0 at hz
    rw [rawHeight, hold, hz]
    norm_num [phaseForBox, boxLabel]
    unfold heightDelta
    ring
  · have hz0 := heightDelta_zero_other_box m 1 0 t ht (by decide)
    have hz1 := heightDelta_zero_other_box m 1 1 t ht (by decide)
    change heightDelta m 0 (boxParameter m 0 t) = 0 at hz0
    change heightDelta m 1 (boxParameter m 2 t) = 0 at hz1
    rw [rawHeight, hold, hz0, hz1]
    simp [phaseForBox]
  · have hz := heightDelta_zero_other_box m 2 0 t ht (by decide)
    change heightDelta m 0 (boxParameter m 0 t) = 0 at hz
    rw [rawHeight, hold, hz]
    norm_num [phaseForBox, boxLabel]
    unfold heightDelta
    ring
  · have hz0 := heightDelta_zero_other_box m 3 0 t ht (by decide)
    have hz1 := heightDelta_zero_other_box m 3 1 t ht (by decide)
    change heightDelta m 0 (boxParameter m 0 t) = 0 at hz0
    change heightDelta m 1 (boxParameter m 2 t) = 0 at hz1
    rw [rawHeight, hold, hz0, hz1]
    simp [phaseForBox]

/-- Exact actual height at every indexed crossing: canceled K heights, original L heights. -/
theorem height_sourcePoint (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    height m (sourcePoint m q i) =
      if q.1 = 0 then -strandSign i else actualHeight m (sourcePoint m q i) := by
  rw [sourcePoint, height_scaled_exp m _ (sourceClock_mem_Ico m q i),
    rawHeight_box_source m _ _ (sourceClock_mem_box m q i)]
  simp only [physicalBoxTraversal_label, sourceClock, traversalClock_parameter]
  have hc : strand (cancelledPhase m) i (rootParameter m q.2) 2 = -strandSign i := by
    rw [rootParameter_eq_crossingParameter]
    exact TwistCrossings.cancelled_height_crossing m _ i
  have hf : strand (fullPhase m) i (rootParameter m q.2) 2 = actualHeight m (sourcePoint m q i) := by
    rw [actualHeight, circleCurve_sourcePoint]
    change _ = physicalTranslation m q.1 2 + _
    have hz : physicalTranslation m q.1 2 = 0 := by
      rcases q with ⟨p, k⟩
      fin_cases p <;> rfl
    rw [hz, zero_add]
  rcases q with ⟨p, k⟩
  fin_cases p <;> fin_cases i <;> simp only [phaseForBox, physicalBoxTraversal] at ⊢
  all_goals first | simpa using hc | simpa [sourcePoint, sourceClock, physicalBoxTraversal] using hf

/-- Exact upper-labelled source height order agrees with the derived target over bit. -/
theorem height_order_crossing (m : ℕ) (q : CrossingIndex m) :
    height m (sourcePoint m q 0) > height m (sourcePoint m q 1) ↔
      (cancelledKDiagram m).over (actualCrossingDouble m q) = true := by
  rw [height_sourcePoint, height_sourcePoint, cancelledKDiagram_over_crossing]
  by_cases hp : q.1 = 0
  · simp [hp, strandSign_zero, strandSign_one]
  · simpa only [hp, ite_false, decide_eq_true_eq] using actualHeight_order_iff m q

/-- Swapped actual source order also agrees with the actual coherent target over bit. -/
theorem height_order_crossing_swap (m : ℕ) (q : CrossingIndex m) :
    height m (sourcePoint m q 1) > height m (sourcePoint m q 0) ↔
      (cancelledKDiagram m).over (swapDouble (actualCrossingDouble m q)) = true := by
  rw [height_sourcePoint, height_sourcePoint, Diagram.over_swap, cancelledKDiagram_over_crossing]
  by_cases hp : q.1 = 0
  · simp [hp, strandSign_zero, strandSign_one]
  · have hk : q.2.val % 2 = 0 ∨ q.2.val % 2 = 1 := by omega
    rcases hk with hk | hk <;> norm_num [hp, hk, actualHeight_sourcePoint, strandSign_zero, strandSign_one]

/-- Global collision exhaustion and actual source-height computations construct
compatibility; no desired height order is supplied as a hypothesis. -/
theorem height_compatible (m : ℕ) : CompatibleHeight (cancelledKDiagram m) (height m) := by
  refine ⟨height_smooth m, ?_⟩
  intro c
  obtain ⟨q, h | h⟩ := projectedCurve_double_classify m c.val.1 c.val.2 c.property.1 c.property.2
  · have hc : c = actualCrossingDouble m q := Subtype.ext (Prod.ext h.1 h.2)
    subst c
    exact height_order_crossing m q
  · have hc : c = swapDouble (actualCrossingDouble m q) := Subtype.ext (Prod.ext h.1 h.2)
    subst c
    exact height_order_crossing_swap m q

/-- The explicit actual canceled spatial curve uses the original xy coordinates
and the constructed globally smooth canceled K height. -/
def spaceCurve (m : ℕ) : Circle → Space := PlanarLift.lift (projectedCurve m) (height m)

theorem spaceCurve_smooth (m : ℕ) : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (spaceCurve m) :=
  PlanarLift.lift_contMDiff (projectedCurve_smooth m) (height_smooth m)

/-- The actual lift is a genuine closed smooth embedding, proved from compatibility. -/
theorem spaceCurve_isSmoothEmbedding (m : ℕ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (spaceCurve m) :=
  (height_compatible m).lift_isSmoothEmbedding

/-- Whole actual translated canceled K/full L tangle occurrences in the new spatial curve. -/
theorem spaceCurve_box_source (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    spaceCurve m (Circle.exp (2 * Real.pi / period m * t)) =
      boxTranslation m b + strand (phaseForBox m b) (boxLabel b) (boxParameter m b t) := by
  have hI := box_source_mem_Ico m b t ht
  ext a
  fin_cases a
  · change projectedCurve m (Circle.exp (2 * Real.pi / period m * t)) 0 = _
    rw [projectedCurve_scaled_exp m t hI]
    change rawCurve m t 0 = _
    rw [rawCurve_box_source m b t ht]
    rfl
  · change projectedCurve m (Circle.exp (2 * Real.pi / period m * t)) 1 = _
    rw [projectedCurve_scaled_exp m t hI]
    change rawCurve m t 1 = _
    rw [rawCurve_box_source m b t ht]
    change boxTranslation m b 1 + strandSign (boxLabel b) * Real.cos (fullPhase m (boxParameter m b t)) =
      boxTranslation m b 1 + strandSign (boxLabel b) * Real.cos (phaseForBox m b (boxParameter m b t))
    by_cases hb : b = 0 ∨ b = 2
    · simp only [phaseForBox, hb, ite_true, cos_fullPhase_eq_cancelledPhase]
    · simp only [phaseForBox, hb, ite_false]
  · change height m (Circle.exp (2 * Real.pi / period m * t)) = _
    rw [height_scaled_exp m t hI]
    change rawHeight m t = boxTranslation m b 2 + _
    rw [boxTranslation_height_zero, zero_add]
    exact rawHeight_box_source m b t ht

local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- An actual sphere knot representative built from the explicit canceled spatial embedding. -/
def sphereRepresentative (m : ℕ) : KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (SphereChart.embedding ∘ spaceCurve m)
    ⟨EndpointEmbedding.embedding_comp_isImmersion (spaceCurve_isSmoothEmbedding m).1,
      SphereChart.embedding.isEmbedding.comp (spaceCurve_isSmoothEmbedding m).2⟩

@[simp] theorem sphereRepresentative_apply (m : ℕ) (z : Circle) :
    sphereRepresentative m z = SphereChart.embedding (spaceCurve m z) := rfl

/-- The compatible-height diagram representative is literally this explicit sphere embedding. -/
theorem realizationWithHeight_eq (m : ℕ) :
    (cancelledKDiagram m).realizationWithHeight (height m) (height_compatible m) = sphereRepresentative m := by
  ext z
  rw [Diagram.realizationWithHeight_apply, sphereRepresentative_apply]
  rfl

/-- Knot type of the actual canceled K height construction. -/
def cancelledKnot (m : ℕ) : KnotType.Knot := KnotType.mk (sphereRepresentative m)

/-- The independent canceled-K diagram realizes exactly the constructed actual sphere knot. -/
theorem cancelledKDiagram_realize (m : ℕ) : (cancelledKDiagram m).realize = cancelledKnot m := by
  calc
    (cancelledKDiagram m).realize = KnotType.mk
      ((cancelledKDiagram m).realizationWithHeight (height m) (height_compatible m)) :=
      (height_realization_eq_canonical (height_compatible m)).symm
    _ = KnotType.mk (sphereRepresentative m) := congrArg KnotType.mk (realizationWithHeight_eq m)
    _ = cancelledKnot m := rfl

/-- The actual starting knot reaches the explicit canceled-height knot in exactly m geometric edges. -/
theorem geometric_path (m : ℕ) : ExactPath Crossing m (actualKnot m) (cancelledKnot m) := by
  rw [← cancelledKDiagram_realize]
  exact cancelledKDiagram_geometric_path m

theorem crossingDistance_le (m : ℕ) : crossingDistance (actualKnot m) (cancelledKnot m) ≤ (m : ℕ∞) :=
  crossingDistance_le_of_exactPath (geometric_path m)

/-- The remaining endpoint cost is explicit; no unknot identification is assumed. -/
theorem unknottingCost_le_endpoint (m : ℕ) :
    unknottingCost (actualKnot m) ≤ (m : ℕ∞) + unknottingCost (cancelledKnot m) := by
  exact (crossingDistance_triangle (actualKnot m) (cancelledKnot m) KnotType.unknot).trans
    (add_le_add (crossingDistance_le m) le_rfl)

end KnotHolonomy.Family.DoubleTwistCancelledHeight
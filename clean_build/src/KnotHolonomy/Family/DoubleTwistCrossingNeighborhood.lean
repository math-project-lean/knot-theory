import KnotHolonomy.Family.DoubleTwistProjectionRegular

/-!
# Exhaustion of actual projected points inside crossing neighborhoods

A point of the actual raw curve on its fundamental source interval that enters
one physical box's interior axial strip and central quarter-height window must
lie on one of that same box's two literal traversals. The proof exhausts the
nine actual runs and eight rounded corners; no local-branch hypothesis is used.
The crossing-quarter-rectangle corollaries retain the actual source clock and
literal strand formula. No smoothing or global surface claim is made.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Family.DoubleTwistCrossingNeighborhood
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals
open DoubleTwistPieceData DoubleTwistPieceSeparation DoubleTwistEmbedding
open DoubleTwistProjection DoubleTwistProjectionRegular DoubleTwistCrossingIndex
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- Exhaustion of all seventeen actual source pieces in a physical box's
interior axial strip and central quarter-height window. -/
theorem rawProjected_physicalBox_source (m : ℕ) (p : Fin 2) (t : ℝ)
    (ht : t ∈ Ico 0 (period m))
    (hx : -1 < rawProjected m t 0 - physicalTranslation m p 0 ∧
      rawProjected m t 0 - physicalTranslation m p 0 < width m - 1)
    (hy : |rawProjected m t 1 - physicalTranslation m p 1| < 1 / 4) :
    ∃ i : Fin 2, t ∈ Ioo (boxStart m (physicalBoxTraversal p i))
      (boxStart m (physicalBoxTraversal p i) + width m) := by
  rcases hx with ⟨hxl, hxh⟩
  rcases abs_lt.mp hy with ⟨hyl, hyh⟩
  change -1 < rawCurve m t 0 - physicalTranslation m p 0 at hxl
  change rawCurve m t 0 - physicalTranslation m p 0 < width m - 1 at hxh
  change -(1 / 4 : ℝ) < rawCurve m t 1 - physicalTranslation m p 1 at hyl
  change rawCurve m t 1 - physicalTranslation m p 1 < 1 / 4 at hyh
  have hA := width_ge_two m
  rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨j, hj⟩
  · rw [DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r t hr] at hxl hxh hyl hyh
    rw [runPoint_axial] at hxl hxh
    fin_cases p
    · norm_num [physicalTranslation] at hxl hxh hyl hyh
      fin_cases r
      · refine ⟨0, ?_⟩
        norm_num [physicalBoxTraversal, boxStart]
        norm_num [runAffine] at hxl hxh
        constructor <;> linarith
      · norm_num [runAffine] at hxh
        linarith
      · refine ⟨1, ?_⟩
        norm_num [physicalBoxTraversal, boxStart]
        norm_num [runAffine] at hxl hxh
        constructor <;> linarith
      · norm_num [runAffine] at hxl
      · have hmid : runPoint m 4 t 0 ≤ width m + 2 := by
          rw [runPoint_axial]
          norm_num [runAffine] at hxh ⊢
          linarith
        change -(1 / 4 : ℝ) < runPoint m 4 t 1 at hyl
        rw [projected_run_four_left_collar m t hmid] at hyl
        norm_num [runAffine] at hyl
      · norm_num [runAffine] at hxh
        linarith
      · norm_num [runPoint, runCorrection, runAffine] at hyh
      · norm_num [runAffine] at hxl
      · norm_num [runAffine] at hxl
        linarith [ht.2]
    · norm_num [physicalTranslation] at hxl hxh hyl hyh
      fin_cases r
      · have hmid : width m + 2 < runPoint m 0 t 0 := by
          rw [runPoint_axial]
          norm_num [runAffine] at hxl ⊢
          linarith
        change runPoint m 0 t 1 + 2 < 1 / 4 at hyh
        rw [projected_run_zero_right_collar m t hmid] at hyh
        norm_num [runAffine] at hyh
      · norm_num [runAffine] at hxh
        linarith
      · refine ⟨0, ?_⟩
        norm_num [physicalBoxTraversal, boxStart]
        norm_num [runAffine] at hxl hxh
        constructor <;> linarith
      · norm_num [runAffine] at hxl
        linarith
      · refine ⟨1, ?_⟩
        norm_num [physicalBoxTraversal, boxStart]
        norm_num [runAffine] at hxl hxh
        constructor <;> linarith
      · norm_num [runAffine] at hxh
        linarith
      · norm_num [runPoint, runCorrection, runAffine] at hyh
      · norm_num [runAffine] at hxl
        linarith
      · norm_num [runAffine] at hxl
        linarith [ht.2]
  · rw [DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m j t hj] at hxl hxh
    have hc := cornerCube_axial_outside m j (cornerCurve m j t)
      (cornerCurve_mem_cornerCube m j t hj)
    fin_cases p <;> norm_num [physicalTranslation] at hxl hxh
    all_goals rcases hc with hc | hc <;> linarith

/-- The actual full box parameter is exactly the translated projected axial
coordinate on each of its two literal source traversals. -/
theorem rawProjected_boxParameter (m : ℕ) (p i : Fin 2) (t : ℝ)
    (ht : t ∈ Icc (boxStart m (physicalBoxTraversal p i))
      (boxStart m (physicalBoxTraversal p i) + width m)) :
    boxParameter m (physicalBoxTraversal p i) t =
      rawProjected m t 0 - physicalTranslation m p 0 := by
  rw [rawProjected_box_source m _ t ht, physicalBoxTraversal_translation,
    physicalBoxTraversal_label]
  simp [planarStrand]

/-- The four literal traversal clocks invert the actual phase parameter. -/
theorem boxParameter_traversalClock (m : ℕ) (b : Fin 4) (t : ℝ) :
    traversalClock m b (boxParameter m b t) = t := by
  fin_cases b <;> norm_num [traversalClock, boxParameter, boxOrientation,
    boxStart, boxPhaseStart] <;> ring

/-- Every actual raw projected point entering an indexed crossing's literal
quarter rectangle is on one of that same physical box's two literal branches,
with its genuine source clock and phase parameter recovered from its x value. -/
theorem rawProjected_quarterRectangle_source (m : ℕ) (q : CrossingIndex m) (t : ℝ)
    (ht : t ∈ Ico 0 (period m))
    (hx : |rawProjected m t 0 - crossingLocation m q 0| < 1 / 4)
    (hy : |rawProjected m t 1 - crossingLocation m q 1| < 1 / 4) :
    ∃ i : Fin 2,
      t ∈ Ioo (boxStart m (physicalBoxTraversal q.1 i))
        (boxStart m (physicalBoxTraversal q.1 i) + width m) ∧
      t = traversalClock m (physicalBoxTraversal q.1 i)
        (rawProjected m t 0 - physicalTranslation m q.1 0) ∧
      |(rawProjected m t 0 - physicalTranslation m q.1 0) - rootParameter m q.2| < 1 / 4 ∧
      rawProjected m t = PlanarLift.projection (physicalTranslation m q.1) +
        planarStrand (fullPhase m) i (rawProjected m t 0 - physicalTranslation m q.1 0) := by
  have hs : |(rawProjected m t 0 - physicalTranslation m q.1 0) - rootParameter m q.2| < 1 / 4 := by
    simpa only [crossingLocation, Matrix.cons_val_zero, sub_add_eq_sub_sub] using hx
  have hr := rootParameter_bounds m q.2
  have hs' := abs_lt.mp hs
  have hstrip : -1 < rawProjected m t 0 - physicalTranslation m q.1 0 ∧
      rawProjected m t 0 - physicalTranslation m q.1 0 < width m - 1 := by
    dsimp [width]
    constructor <;> linarith [hr.1, hr.2, hs'.1, hs'.2]
  have hy' : |rawProjected m t 1 - physicalTranslation m q.1 1| < 1 / 4 := by
    simpa only [crossingLocation, Matrix.cons_val_one, Matrix.cons_val_zero] using hy
  obtain ⟨i, hi⟩ := rawProjected_physicalBox_source m q.1 t ht hstrip hy'
  have hic : t ∈ Icc (boxStart m (physicalBoxTraversal q.1 i))
      (boxStart m (physicalBoxTraversal q.1 i) + width m) := ⟨hi.1.le, hi.2.le⟩
  have hp := rawProjected_boxParameter m q.1 i t hic
  refine ⟨i, hi, ?_, hs, ?_⟩
  · rw [← hp, boxParameter_traversalClock]
  · calc
      rawProjected m t = PlanarLift.projection (physicalTranslation m q.1) +
          planarStrand (fullPhase m) i (boxParameter m (physicalBoxTraversal q.1 i) t) := by
        simpa only [physicalBoxTraversal_translation, physicalBoxTraversal_label] using
          rawProjected_box_source m (physicalBoxTraversal q.1 i) t hic
      _ = _ := by rw [hp]

/-- The same exhaustive classification for every point of the actual closed
Circle curve, including its literal source point and full spatial strand value. -/
theorem projectedCurve_quarterRectangle_source (m : ℕ) (q : CrossingIndex m) (z : Circle)
    (hx : |projectedCurve m z 0 - crossingLocation m q 0| < 1 / 4)
    (hy : |projectedCurve m z 1 - crossingLocation m q 1| < 1 / 4) :
    ∃ i : Fin 2,
      traversalClock m (physicalBoxTraversal q.1 i)
          (projectedCurve m z 0 - physicalTranslation m q.1 0) ∈
        Ioo (boxStart m (physicalBoxTraversal q.1 i))
          (boxStart m (physicalBoxTraversal q.1 i) + width m) ∧
      z = Circle.exp (2 * Real.pi / period m *
        traversalClock m (physicalBoxTraversal q.1 i)
          (projectedCurve m z 0 - physicalTranslation m q.1 0)) ∧
      |(projectedCurve m z 0 - physicalTranslation m q.1 0) - rootParameter m q.2| < 1 / 4 ∧
      circleCurve m z = physicalTranslation m q.1 +
        strand (fullPhase m) i (projectedCurve m z 0 - physicalTranslation m q.1 0) := by
  obtain ⟨t, ht, hz⟩ := scaled_exp_surjective_Ico m z
  have hv : projectedCurve m z = rawProjected m t := by
    calc
      projectedCurve m z = projectedCurve m (Circle.exp (2 * Real.pi / period m * t)) :=
        congrArg (projectedCurve m) hz.symm
      _ = rawProjected m t := projectedCurve_scaled_exp m t ht
  have hxraw : |rawProjected m t 0 - crossingLocation m q 0| < 1 / 4 := by
    simpa only [hv] using hx
  have hyraw : |rawProjected m t 1 - crossingLocation m q 1| < 1 / 4 := by
    simpa only [hv] using hy
  obtain ⟨i, hi, hclock, hwindow, _⟩ :=
    rawProjected_quarterRectangle_source m q t ht hxraw hyraw
  have hic : t ∈ Icc (boxStart m (physicalBoxTraversal q.1 i))
      (boxStart m (physicalBoxTraversal q.1 i) + width m) := ⟨hi.1.le, hi.2.le⟩
  have hp := rawProjected_boxParameter m q.1 i t hic
  rw [hv]
  refine ⟨i, ?_, ?_, hwindow, ?_⟩
  · simpa only [← hclock] using hi
  · exact hz.symm.trans (congrArg
      (fun u : ℝ => Circle.exp (2 * Real.pi / period m * u)) hclock)
  · calc
      circleCurve m z = rawCurve m t := by
        rw [← hz, circleCurve_scaled_exp m t ht]
      _ = physicalTranslation m q.1 +
          strand (fullPhase m) i (boxParameter m (physicalBoxTraversal q.1 i) t) := by
        simpa only [physicalBoxTraversal_translation, physicalBoxTraversal_label] using
          rawCurve_box_source m (physicalBoxTraversal q.1 i) t hic
      _ = _ := by rw [hp]
end KnotHolonomy.Family.DoubleTwistCrossingNeighborhood



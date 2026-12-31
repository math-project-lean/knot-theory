import KnotHolonomy.ProofExecution20261018.Task0302Cap1Collar

/-! Two literal coordinate restrictions on the original closed old images.
No exact image equality, nonemptiness, whole north avoidance, or Gauss integer
is asserted. The period seam is retained through actual clock periodicity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.OldAxis
open KnotHolonomy.Family
open KnotHolonomy.Geometry.OrientedCrossingSmoothing
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex TwistCrossings
open DoubleTwistSeifertCircles DoubleTwistSeifertPermutation DoubleTwistSeifertSourcePieces
open DoubleTwistSeifertGlobalBridgeCut DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistCurve DoubleTwistIntervals DoubleTwistPieceData DoubleTwistProjection
variable (m : ℕ) (hm : 0 < m)

private theorem raw_affine (r : Fin 9) (v : ℝ) (hr : v ∈ runInterval m r)
    (hg : affineRunGate m r v) :
    rawProjected m v = fun j : Fin 2 => runAffine m r v j.castSucc := by
  rw [rawProjected, Function.comp_apply,
    DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r v hr, runPoint_eq_affine_of_gate m r v hg]
  rfl

private theorem raw_corner_chamber (i : Fin 8) (v : ℝ) (hi : v ∈ cornerInterval m i) :
    rawProjected m v ∈ cornerChamber m i := by
  have hu : |v - cornerTime m i| ≤ radius := by
    apply abs_le.mpr
    constructor <;> have hl := hi.1 <;> have hh := hi.2 <;>
      dsimp [cornerStart, cornerEnd] at hl hh <;> linarith
  have hp := polygonCorner_mem_chamber m i (v - cornerTime m i) hu
  have hc : cornerComposition m (polygonCorner m i (v - cornerTime m i)) ∈ cornerChamber m i := by
    rw [cornerComposition_on_chamber m i _ hp]
    exact cornerHomeomorph_mapsTo_chamber m i hp
  rw [cornerComposition_polygon m i _ hu] at hc
  rw [rawProjected, Function.comp_apply,
    DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i v hi]
  exact hc

private theorem first_sheet_sign (p j : Fin 2) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) (firstCut m hm)) :
    rawProjected m (traversalClock m (physicalBoxTraversal p j) s) 1 =
        physicalTranslation m p 1 + strandSign j * cosineCoordinate m s ∧
      0 < cosineCoordinate m s := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hf := firstCut_bounds m hm
  have hs' : s ∈ Icc (0 : ℝ) (2 * (m : ℝ)) := ⟨hs.1, by linarith [hs.2, hf.2]⟩
  constructor
  · exact congrFun (rawProjected_traversal_eq_physicalSheetPoint m p j s hs') 1
  · have hc := firstSheet_cosine_bounds m hm s hs
    have hR : 0 < firstR m hm := targetRadius_pos _ _
    linarith [hc.1]

private theorem first_sheet_negative (p : Fin 2) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) (firstCut m hm)) :
    rawProjected m (traversalClock m (physicalBoxTraversal p 1) s) 1 < 0 := by
  have h := first_sheet_sign m hm p 1 s hs
  rw [h.1]
  fin_cases p <;> norm_num [physicalTranslation, strandSign] <;> linarith [h.2]

private theorem last_sheet_negative (s : ℝ)
    (hs : s ∈ Icc (lastCut m hm) (2 * (m : ℝ))) :
    rawProjected m (traversalClock m (physicalBoxTraversal 1 1) s) 1 < 0 := by
  have hl := lastCut_bounds m hm
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs' : s ∈ Icc (0 : ℝ) (2 * (m : ℝ)) := ⟨by linarith [hs.1, hl.1], hs.2⟩
  have he := congrFun (rawProjected_traversal_eq_physicalSheetPoint m 1 1 s hs') 1
  have hc := lastSheet_cosine_bounds m hm s hs
  have hR : 0 < lastR m hm := targetRadius_pos _ _
  norm_num [physicalSheetPoint, physicalTranslation, strandSign] at he
  linarith [hc.1]

private theorem raw_old_two_negative (v : ℝ)
    (hv : v ∈ Icc (4 * width m + 13 - firstCut m hm) (5 * width m + 25 + firstCut m hm)) :
    rawProjected m v 1 < 0 := by
  have hf := firstCut_bounds m hm
  have hW := width_ge_two m
  have hP : period m = 8 * width m + 50 := rfl
  have ht : v ∈ Icc (0 : ℝ) (period m) := by constructor <;> linarith [hv.1, hv.2, hf.2]
  rcases source_interval_cover_closed m v ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · have hlo := hr.1
    have hhi := hr.2
    fin_cases r <;> norm_num [runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius, period] at hlo hhi
    · linarith [hv.1, hf.2]
    · linarith [hv.1, hf.2]
    · by_cases hg : 4 * width m + 13 ≤ v
      · have hgate : affineRunGate m 2 v := Or.inl hg
        rw [raw_affine m 2 v hr hgate]
        norm_num [runAffine]
      · let s := 4 * width m + 13 - v
        have hs : s ∈ Icc (0 : ℝ) (firstCut m hm) := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [hv.1]⟩
        have he : traversalClock m (physicalBoxTraversal 0 1) s = v := by
          norm_num [traversalClock, physicalBoxTraversal, s] <;> ring
        rw [← he]
        exact first_sheet_negative m hm 0 s hs
    · rw [raw_affine m 3 v hr (by trivial)]
      norm_num [runAffine]
      linarith
    · by_cases hg : v ≤ 5 * width m + 25
      · have hgate : affineRunGate m 4 v := Or.inl hg
        rw [raw_affine m 4 v hr hgate]
        norm_num [runAffine]
      · let s := v - 5 * width m - 25
        have hs : s ∈ Icc (0 : ℝ) (firstCut m hm) := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [hv.2]⟩
        have he : traversalClock m (physicalBoxTraversal 1 1) s = v := by
          norm_num [traversalClock, physicalBoxTraversal, s] <;> ring
        rw [← he]
        exact first_sheet_negative m hm 1 s hs
    · linarith [hv.2, hf.2]
    · linarith [hv.2, hf.2]
    · linarith [hv.2, hf.2]
    · linarith [hv.2, hf.2]
  · have hlo := hi.1
    have hhi := hi.2
    have hb := abs_lt.mp (raw_corner_chamber m i v hi (1 : Fin 2))
    fin_cases i <;> norm_num [cornerStart, cornerEnd, cornerTime, cornerPoint, radius] at hlo hhi hb
    all_goals linarith [hv.1, hv.2, hf.2]

private theorem raw_head_positive (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (1 + firstCut m hm)) :
    0 < rawProjected m v 1 := by
  have hf := firstCut_bounds m hm
  have hW := width_ge_two m
  have hr : v ∈ runInterval m 0 := by
    change 0 ≤ v ∧ v ≤ 2 * width m + 6 - radius
    constructor
    · exact hv.1
    · norm_num [radius]
      linarith [hv.2, hf.2]
  by_cases hg : v ≤ 1
  · have hgate : affineRunGate m 0 v := Or.inl hg
    rw [raw_affine m 0 v hr hgate]
    norm_num [runAffine]
  · let s := v - 1
    have hs : s ∈ Icc (0 : ℝ) (firstCut m hm) := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [hv.2]⟩
    have he : traversalClock m (physicalBoxTraversal 0 0) s = v := by
      norm_num [traversalClock, physicalBoxTraversal, s] <;> ring
    have h := first_sheet_sign m hm 0 0 s hs
    rw [he] at h
    norm_num [physicalTranslation, strandSign] at h
    linarith [h.1, h.2]

private theorem raw_tail_axis (v : ℝ)
    (hv : v ∈ Icc (5 * width m + 25 + lastCut m hm) (period m))
    (hz : rawProjected m v 1 = 0) : rawProjected m v 0 = 2 * width m + 7 := by
  have hl := lastCut_bounds m hm
  have hW := width_ge_two m
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw : width m = 2 * (m : ℝ) + 2 := rfl
  have ht : v ∈ Icc (0 : ℝ) (period m) := ⟨by linarith [hv.1, hl.1], hv.2⟩
  rcases source_interval_cover_closed m v ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · have hlo := hr.1
    have hhi := hr.2
    fin_cases r <;> norm_num [runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius, period] at hlo hhi
    · exfalso; linarith [hv.1, hl.1]
    · exfalso; linarith [hv.1, hl.1]
    · exfalso; linarith [hv.1, hl.1]
    · exfalso; linarith [hv.1, hl.1]
    · by_cases hg : 6 * width m + 23 ≤ v
      · have hgate : affineRunGate m 4 v := Or.inr hg
        rw [raw_affine m 4 v hr hgate] at hz
        norm_num [runAffine] at hz
      · let s := v - 5 * width m - 25
        have hs : s ∈ Icc (lastCut m hm) (2 * (m : ℝ)) := by
          constructor <;> dsimp [s] <;> linarith [hv.1]
        have he : traversalClock m (physicalBoxTraversal 1 1) s = v := by
          norm_num [traversalClock, physicalBoxTraversal, s] <;> ring
        have hn := last_sheet_negative m hm s hs
        rw [he] at hn
        exfalso
        linarith
    · rw [raw_affine m 5 v hr (by trivial)]
      rfl
    · rw [raw_affine m 6 v hr (by trivial)] at hz
      norm_num [runAffine] at hz
    · rw [raw_affine m 7 v hr (by trivial)] at hz
      norm_num [runAffine] at hz
      exfalso
      linarith
    · rw [raw_affine m 8 v hr (by trivial)] at hz
      norm_num [runAffine] at hz
  · have hlo := hi.1
    have hhi := hi.2
    have hb := abs_lt.mp (raw_corner_chamber m i v hi (1 : Fin 2))
    exfalso
    fin_cases i <;> norm_num [cornerStart, cornerEnd, cornerTime, cornerPoint, radius] at hlo hhi hb
    all_goals linarith [hv.1, hl.1]

/-- Every point of the actual closed old2 image has strictly negative y. -/
theorem outerOldImage_two_y_neg (q : DoubleTwistSeifertOuterPlanarCarrier.Plane)
    (hq : q ∈ outerOldImage m hm (2 : Fin 4)) : q 1 < 0 := by
  rw [outerOldImage_eq_clock_image] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  rw [outerOld_start_clock, outerOld_end_clock] at hv
  norm_num at hv
  have hf := firstCut_bounds m hm
  have hW := width_ge_two m
  have hP : period m = 8 * width m + 50 := rfl
  have ht : v ∈ Icc (0 : ℝ) (period m) := by constructor <;> linarith [hv.1, hv.2, hf.2]
  rw [clockCurve_eq_raw_Icc m v ht]
  exact raw_old_two_negative m hm v ⟨by linarith [hv.1], hv.2⟩

private theorem old_one_axis (q : DoubleTwistSeifertOuterPlanarCarrier.Plane)
    (hq : q ∈ outerOldImage m hm (1 : Fin 4)) (hz : q 1 = 0) : q 0 = 2 * width m + 7 := by
  rw [outerOldImage_eq_clock_image] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  rw [outerOld_start_clock, outerOld_end_clock] at hv
  norm_num at hv
  have hf := firstCut_bounds m hm
  have hl := lastCut_bounds m hm
  have hW := width_ge_two m
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hvP : v ≤ period m
  · have ht : v ∈ Icc (0 : ℝ) (period m) := ⟨by linarith [hv.1, hl.1], hvP⟩
    rw [clockCurve_eq_raw_Icc m v ht] at hz ⊢
    exact raw_tail_axis m hm v ⟨hv.1, hvP⟩ hz
  · let u := v - period m
    have hu : u ∈ Icc (0 : ℝ) (1 + firstCut m hm) := by
      constructor <;> dsimp [u] <;> linarith [hv.2]
    have huP : u ∈ Icc (0 : ℝ) (period m) := by
      have hP : period m = 8 * width m + 50 := rfl
      exact ⟨hu.1, by linarith [hu.2, hf.2]⟩
    have he : clockCurve m v = clockCurve m u := ((clockCurve_periodic m).sub_eq v).symm
    rw [he, clockCurve_eq_raw_Icc m u huP] at hz
    have hp := raw_head_positive m hm u hu
    exfalso
    linarith

/-- On the actual closed union old1/old2, the y=0 subset lies on the literal
right vertical line. No exact set equality or existence of such a point is claimed. -/
theorem outerOldImage_one_two_axis_x (q : DoubleTwistSeifertOuterPlanarCarrier.Plane)
    (hq : q ∈ outerOldImage m hm (1 : Fin 4) ∪ outerOldImage m hm (2 : Fin 4))
    (hz : q 1 = 0) : q 0 = 2 * DoubleTwistLayout.width m + 7 := by
  rcases hq with h1 | h2
  · exact old_one_axis m hm q h1 hz
  · have hn := outerOldImage_two_y_neg m hm q h2
    exfalso
    linarith

#check outerOldImage_two_y_neg
#check outerOldImage_one_two_axis_x
#print axioms outerOldImage_two_y_neg
#print axioms outerOldImage_one_two_axis_x
#print outerOldImage_two_y_neg
#print outerOldImage_one_two_axis_x
end KnotHolonomy.ProofExecution20261018.Task0302.OldAxis

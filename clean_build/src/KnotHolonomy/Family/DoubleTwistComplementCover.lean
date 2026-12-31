import KnotHolonomy.Family.DoubleTwistEmbedding

/-!
The literal mid-gap plane cuts the actual double-twist embedding in exactly
four connector points. These are geometric facts for a future Conway-sphere
open cover; no handlebody retraction or group presentation is assumed here.
-/

noncomputable section
open Set Function
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Family.DoubleTwistComplementCover

open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals
open DoubleTwistPieceData DoubleTwistPieceEvaluations DoubleTwistPieceSeparation
open DoubleTwistEmbedding

/-- The actual plane lies strictly in the reserved gap between the two boxes. -/
def cutAxis (m : ℕ) : ℝ := width m + 2

def cutPlane (m : ℕ) : Set Space := {p | p 0 = cutAxis m}

def cutRun : Fin 4 → Fin 9 := ![0, 2, 4, 6]

def cutClock (m : ℕ) : Fin 4 → ℝ :=
  ![width m + 2, 3 * width m + 12, 5 * width m + 22, 7 * width m + 39]

def cutY : Fin 4 → ℝ := ![1, -1, -3, 4]

def cutPoint (m : ℕ) (j : Fin 4) : Space := ![cutAxis m, cutY j, 0]

theorem cutAxis_in_gap (m : ℕ) : width m < cutAxis m ∧ cutAxis m < width m + 4 := by
  dsimp [cutAxis]
  constructor <;> linarith

theorem cutClock_mem_run (m : ℕ) (j : Fin 4) :
    cutClock m j ∈ runInterval m (cutRun j) := by
  have hw := width_ge_two m
  fin_cases j <;>
    norm_num [cutClock, cutRun, runInterval, runStart, runEnd, cornerStart, cornerEnd,
      cornerTime, radius] <;> constructor <;> linarith

theorem cutClock_mem_Ico (m : ℕ) (j : Fin 4) : cutClock m j ∈ Ico 0 (period m) := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [cutClock, period] <;> constructor <;> linarith

/-- At the literal mid-gap plane all actual twist corrections vanish. -/
theorem runPoint_eq_affine_on_cut (m : ℕ) (r : Fin 9) (t : ℝ)
    (hx : runPoint m r t 0 = cutAxis m) : runPoint m r t = runAffine m r t := by
  rw [runPoint_axial] at hx
  fin_cases r
  · have hc : correction m 0 (t - 1) = 0 := by
      apply correction_zero_collar
      right
      simp [runAffine, cutAxis, width] at hx
      linarith
    simp [runPoint, runCorrection, hc]
  · simp [runPoint, runCorrection]
  · have hc0 : correction m 0 (3 * width m + 9 - t) = 0 := by
      apply correction_zero_collar
      left
      simp [runAffine, cutAxis] at hx
      linarith
    have hc1 : correction m 1 (4 * width m + 13 - t) = 0 := by
      apply correction_zero_collar
      right
      simp [runAffine, cutAxis, width] at hx ⊢
      linarith
    simp [runPoint, runCorrection, hc0, hc1]
  · simp [runPoint, runCorrection]
  · have hc : correction m 1 (t - 5 * width m - 25) = 0 := by
      apply correction_zero_collar
      left
      simp [runAffine, cutAxis] at hx
      linarith
    simp [runPoint, runCorrection, hc]
  · simp [runPoint, runCorrection]
  · simp [runPoint, runCorrection]
  · simp [runPoint, runCorrection]
  · simp [runPoint, runCorrection]

theorem runPoint_cutClock (m : ℕ) (j : Fin 4) :
    runPoint m (cutRun j) (cutClock m j) = cutPoint m j := by
  have hx : runPoint m (cutRun j) (cutClock m j) 0 = cutAxis m := by
    rw [runPoint_axial]
    fin_cases j <;> simp [runAffine, cutRun, cutClock, cutAxis] <;> ring
  rw [runPoint_eq_affine_on_cut m _ _ hx]
  ext a
  fin_cases j <;> fin_cases a <;> simp [runAffine, cutRun, cutClock, cutPoint, cutY, cutAxis] <;> ring

theorem rawCurve_cutClock (m : ℕ) (j : Fin 4) :
    rawCurve m (cutClock m j) = cutPoint m j := by
  rw [rawCurve_eq_runPoint m (cutRun j) _ (cutClock_mem_run m j), runPoint_cutClock]

/-- No rounded corner touches the actual mid-gap cut plane. -/
theorem cornerCurve_not_on_cut (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m i) : cornerCurve m i t 0 ≠ cutAxis m := by
  have hw := width_ge_two m
  have hx := cornerCube_axial_outside m i (cornerCurve m i t) (cornerCurve_mem_cornerCube m i t ht)
  intro he
  rw [he] at hx
  rcases hx with hx | hx <;> dsimp [cutAxis] at hx <;> linarith

/-- On the actual single source clock the cut plane has precisely four preimages. -/
theorem rawCurve_on_cut_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    rawCurve m t 0 = cutAxis m ↔ ∃ j : Fin 4, t = cutClock m j := by
  constructor
  · intro hx
    have hw := width_ge_two m
    rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
    · rw [rawCurve_eq_runPoint m r t hr, runPoint_axial] at hx
      fin_cases r
      · refine ⟨0, ?_⟩
        simpa [runAffine, cutAxis, cutClock] using hx
      · simp [runAffine, cutAxis] at hx
        linarith
      · refine ⟨1, ?_⟩
        simp [runAffine, cutAxis] at hx
        simp [cutClock]
        linarith
      · simp [runAffine, cutAxis] at hx
        linarith
      · refine ⟨2, ?_⟩
        simp [runAffine, cutAxis] at hx
        simp [cutClock]
        linarith
      · simp [runAffine, cutAxis] at hx
        linarith
      · refine ⟨3, ?_⟩
        simp [runAffine, cutAxis] at hx
        simp [cutClock]
        linarith
      · simp [runAffine, cutAxis] at hx
        linarith
      · simp [runAffine, cutAxis] at hx
        linarith [ht.2]
    · rw [rawCurve_eq_cornerCurve m i t hi] at hx
      exact (cornerCurve_not_on_cut m i t hi hx).elim
  · rintro ⟨j, rfl⟩
    rw [rawCurve_cutClock]
    simp [cutPoint]

/-- The actual raw tangent is transverse to the cut plane at every puncture. -/
theorem rawCurve_deriv_cutClock (m : ℕ) (j : Fin 4) :
    deriv (rawCurve m) (cutClock m j) 0 = (![1, -1, 1, -1] : Fin 4 → ℝ) j := by
  rw [rawCurve_deriv_eq_runPoint m (cutRun j) _ (cutClock_mem_run m j)]
  have hd := runPoint_deriv_clock m (cutRun j) (cutClock m j)
  fin_cases j <;> simpa [cutRun, runClockAxis, runClockSlope] using hd

theorem rawCurve_deriv_cutClock_ne_zero (m : ℕ) (j : Fin 4) :
    deriv (rawCurve m) (cutClock m j) 0 ≠ 0 := by
  rw [rawCurve_deriv_cutClock]
  fin_cases j <;> norm_num

/-- The four actual puncture positions are distinct. -/
theorem cutPoint_injective (m : ℕ) : Injective (cutPoint m) := by
  intro i j h
  have hy := congrFun h 1
  fin_cases i <;> fin_cases j <;> norm_num [cutPoint, cutY] at hy
  all_goals rfl
/-- The plane meets the image of the actual closed Circle curve in exactly
these four distinct spatial points. -/
theorem circle_image_cut (m : ℕ) :
    range (circleCurve m) ∩ cutPlane m = range (cutPoint m) := by
  ext q
  constructor
  · rintro ⟨⟨z, hz⟩, hq⟩
    obtain ⟨t, ht⟩ := PeriodicCircleCurve.scaled_exp_surjective (period_pos m) z
    let s := toIcoMod (period_pos m) 0 t
    have hs : s ∈ Ico 0 (period m) := by
      simpa only [zero_add] using toIcoMod_mem_Ico (period_pos m) 0 t
    have he : circleCurve m z = rawCurve m s := by
      rw [← ht, circleCurve, PeriodicCircleCurve.descend_scaled_exp]
      rfl
    have hr : rawCurve m s = q := he.symm.trans hz
    have hc : rawCurve m s 0 = cutAxis m := by
      rw [hr]
      exact hq
    obtain ⟨j, hj⟩ := (rawCurve_on_cut_iff m s hs).mp hc
    refine ⟨j, ?_⟩
    rw [← rawCurve_cutClock, ← hj]
    exact hr
  · rintro ⟨j, rfl⟩
    constructor
    · refine ⟨Circle.exp (2 * Real.pi / period m * cutClock m j), ?_⟩
      rw [circleCurve_scaled_exp m _ (cutClock_mem_Ico m j), rawCurve_cutClock]
    · simp [cutPlane, cutPoint]

open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.KnotType

/-- The literal spatial plane, transported by the actual fixed sphere chart.
The omitted chart point has not yet been adjoined to make a closed Conway sphere. -/
def sphereCutPlane (m : ℕ) : Set S3 := SphereChart.embedding '' cutPlane m

def sphereCutPoint (m : ℕ) (j : Fin 4) : S3 := SphereChart.embedding (cutPoint m j)

/-- The actual smooth sphere representative meets the transported plane in
exactly four actual chart images. -/
theorem actualRepresentative_image_cut (m : ℕ) :
    range (actualRepresentative m) ∩ sphereCutPlane m = range (sphereCutPoint m) := by
  ext q
  constructor
  · rintro ⟨⟨z, hz⟩, ⟨x, hx, hxq⟩⟩
    have he : SphereChart.embedding (circleCurve m z) = SphereChart.embedding x := by
      rw [← actualRepresentative_apply]
      exact hz.trans hxq.symm
    have hcx : circleCurve m z = x := SphereChart.embedding.isEmbedding.injective he
    have hmem : circleCurve m z ∈ range (circleCurve m) ∩ cutPlane m :=
      ⟨⟨z, rfl⟩, hcx.symm ▸ hx⟩
    rw [circle_image_cut] at hmem
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, ?_⟩
    rw [sphereCutPoint, hj, ← actualRepresentative_apply]
    exact hz
  · rintro ⟨j, rfl⟩
    constructor
    · refine ⟨Circle.exp (2 * Real.pi / period m * cutClock m j), ?_⟩
      rw [actualRepresentative_scaled_exp m _ (cutClock_mem_Ico m j), rawCurve_cutClock]
      rfl
    · exact ⟨cutPoint m j, by simp [cutPlane, cutPoint], rfl⟩

theorem sphereCutPoint_injective (m : ℕ) : Injective (sphereCutPoint m) := by
  intro i j h
  exact cutPoint_injective m (SphereChart.embedding.isEmbedding.injective h)
/-- The actual spatial complement of the proved embedded Circle curve. -/
abbrev SpatialComplement (m : ℕ) := ↥((range (circleCurve m))ᶜ)

theorem spatialComplement_isOpen (m : ℕ) : IsOpen ((range (circleCurve m))ᶜ) :=
  (isCompact_range (circleCurve_smooth m).continuous).isClosed.isOpen_compl

/-- An actual open left halfspace in the actual spatial knot complement. -/
def leftRegion (m : ℕ) : Set (SpatialComplement m) := {p | p.1 0 < cutAxis m + 1}

/-- An actual open right halfspace with the reserved overlap slab. -/
def rightRegion (m : ℕ) : Set (SpatialComplement m) := {p | cutAxis m - 1 < p.1 0}

theorem leftRegion_isOpen (m : ℕ) : IsOpen (leftRegion m) :=
  isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const

theorem rightRegion_isOpen (m : ℕ) : IsOpen (rightRegion m) :=
  isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)

/-- This is a genuine cover of the actual complement, with no group hypothesis. -/
theorem leftRegion_union_rightRegion (m : ℕ) : leftRegion m ∪ rightRegion m = univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro p
  by_cases hp : p.1 0 < cutAxis m + 1
  · exact Or.inl hp
  · right
    change cutAxis m - 1 < p.1 0
    have hh := le_of_not_gt hp
    linarith

/-- Its intersection is the literal open slab in the actual spatial complement. -/
theorem leftRegion_inter_rightRegion (m : ℕ) :
    leftRegion m ∩ rightRegion m = {p | p.1 0 ∈ Ioo (cutAxis m - 1) (cutAxis m + 1)} := by
  ext p
  change (p.1 0 < cutAxis m + 1 ∧ cutAxis m - 1 < p.1 0) ↔
    (cutAxis m - 1 < p.1 0 ∧ p.1 0 < cutAxis m + 1)
  exact and_comm

/-- Every point on the punctured cut plane lies in both genuine cover regions. -/
theorem cutPlane_mem_intersection (m : ℕ) (p : SpatialComplement m)
    (hp : p.1 ∈ cutPlane m) : p ∈ leftRegion m ∩ rightRegion m := by
  change p.1 0 = cutAxis m at hp
  change p.1 0 < cutAxis m + 1 ∧ cutAxis m - 1 < p.1 0
  rw [hp]
  constructor <;> linarith
/-- A literal point above the four punctures, on the actual cut plane. -/
def cutBaseSpace (m : ℕ) : Space := ![cutAxis m, 0, 1]

theorem cutBaseSpace_not_mem_image (m : ℕ) : cutBaseSpace m ∉ range (circleCurve m) := by
  intro hp
  have hm : cutBaseSpace m ∈ range (circleCurve m) ∩ cutPlane m :=
    ⟨hp, by simp [cutPlane, cutBaseSpace]⟩
  rw [circle_image_cut] at hm
  obtain ⟨j, hj⟩ := hm
  have hz := congrFun hj 2
  norm_num [cutPoint, cutBaseSpace] at hz

/-- A proved actual common basepoint for the spatial-complement open cover. -/
def coverBasePoint (m : ℕ) : SpatialComplement m :=
  ⟨cutBaseSpace m, cutBaseSpace_not_mem_image m⟩

theorem coverBasePoint_mem_intersection (m : ℕ) :
    coverBasePoint m ∈ leftRegion m ∩ rightRegion m := by
  apply cutPlane_mem_intersection
  simp [coverBasePoint, cutBaseSpace, cutPlane]

end KnotHolonomy.Family.DoubleTwistComplementCover

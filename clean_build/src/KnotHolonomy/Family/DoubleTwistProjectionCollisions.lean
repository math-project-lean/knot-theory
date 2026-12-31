import KnotHolonomy.Family.DoubleTwistProjection

/-!
# Exhaustion of the actual double-twist planar collisions

All equalities concern the literal xy projection of the actual raw curve.
The frozen projection definitions and regularity proofs are imported.
-/

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Family.DoubleTwistProjection
open KnotHolonomy.Unknotting.DiagramEquivalence
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals
open DoubleTwistPieceData DoubleTwistEmbedding DoubleTwistPieceSeparation

/-- The right collar of the actual upper K run has zero twist correction. -/
theorem projected_run_zero_right_collar (m : ℕ) (t : ℝ)
    (hx : width m + 2 < runPoint m 0 t 0) : runPoint m 0 t = runAffine m 0 t := by
  rw [runPoint_axial] at hx
  simp [runAffine] at hx
  have hz : correction m 0 (t - 1) = 0 := by
    apply correction_zero_collar
    right
    dsimp [width] at hx ⊢
    linarith
  simp [runPoint, runCorrection, hz]

/-- The left collar of the actual lower L run has zero twist correction. -/
theorem projected_run_four_left_collar (m : ℕ) (t : ℝ)
    (hx : runPoint m 4 t 0 ≤ width m + 2) : runPoint m 4 t = runAffine m 4 t := by
  rw [runPoint_axial] at hx
  simp [runAffine] at hx
  have hz : correction m 1 (t - 5 * width m - 25) = 0 := by
    apply correction_zero_collar
    left
    linarith
  simp [runPoint, runCorrection, hz]

/-- Literal lower K strand bounds on the left side of the middle run. -/
theorem projected_middle_k_ybounds (m : ℕ) (t : ℝ)
    (hx : runPoint m 2 t 0 ≤ width m + 2) :
    -1 ≤ runPoint m 2 t 1 ∧ runPoint m 2 t 1 ≤ 1 := by
  have hy := congrFun (runPoint_two_k_strand m t hx) 1
  simp [strand, strandSign] at hy
  constructor <;> linarith [Real.neg_one_le_cos (fullPhase m (4 * width m + 13 - t)),
    Real.cos_le_one (fullPhase m (4 * width m + 13 - t))]

/-- Literal upper L strand bounds on the right side of the middle run. -/
theorem projected_middle_l_ybounds (m : ℕ) (t : ℝ)
    (hx : width m + 2 < runPoint m 2 t 0) :
    -3 ≤ runPoint m 2 t 1 ∧ runPoint m 2 t 1 ≤ -1 := by
  have hy := congrFun (runPoint_two_l_strand m t hx) 1
  simp [strand, strandSign] at hy
  constructor <;> linarith [Real.neg_one_le_cos (fullPhase m (3 * width m + 9 - t)),
    Real.cos_le_one (fullPhase m (3 * width m + 9 - t))]
/-- Equality of literal projections is exactly equality of the two actual
coordinate values. -/
theorem projection_eq_iff (p q : Space) :
    PlanarLift.projection p = PlanarLift.projection q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    ext a
    fin_cases a
    · exact h0
    · exact h1

/-- In the actual zero-height plane, projected equality is spatial equality. -/
theorem space_eq_of_projection_eq {p q : Space} (hp : p 2 = 0) (hq : q 2 = 0)
    (heq : PlanarLift.projection p = PlanarLift.projection q) : p = q := by
  ext a
  fin_cases a
  · exact congrFun heq 0
  · exact congrFun heq 1
  · exact hp.trans hq.symm

theorem runAffine_height_zero (m : ℕ) (r : Fin 9) (t : ℝ) : runAffine m r t 2 = 0 := by
  fin_cases r <;> simp [runAffine]

/-- Even a projected equality on one actual run determines its global clock. -/
theorem projected_run_self_equal_clock (m : ℕ) (r : Fin 9) (t u : ℝ)
    (heq : PlanarLift.projection (runPoint m r t) = PlanarLift.projection (runPoint m r u)) :
    t = u := by
  have hc := congrFun heq (planarClockAxis r)
  rw [projection_clock, projection_clock, runPoint_clock_eq, runPoint_clock_eq] at hc
  exact mul_left_cancel₀ (runClockSlope_ne_zero r) (add_right_cancel hc)

/-- Actual projected corner equality retains the frozen genuine spatial
corner-clock uniqueness, because both actual corner heights are zero. -/
theorem projected_corner_equal_clock (m : ℕ) (i j : Fin 8) (t u : ℝ)
    (ht : t ∈ cornerInterval m i) (hu : u ∈ cornerInterval m j)
    (heq : PlanarLift.projection (cornerCurve m i t) = PlanarLift.projection (cornerCurve m j u)) :
    t = u :=
  corner_corner_equal_clock m i j t u ht hu
    (space_eq_of_projection_eq (cornerCurve_height_zero m i t) (cornerCurve_height_zero m j u) heq)

/-- A run whose projection meets a genuine corner has no twist correction:
the corner axial coordinate lies outside both actual box supports. -/
theorem projected_run_corner_equal_clock (m : ℕ) (r : Fin 9) (i : Fin 8) (t u : ℝ)
    (ht : t ∈ runInterval m r) (hu : u ∈ cornerInterval m i)
    (heq : PlanarLift.projection (runPoint m r t) = PlanarLift.projection (cornerCurve m i u)) :
    t = u := by
  have hc := cornerCube_axial_outside m i (cornerCurve m i u)
    (cornerCurve_mem_cornerCube m i u hu)
  have hx := congrFun heq 0
  change runPoint m r t 0 = cornerCurve m i u 0 at hx
  have ha := runPoint_eq_affine_of_axial_outside m r t (by simpa only [hx] using hc)
  have hz : runPoint m r t 2 = 0 := by rw [ha]; exact runAffine_height_zero m r t
  exact run_corner_equal_clock m r i t u ht hu
    (space_eq_of_projection_eq hz (cornerCurve_height_zero m i u) heq)

/-- Actual strand projection recovers the literal planar strand formula. -/
theorem projection_strand (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) :
    PlanarLift.projection (strand φ i s) = planarStrand φ i s := by
  ext a
  fin_cases a <;> rfl

/-- Actual projected K crossings have equal strand parameters and a true
fullPhase cosine zero; no other collision of these two horizontal runs exists. -/
theorem projected_zero_two (m : ℕ) (t u : ℝ)
    (heq : PlanarLift.projection (runPoint m 0 t) = PlanarLift.projection (runPoint m 2 u)) :
    Real.cos (fullPhase m (t - 1)) = 0 ∧ t + u = 4 * width m + 14 := by
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  change runPoint m 0 t 0 = runPoint m 2 u 0 at hx
  change runPoint m 0 t 1 = runPoint m 2 u 1 at hy
  by_cases hg : runPoint m 2 u 0 ≤ width m + 2
  · have hh := heq
    rw [runPoint_zero_strand, runPoint_two_k_strand m u hg,
      map_add, map_add, projection_strand, projection_strand] at hh
    have hc := (planarStrand_crossing_iff (fullPhase m) (0 : Fin 2) 1 (by decide)
      (t - 1) (4 * width m + 13 - u)).mp (add_left_cancel hh)
    exact ⟨hc.2, by linarith [hc.1]⟩
  · have hg' : width m + 2 < runPoint m 0 t 0 := by rw [hx]; exact lt_of_not_ge hg
    have hstraight := projected_run_zero_right_collar m t hg'
    have hy0 : runPoint m 0 t 1 = 1 := by rw [hstraight]; simp [runAffine]
    have hy2 := (projected_middle_l_ybounds m u (lt_of_not_ge hg)).2
    linarith

/-- Actual projected L crossings likewise have equal actual strand parameters
and a proved fullPhase cosine zero. -/
theorem projected_two_four (m : ℕ) (t u : ℝ)
    (heq : PlanarLift.projection (runPoint m 2 t) = PlanarLift.projection (runPoint m 4 u)) :
    Real.cos (fullPhase m (3 * width m + 9 - t)) = 0 ∧ t + u = 8 * width m + 34 := by
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  change runPoint m 2 t 0 = runPoint m 4 u 0 at hx
  change runPoint m 2 t 1 = runPoint m 4 u 1 at hy
  by_cases hg : runPoint m 2 t 0 ≤ width m + 2
  · have hg' : runPoint m 4 u 0 ≤ width m + 2 := by rw [← hx]; exact hg
    have hstraight := projected_run_four_left_collar m u hg'
    have hy4 : runPoint m 4 u 1 = -3 := by rw [hstraight]; simp [runAffine]
    have hy2 := (projected_middle_k_ybounds m t hg).1
    linarith
  · have hh := heq
    rw [runPoint_two_l_strand m t (lt_of_not_ge hg), runPoint_four_strand,
      map_add, map_add, projection_strand, projection_strand] at hh
    have hc := (planarStrand_crossing_iff (fullPhase m) (0 : Fin 2) 1 (by decide)
      (3 * width m + 9 - t) (u - 5 * width m - 25)).mp (add_left_cancel hh)
    exact ⟨hc.2, by linarith [hc.1]⟩

/-- The projected outer K/L horizontal runs are separated by actual y gaps. -/
theorem projected_zero_ne_four (m : ℕ) (t u : ℝ) :
    PlanarLift.projection (runPoint m 0 t) ≠ PlanarLift.projection (runPoint m 4 u) := by
  intro heq
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  change runPoint m 0 t 0 = runPoint m 4 u 0 at hx
  change runPoint m 0 t 1 = runPoint m 4 u 1 at hy
  by_cases hg : runPoint m 0 t 0 ≤ width m + 2
  · have hg' : runPoint m 4 u 0 ≤ width m + 2 := by rw [← hx]; exact hg
    have hs := projected_run_four_left_collar m u hg'
    have hy4 : runPoint m 4 u 1 = -3 := by rw [hs]; simp [runAffine]
    have hy0 := (runPoint_zero_ybounds m t).1
    linarith
  · have hs := projected_run_zero_right_collar m t (lt_of_not_ge hg)
    have hy0 : runPoint m 0 t 1 = 1 := by rw [hs]; simp [runAffine]
    have hy4 := (runPoint_four_ybounds m u).2
    linarith

private theorem projected_two_ne_eight (m : ℕ) (t u : ℝ) (hu : u ∈ Ico 0 (period m)) :
    PlanarLift.projection (runPoint m 2 t) ≠ PlanarLift.projection (runPoint m 8 u) := by
  intro heq
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  change runPoint m 2 t 0 = runPoint m 8 u 0 at hx
  change runPoint m 2 t 1 = runPoint m 8 u 1 at hy
  have hleft : runPoint m 2 t 0 ≤ 0 := by
    rw [hx, runPoint_axial]
    simp [runAffine]
    linarith [hu.2]
  rw [runPoint_eq_affine_of_axial_outside m 2 t (Or.inl hleft)] at hy
  simp [runAffine, runPoint, runCorrection] at hy
  linarith

/-- The four literal orientations of genuine K/L projected crossing pairs.
Every listed condition is an actual fullPhase root and actual clock equality. -/
def RawCrossingPair (m : ℕ) (t u : ℝ) : Prop :=
  (Real.cos (fullPhase m (t - 1)) = 0 ∧ t + u = 4 * width m + 14) ∨
  (Real.cos (fullPhase m (u - 1)) = 0 ∧ t + u = 4 * width m + 14) ∨
  (Real.cos (fullPhase m (3 * width m + 9 - t)) = 0 ∧ t + u = 8 * width m + 34) ∨
  (Real.cos (fullPhase m (3 * width m + 9 - u)) = 0 ∧ t + u = 8 * width m + 34)

/-- All actual projected run collisions are either one clock or a genuine
opposite-strand K/L crossing, proved by the complete literal corridor cases. -/
theorem projected_run_equal_classify (m : ℕ) (r s : Fin 9) (t u : ℝ)
    (ht : t ∈ runInterval m r) (hu : u ∈ runInterval m s)
    (htS : t ∈ Ico 0 (period m)) (huS : u ∈ Ico 0 (period m))
    (heq : PlanarLift.projection (runPoint m r t) = PlanarLift.projection (runPoint m s u)) :
    t = u ∨ RawCrossingPair m t u := by
  by_cases hrs : r = s
  · subst s
    exact Or.inl (projected_run_self_equal_clock m r t u heq)
  · have hx := congrFun heq 0
    have hy := congrFun heq 1
    change runPoint m r t 0 = runPoint m s u 0 at hx
    change runPoint m r t 1 = runPoint m s u 1 at hy
    rw [runPoint_axial, runPoint_axial] at hx
    have hyt := runPoint_ybounds m r t
    have hyu := runPoint_ybounds m s u
    have hA := width_ge_two m
    fin_cases r <;> fin_cases s
    all_goals first
      | exact False.elim (hrs rfl)
      | exact Or.inr (Or.inl (projected_zero_two m t u heq))
      | (have hp := projected_zero_two m u t heq.symm
         exact Or.inr (Or.inr (Or.inl ⟨hp.1, by linarith [hp.2]⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (projected_two_four m t u heq))))
      | (have hp := projected_two_four m u t heq.symm
         exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp.1, by linarith [hp.2]⟩))))
      | exact False.elim (projected_zero_ne_four m t u heq)
      | exact False.elim (projected_zero_ne_four m u t heq.symm)
      | exact False.elim (projected_two_ne_eight m t u huS heq)
      | exact False.elim (projected_two_ne_eight m u t htS heq.symm)
      | (exfalso
         norm_num [runAffine, period] at hx <;>
           norm_num [runAffine] at hy <;>
           norm_num at hyt <;>
           norm_num at hyu <;>
           norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius, period] at ht <;>
           norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius, period] at hu <;>
           norm_num [period] at htS <;>
           norm_num [period] at huS <;>
           linarith)

/-- The global actual raw xy projection has no extra double pairs anywhere in
the fundamental source interval. Every nontrivial collision is in a true box. -/
theorem rawProjected_equal_classify (m : ℕ) (t u : ℝ)
    (ht : t ∈ Ico 0 (period m)) (hu : u ∈ Ico 0 (period m))
    (heq : rawProjected m t = rawProjected m u) : t = u ∨ RawCrossingPair m t u := by
  change PlanarLift.projection (rawCurve m t) = PlanarLift.projection (rawCurve m u) at heq
  rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rcases source_interval_cover m u hu with ⟨s, hs⟩ | ⟨j, hj⟩
    · rw [DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r t hr,
        DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m s u hs] at heq
      exact projected_run_equal_classify m r s t u hr hs ht hu heq
    · rw [DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r t hr,
        DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m j u hj] at heq
      exact Or.inl (projected_run_corner_equal_clock m r j t u hr hj heq)
  · rcases source_interval_cover m u hu with ⟨s, hs⟩ | ⟨j, hj⟩
    · rw [DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i t hi,
        DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m s u hs] at heq
      exact Or.inl (projected_run_corner_equal_clock m s i u t hs hi heq.symm).symm
    · rw [DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i t hi,
        DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m j u hj] at heq
      exact Or.inl (projected_corner_equal_clock m i j t u hi hj heq)
/-- Exact translated planar strand evaluation on each actual box source. -/
theorem rawProjected_box_source (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    rawProjected m t = PlanarLift.projection (boxTranslation m b) +
      planarStrand (fullPhase m) (boxLabel b) (boxParameter m b t) := by
  change PlanarLift.projection (rawCurve m t) = _
  rw [rawCurve_box_source m b t ht, map_add, projection_strand]

/-- Every literal K cosine root and partner clock is an actual raw collision. -/
theorem rawProjected_k_pair (m : ℕ) (t u : ℝ)
    (hz : Real.cos (fullPhase m (t - 1)) = 0)
    (hsum : t + u = 4 * width m + 14) : rawProjected m t = rawProjected m u := by
  have hs := TwistCrossings.fullPhase_cos_root_bounds m (t - 1) hz
  have ht : t ∈ Icc (boxStart m 0) (boxStart m 0 + width m) := by
    norm_num [boxStart]
    dsimp [width] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  have hu : u ∈ Icc (boxStart m 2) (boxStart m 2 + width m) := by
    norm_num [boxStart]
    dsimp [width] at hs hsum ⊢
    constructor <;> linarith [hs.1, hs.2]
  have hp0 : boxParameter m 0 t = t - 1 := by
    simp [boxParameter, boxOrientation, boxStart, boxPhaseStart]
    ring
  have hp2 : boxParameter m 2 u = 4 * width m + 13 - u := by
    simp [boxParameter, boxOrientation, boxStart, boxPhaseStart]
    ring
  rw [rawProjected_box_source m 0 t ht, rawProjected_box_source m 2 u hu, hp0, hp2]
  change PlanarLift.projection (![1, 0, 0] : Space) + planarStrand (fullPhase m) 0 (t - 1) =
    PlanarLift.projection (![1, 0, 0] : Space) + planarStrand (fullPhase m) 1 (4 * width m + 13 - u)
  apply congrArg (fun p : Plane => PlanarLift.projection (![1, 0, 0] : Space) + p)
  exact (planarStrand_crossing_iff (fullPhase m) (0 : Fin 2) 1 (by decide)
    (t - 1) (4 * width m + 13 - u)).mpr ⟨by linarith, hz⟩

/-- Every literal L cosine root and partner clock is an actual raw collision. -/
theorem rawProjected_l_pair (m : ℕ) (t u : ℝ)
    (hz : Real.cos (fullPhase m (3 * width m + 9 - t)) = 0)
    (hsum : t + u = 8 * width m + 34) : rawProjected m t = rawProjected m u := by
  have hs := TwistCrossings.fullPhase_cos_root_bounds m (3 * width m + 9 - t) hz
  have ht : t ∈ Icc (boxStart m 1) (boxStart m 1 + width m) := by
    norm_num [boxStart]
    dsimp [width] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  have hu : u ∈ Icc (boxStart m 3) (boxStart m 3 + width m) := by
    norm_num [boxStart]
    dsimp [width] at hs hsum ⊢
    constructor <;> linarith [hs.1, hs.2]
  have hp1 : boxParameter m 1 t = 3 * width m + 9 - t := by
    simp [boxParameter, boxOrientation, boxStart, boxPhaseStart]
    ring
  have hp3 : boxParameter m 3 u = u - 5 * width m - 25 := by
    simp [boxParameter, boxOrientation, boxStart, boxPhaseStart]
    ring
  rw [rawProjected_box_source m 1 t ht, rawProjected_box_source m 3 u hu, hp1, hp3]
  change PlanarLift.projection (![width m + 5, -2, 0] : Space) +
      planarStrand (fullPhase m) 0 (3 * width m + 9 - t) =
    PlanarLift.projection (![width m + 5, -2, 0] : Space) +
      planarStrand (fullPhase m) 1 (u - 5 * width m - 25)
  apply congrArg (fun p : Plane => PlanarLift.projection (![width m + 5, -2, 0] : Space) + p)
  exact (planarStrand_crossing_iff (fullPhase m) (0 : Fin 2) 1 (by decide)
    (3 * width m + 9 - t) (u - 5 * width m - 25)).mpr ⟨by linarith, hz⟩

/-- The four literal opposite-strand formulas all give actual equal projections. -/
theorem rawProjected_equal_of_crossingPair (m : ℕ) (t u : ℝ)
    (h : RawCrossingPair m t u) : rawProjected m t = rawProjected m u := by
  rcases h with h | h | h | h
  · exact rawProjected_k_pair m t u h.1 h.2
  · exact (rawProjected_k_pair m u t h.1 (by linarith [h.2])).symm
  · exact rawProjected_l_pair m t u h.1 h.2
  · exact (rawProjected_l_pair m u t h.1 (by linarith [h.2])).symm

/-- Complete global xy-collision classification on the fundamental actual clock. -/
theorem rawProjected_equal_iff (m : ℕ) (t u : ℝ)
    (ht : t ∈ Ico 0 (period m)) (hu : u ∈ Ico 0 (period m)) :
    rawProjected m t = rawProjected m u ↔ t = u ∨ RawCrossingPair m t u := by
  constructor
  · exact rawProjected_equal_classify m t u ht hu
  · rintro (h | h)
    · rw [h]
    · exact rawProjected_equal_of_crossingPair m t u h
/-- The two sources of every actual crossing are in their disjoint literal
upper/lower K or upper/lower L source-clock ranges. -/
theorem rawCrossingPair_clock_ranges (m : ℕ) (t u : ℝ)
    (h : RawCrossingPair m t u) :
    (1 < t ∧ t < width m - 1 ∧ t + u = 4 * width m + 14) ∨
    (3 * width m + 15 < t ∧ t < 4 * width m + 13 ∧ t + u = 4 * width m + 14) ∨
    (2 * width m + 11 < t ∧ t < 3 * width m + 9 ∧ t + u = 8 * width m + 34) ∨
    (5 * width m + 25 < t ∧ t < 6 * width m + 23 ∧ t + u = 8 * width m + 34) := by
  have hwidth : width m = 2 * (m : ℝ) + 2 := rfl
  rcases h with h | h | h | h
  · have hs := TwistCrossings.fullPhase_cos_root_bounds m (t - 1) h.1
    exact Or.inl ⟨by linarith [hs.1], by linarith [hs.2], h.2⟩
  · have hs := TwistCrossings.fullPhase_cos_root_bounds m (u - 1) h.1
    exact Or.inr (Or.inl ⟨by linarith [hs.2, h.2], by linarith [hs.1, h.2], h.2⟩)
  · have hs := TwistCrossings.fullPhase_cos_root_bounds m (3 * width m + 9 - t) h.1
    exact Or.inr (Or.inr (Or.inl ⟨by linarith [hs.2], by linarith [hs.1], h.2⟩))
  · have hs := TwistCrossings.fullPhase_cos_root_bounds m (3 * width m + 9 - u) h.1
    exact Or.inr (Or.inr (Or.inr ⟨by linarith [hs.1, h.2], by linarith [hs.2, h.2], h.2⟩))

/-- The literal four-formula crossing relation is symmetric. -/
theorem rawCrossingPair_symm (m : ℕ) (t u : ℝ)
    (h : RawCrossingPair m t u) : RawCrossingPair m u t := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl ⟨h.1, by linarith [h.2]⟩)
  · exact Or.inl ⟨h.1, by linarith [h.2]⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, by linarith [h.2]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, by linarith [h.2]⟩))

/-- A true opposite-strand pair consists of two different actual source clocks. -/
theorem rawCrossingPair_ne (m : ℕ) (t u : ℝ)
    (h : RawCrossingPair m t u) : t ≠ u := by
  intro heq
  subst u
  have hA := width_ge_two m
  rcases rawCrossingPair_clock_ranges m t t h with h | h | h | h
  all_goals rcases h with ⟨hl, hh, hsum⟩
  all_goals linarith

/-- Actual source-clock corridor separation proves that a nontrivial projected
collision has a unique partner; a third branch is impossible. -/
theorem rawCrossingPair_partner_unique (m : ℕ) (t u v : ℝ)
    (hu : RawCrossingPair m t u) (hv : RawCrossingPair m t v) : u = v := by
  have hA := width_ge_two m
  have hut := rawCrossingPair_clock_ranges m t u hu
  have hvt := rawCrossingPair_clock_ranges m t v hv
  rcases hut with hut | hut | hut | hut <;>
    rcases hvt with hvt | hvt | hvt | hvt
  all_goals rcases hut with ⟨hul, huh, husum⟩
  all_goals rcases hvt with ⟨hvl, hvh, hvsum⟩
  all_goals linarith

/-- Complete global double-pair equivalence, including actual source distinctness. -/
theorem rawProjected_double_iff (m : ℕ) (t u : ℝ)
    (ht : t ∈ Ico 0 (period m)) (hu : u ∈ Ico 0 (period m)) :
    (t ≠ u ∧ rawProjected m t = rawProjected m u) ↔ RawCrossingPair m t u := by
  constructor
  · rintro ⟨hne, heq⟩
    exact (rawProjected_equal_classify m t u ht hu heq).resolve_left hne
  · intro h
    exact ⟨rawCrossingPair_ne m t u h, rawProjected_equal_of_crossingPair m t u h⟩

/-- Every fiber of the actual raw projection on one complete source clock has
at most two points. This follows from proved literal partner uniqueness. -/
theorem rawProjected_no_triple (m : ℕ) (t u v : ℝ)
    (ht : t ∈ Ico 0 (period m)) (hu : u ∈ Ico 0 (period m))
    (hv : v ∈ Ico 0 (period m))
    (heqtu : rawProjected m t = rawProjected m u)
    (heqtv : rawProjected m t = rawProjected m v) : t = u ∨ t = v ∨ u = v := by
  rcases rawProjected_equal_classify m t u ht hu heqtu with h | h
  · exact Or.inl h
  · rcases rawProjected_equal_classify m t v ht hv heqtv with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (rawCrossingPair_partner_unique m t u v h h'))
end KnotHolonomy.Family.DoubleTwistProjection

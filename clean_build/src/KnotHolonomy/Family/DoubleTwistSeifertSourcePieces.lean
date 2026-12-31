import KnotHolonomy.Geometry.OrientedSmoothingClockOrder
import KnotHolonomy.Family.DoubleTwistCrossingNeighborhood

/-!
# Literal trimmed old arcs and cap portals of the actual diagram

Actual clock cuts leave positive old source intervals, including the source
wrap. Literal cap endpoints agree with those actual source clocks. Actual
inner caps are separated from the entire original diagram by the proved
physical-box source exhaustion. No global smoothed Circle, disk or surface
is supplied or asserted.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Family.DoubleTwistSeifertSourcePieces
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistProjection DoubleTwistProjectionRegular
open DoubleTwistSeifertPermutation DoubleTwistCrossingNeighborhood
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- The integer part of the literal four crossing clocks. -/
def clockInteger (m : ℕ) (d : CrossingDart m) : ℤ :=
  (![d.1.2.val + 1, 6 * (m : ℤ) + 14 - d.1.2.val,
    8 * (m : ℤ) + 20 - d.1.2.val, 10 * (m : ℤ) + 35 + d.1.2.val] : Fin 4 → ℤ)
      (physicalBoxTraversal d.1.1 d.2)

theorem dartClock_eq_integer_half (m : ℕ) (d : CrossingDart m) :
    dartClock m d = (clockInteger m d : ℝ) + 1 / 2 := by
  rcases d with ⟨⟨p, k⟩, i⟩
  fin_cases p <;> fin_cases i <;>
    norm_num [dartClock, sourceClock, traversalClock, physicalBoxTraversal,
      rootParameter, width, clockInteger, Nat.cast_add, Nat.cast_mul] <;> ring

/-- Distinct ordered actual roots have a full unit of source-clock separation. -/
theorem ordered_root_gap (m : ℕ) (d e : CrossingDart m)
    (h : dartClock m d < dartClock m e) : dartClock m d + 1 ≤ dartClock m e := by
  have hi : clockInteger m d < clockInteger m e := by
    exact_mod_cast (show (clockInteger m d : ℝ) < (clockInteger m e : ℝ) by
      rw [dartClock_eq_integer_half, dartClock_eq_integer_half] at h
      linarith)
  have hi' : clockInteger m d + 1 ≤ clockInteger m e := by omega
  have hr : (clockInteger m d : ℝ) + 1 ≤ (clockInteger m e : ℝ) := by exact_mod_cast hi'
  rw [dartClock_eq_integer_half, dartClock_eq_integer_half]
  linarith

/-- Quantitative source margins, verified from all four actual traversal formulas. -/
theorem dartClock_margins (m : ℕ) (d : CrossingDart m) :
    1 < dartClock m d ∧ dartClock m d < period m - 1 := by
  rcases d with ⟨⟨p, k⟩, i⟩
  have hk : (k.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast k.isLt
  have hk0 := Nat.cast_nonneg (α := ℝ) k.val
  fin_cases p <;> fin_cases i <;>
    norm_num [dartClock, sourceClock, traversalClock, physicalBoxTraversal,
      rootParameter, width, period] <;> constructor <;> linarith

/-- Literal period lift at the single actual source wrap. -/
def wrapOffset (m : ℕ) (d : CrossingDart m) : ℝ :=
  if dartClock m d < dartClock m (sourceSuccessor m d) then 0 else period m

def nextRootClock (m : ℕ) (d : CrossingDart m) : ℝ :=
  dartClock m (sourceSuccessor m d) + wrapOffset m d

/-- Actual successor separation, with the final-to-first gap included. -/
theorem nextRootClock_gap (m : ℕ) (d : CrossingDart m) :
    dartClock m d + 1 ≤ nextRootClock m d := by
  by_cases h : dartClock m d < dartClock m (sourceSuccessor m d)
  · simpa [nextRootClock, wrapOffset, h] using ordered_root_gap m d _ h
  · have hd := dartClock_margins m d
    have he := dartClock_margins m (sourceSuccessor m d)
    simp only [nextRootClock, wrapOffset, h, ite_false]
    linarith

/-- The old source interval starts at the actual outgoing branch portal. -/
def oldClockStart (m : ℕ) (d : CrossingDart m) : ℝ := afterClock m d.1 d.2

/-- It ends at the next actual incoming branch portal, with the actual wrap lift. -/
def oldClockEnd (m : ℕ) (d : CrossingDart m) : ℝ :=
  beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2 + wrapOffset m d

theorem oldClockStart_bounds (m : ℕ) (d : CrossingDart m) :
    oldClockStart m d ∈ Ioo (dartClock m d) (dartClock m d + 1 / 4) :=
  afterClock_bounds m d.1 d.2

theorem oldClockEnd_bounds (m : ℕ) (d : CrossingDart m) :
    oldClockEnd m d ∈ Ioo (nextRootClock m d - 1 / 4) (nextRootClock m d) := by
  have h := beforeClock_bounds m (sourceSuccessor m d).1 (sourceSuccessor m d).2
  change _ ∈ Ioo _ _
  dsimp [oldClockEnd, nextRootClock, dartClock]
  constructor <;> linarith [h.1, h.2]

/-- Every literal surviving old arc has more than half a source-clock unit. -/
theorem oldClock_length_lower (m : ℕ) (d : CrossingDart m) :
    1 / 2 < oldClockEnd m d - oldClockStart m d := by
  have hs := oldClockStart_bounds m d
  have he := oldClockEnd_bounds m d
  have hg := nextRootClock_gap m d
  linarith [hs.2, he.1]

theorem oldClock_start_lt_end (m : ℕ) (d : CrossingDart m) :
    oldClockStart m d < oldClockEnd m d := by linarith [oldClock_length_lower m d]

theorem oldClockStart_mem_Ioo (m : ℕ) (d : CrossingDart m) :
    oldClockStart m d ∈ Ioo 0 (period m) := by
  have h := oldClockStart_bounds m d
  have hm := dartClock_margins m d
  constructor <;> linarith [h.1, h.2, hm.1, hm.2]

theorem beforeClock_mem_Ioo (m : ℕ) (d : CrossingDart m) :
    beforeClock m d.1 d.2 ∈ Ioo 0 (period m) := by
  have h := beforeClock_bounds m d.1 d.2
  have hm := dartClock_margins m d
  change 1 < sourceClock m d.1 d.2 ∧ sourceClock m d.1 d.2 < period m - 1 at hm
  constructor <;> linarith [h.1, h.2, hm.1, hm.2]

/-- The surviving old arc never winds a whole source period. -/
theorem oldClock_length_upper (m : ℕ) (d : CrossingDart m) :
    oldClockEnd m d - oldClockStart m d < period m := by
  have hs := oldClockStart_bounds m d
  have hb := beforeClock_bounds m (sourceSuccessor m d).1 (sourceSuccessor m d).2
  have hstart := oldClockStart_mem_Ioo m d
  have hend := beforeClock_mem_Ioo m (sourceSuccessor m d)
  by_cases h : dartClock m d < dartClock m (sourceSuccessor m d)
  · simp only [oldClockEnd, wrapOffset, h, ite_true, add_zero]
    linarith [hstart.1, hend.2]
  · have hle := le_of_not_gt h
    simp only [oldClockEnd, wrapOffset, h, ite_false]
    change dartClock m (sourceSuccessor m d) - 1 / 4 <
      beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2 ∧
      beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2 <
      dartClock m (sourceSuccessor m d) at hb
    linarith [hs.1, hb.2]

/-- Literal positive affine source clock on the closed unit parameter interval. -/
def oldClock (m : ℕ) (d : CrossingDart m) (t : ℝ) : ℝ :=
  oldClockStart m d + (oldClockEnd m d - oldClockStart m d) * t

@[simp] theorem oldClock_zero (m : ℕ) (d : CrossingDart m) :
    oldClock m d 0 = oldClockStart m d := by simp [oldClock]

@[simp] theorem oldClock_one (m : ℕ) (d : CrossingDart m) :
    oldClock m d 1 = oldClockEnd m d := by simp [oldClock]

theorem oldClock_smooth (m : ℕ) (d : CrossingDart m) : ContDiff ℝ ∞ (oldClock m d) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem oldClock_hasDerivAt (m : ℕ) (d : CrossingDart m) (t : ℝ) :
    HasDerivAt (oldClock m d) (oldClockEnd m d - oldClockStart m d) t := by
  simpa only [oldClock, id_eq, mul_one] using! ((hasDerivAt_id t).const_mul (oldClockEnd m d - oldClockStart m d)).const_add (oldClockStart m d)

theorem oldClock_strictMono (m : ℕ) (d : CrossingDart m) : StrictMono (oldClock m d) := by
  intro t u htu
  unfold oldClock
  simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left htu (sub_pos.mpr (oldClock_start_lt_end m d))) (oldClockStart m d)

theorem oldClock_mem_interval (m : ℕ) (d : CrossingDart m) (t : ℝ) (ht : t ∈ Icc 0 1) :
    oldClock m d t ∈ Icc (oldClockStart m d) (oldClockEnd m d) := by
  have hmono := (oldClock_strictMono m d).monotone
  exact ⟨by simpa using hmono ht.1, by simpa using hmono ht.2⟩

/-- The actual diagram evaluated at its literal real clock, globally. -/
def clockCurve (m : ℕ) (t : ℝ) : Plane :=
  projectedCurve m (Circle.exp (2 * Real.pi / period m * t))

theorem clockCurve_eq_periodize (m : ℕ) : clockCurve m =
    PeriodicCircleCurve.periodize (period_pos m) (rawProjected m) := by
  funext t
  rw [clockCurve, projectedCurve_eq_descend, PeriodicCircleCurve.descend_scaled_exp]

theorem clockCurve_smooth (m : ℕ) : ContDiff ℝ ∞ (clockCurve m) := by
  rw [clockCurve_eq_periodize]
  exact PeriodicCircleCurve.periodize_contDiff (period_pos m) (rawProjected_smooth m)
    radius_pos (rawProjected_seam m)

theorem clockCurve_deriv_ne_zero (m : ℕ) (t : ℝ) : deriv (clockCurve m) t ≠ 0 := by
  rw [clockCurve_eq_periodize, PeriodicCircleCurve.periodize_deriv (period_pos m)
    (rawProjected_smooth m) radius_pos (rawProjected_seam m)]
  have ht := toIcoMod_mem_Ico (period_pos m) 0 t
  exact rawProjected_deriv_ne_zero m _ ⟨ht.1, by simpa only [zero_add] using ht.2.le⟩

/-- A literal surviving projected old-curve piece, not an abstract edge. -/
def oldArc (m : ℕ) (d : CrossingDart m) : ℝ → Plane := clockCurve m ∘ oldClock m d

theorem oldArc_smooth (m : ℕ) (d : CrossingDart m) : ContDiff ℝ ∞ (oldArc m d) :=
  (clockCurve_smooth m).comp (oldClock_smooth m d)

theorem oldArc_hasDerivAt (m : ℕ) (d : CrossingDart m) (t : ℝ) :
    HasDerivAt (oldArc m d)
      ((oldClockEnd m d - oldClockStart m d) • deriv (clockCurve m) (oldClock m d t)) t :=
  ((clockCurve_smooth m).differentiable (by simp) (oldClock m d t)).hasDerivAt.scomp t
    (oldClock_hasDerivAt m d t)

theorem oldArc_deriv_ne_zero (m : ℕ) (d : CrossingDart m) (t : ℝ) :
    deriv (oldArc m d) t ≠ 0 := by
  rw [(oldArc_hasDerivAt m d t).deriv]
  exact smul_ne_zero (sub_pos.mpr (oldClock_start_lt_end m d)).ne'
    (clockCurve_deriv_ne_zero m _)

/-- Literal cap selected by the actual incoming branch, with its proved orientation. -/
def capArc (m : ℕ) (d : CrossingDart m) : ℝ → Plane :=
  orientedActualCap m d.1 (capForIncoming m d.1 d.2)

theorem capArc_smooth (m : ℕ) (d : CrossingDart m) : ContDiff ℝ ∞ (capArc m d) :=
  orientedActualCap_smooth m d.1 _

theorem capArc_isSmoothEmbedding (m : ℕ) (d : CrossingDart m) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (capArc m d) :=
  orientedActualCap_isSmoothEmbedding m d.1 _

/-- Equality on the full open original cap collar. -/
theorem capArc_clock_collar (m : ℕ) (d : CrossingDart m) (t : ℝ)
    (hinner : targetRadius m d.1.2 ≤ |capSourceDirection m d.1 * t|)
    (houter : |capSourceDirection m d.1 * t| < 2 * targetRadius m d.1.2) :
    capArc m d t = clockCurve m (incomingPortalClock m d.1 d.2 t) := by
  have h := orientedActualCap_diagram_collar m d.1 (capForIncoming m d.1 d.2) t houter hinner
  simpa only [capArc, DoubleTwistDiagram.actualDiagram_curve, clockCurve,
    incomingPortalClock, directedPortalClock, seamSourcePoint_portalClock] using h.symm

theorem capArc_left_endpoint (m : ℕ) (d : CrossingDart m) :
    capArc m d (-portalTime m d.1) = clockCurve m (beforeClock m d.1 d.2) :=
  capArc_clock_collar m d _ (neg_portalTime_collar m d.1) (neg_portalTime_window m d.1)

theorem capArc_right_endpoint (m : ℕ) (d : CrossingDart m) :
    capArc m d (portalTime m d.1) = clockCurve m (afterClock m d.1 (Fin.rev d.2)) := by
  simpa [afterClock] using
    capArc_clock_collar m d _ (portalTime_collar m d.1) (portalTime_window m d.1)

/-- Strict cap displacement from both old crossing rays in the support interior. -/
theorem capGap_inner_gt_abs (r a y : ℝ) (hr : 0 < r) (ha : 0 < a)
    (hy : |y| < r) : |y| < capGap r a y := by
  have hs : y ^ 2 < r ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg y) hr.le).mpr hy
  have hi : 0 < 1 - (y / r) ^ 2 := by
    rw [div_pow]
    have hd : y ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr hs
    linarith
  have hb : 0 < capBump r y := Real.smoothTransition.pos_of_pos hi
  have hp := mul_pos (sq_pos_of_pos ha) hb
  have hg := capGap_sq r a ha y
  have hpos := capGap_pos r a ha y
  unfold capRadicand at hg
  nlinarith [sq_abs y]

/-- Actual inner caps meet no point of the entire original closed projection.
The source exhaustion is the independently proved seventeen-piece classification. -/
theorem actualCap_inner_ne_original (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < targetRadius m q.2) (z : Circle) : actualCap m q i y ≠ projectedCurve m z := by
  intro heq
  have hw : |y| < 2 * targetRadius m q.2 := by linarith [targetRadius_pos m q.2]
  have hr := actualCap_mem_crossingRectangle m q i y hw
  rw [heq] at hr
  obtain ⟨j, _, _, _, hstrand⟩ := projectedCurve_quarterRectangle_source m q z hr.1 hr.2
  have hv := congrArg PlanarLift.projection hstrand
  change projectedCurve m z = PlanarLift.projection
    (physicalTranslation m q.1 + strand (fullPhase m) j
      (projectedCurve m z 0 - physicalTranslation m q.1 0)) at hv
  have hc := actualCap_cosine m q i y hw
  have h1 := congrFun hv 1
  rw [← heq] at h1
  change physicalTranslation m q.1 1 + y = physicalTranslation m q.1 1 +
    strandSign j * cosineCoordinate m (actualCap m q i y 0 - physicalTranslation m q.1 0) at h1
  rw [hc] at h1
  have hyarg : y = strandSign j * actualCapArgument m q i y := by linarith
  have habs : |y| = capGap (targetRadius m q.2) (targetRadius m q.2 / 2) y := by
    calc |y| = |strandSign j * actualCapArgument m q i y| := congrArg abs hyarg
         _ = _ := by
           rw [abs_mul]
           have hj : |strandSign j| = 1 := by fin_cases j <;> norm_num [strandSign]
           rw [hj, one_mul, actualCapArgument_abs]
  have hg := capGap_inner_gt_abs (targetRadius m q.2) (targetRadius m q.2 / 2) y
    (targetRadius_pos m q.2) (by linarith [targetRadius_pos m q.2]) hy
  linarith


/-- Every auxiliary clock lift is the same actual closed diagram after one period. -/
theorem clockCurve_periodic (m : ℕ) : Function.Periodic (clockCurve m) (period m) := by
  intro t
  unfold clockCurve
  exact congrArg (projectedCurve m) (AddCircle.scaled_exp_map_periodic (T := period m) t)

theorem clockCurve_add_wrapOffset (m : ℕ) (d : CrossingDart m) (t : ℝ) :
    clockCurve m (t + wrapOffset m d) = clockCurve m t := by
  by_cases h : dartClock m d < dartClock m (sourceSuccessor m d)
  · simp [wrapOffset, h]
  · simpa [wrapOffset, h] using clockCurve_periodic m t

@[simp] theorem oldArc_left_endpoint (m : ℕ) (d : CrossingDart m) :
    oldArc m d 0 = clockCurve m (afterClock m d.1 d.2) := by simp [oldArc, oldClockStart]

@[simp] theorem oldArc_right_endpoint (m : ℕ) (d : CrossingDart m) :
    oldArc m d 1 = clockCurve m
      (beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2) := by
  simp only [oldArc, Function.comp_apply, oldClock_one, oldClockEnd]
  exact clockCurve_add_wrapOffset m d _

/-- Literal endpoint gluing: the surviving old arc enters the selected next cap. -/
theorem oldArc_next_cap_match (m : ℕ) (d : CrossingDart m) :
    oldArc m d 1 = capArc m (sourceSuccessor m d) (-portalTime m (sourceSuccessor m d).1) := by
  rw [oldArc_right_endpoint, capArc_left_endpoint]

/-- Literal endpoint gluing at the actual reconnect successor. -/
theorem next_cap_seifert_arc_match (m : ℕ) (d : CrossingDart m) :
    capArc m (sourceSuccessor m d) (portalTime m (sourceSuccessor m d).1) =
      oldArc m (seifertSuccessor m d) 0 := by
  rw [capArc_right_endpoint, oldArc_left_endpoint]
  rfl

/-- A full open set of original collar parameters around both canonical cap ends. -/
def capCollar (m : ℕ) (q : CrossingIndex m) : Set ℝ :=
  {t | targetRadius m q.2 < |capSourceDirection m q * t| ∧
    |capSourceDirection m q * t| < 2 * targetRadius m q.2}

theorem capCollar_isOpen (m : ℕ) (q : CrossingIndex m) : IsOpen (capCollar m q) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_id).abs).inter
    (isOpen_lt (continuous_const.mul continuous_id).abs continuous_const)

theorem portalTime_mem_capCollar (m : ℕ) (q : CrossingIndex m) :
    portalTime m q ∈ capCollar m q := by
  change _ < _ ∧ _ < _
  rw [portalTime_scaled_abs]
  constructor <;> linarith [targetRadius_pos m q.2]

theorem neg_portalTime_mem_capCollar (m : ℕ) (q : CrossingIndex m) :
    -portalTime m q ∈ capCollar m q := by
  simpa only [capCollar, Set.mem_ofPred_eq, mul_neg, abs_neg] using portalTime_mem_capCollar m q

/-- Literal equality on an open neighborhood, strong enough for a genuine smooth seam. -/
theorem capArc_eventually_clock_left (m : ℕ) (d : CrossingDart m) :
    capArc m d =ᶠ[𝓝 (-portalTime m d.1)]
      (fun t => clockCurve m (incomingPortalClock m d.1 d.2 t)) := by
  filter_upwards [(capCollar_isOpen m d.1).mem_nhds (neg_portalTime_mem_capCollar m d.1)] with t ht
  exact capArc_clock_collar m d t ht.1.le ht.2

theorem capArc_eventually_clock_right (m : ℕ) (d : CrossingDart m) :
    capArc m d =ᶠ[𝓝 (portalTime m d.1)]
      (fun t => clockCurve m (incomingPortalClock m d.1 d.2 t)) := by
  filter_upwards [(capCollar_isOpen m d.1).mem_nhds (portalTime_mem_capCollar m d.1)] with t ht
  exact capArc_clock_collar m d t ht.1.le ht.2

/-- Caps in their actual local windows avoid every actual crossing point. -/
theorem actualCap_avoids_all_crossingLocations (m : ℕ) (q r : CrossingIndex m) (i : Fin 2)
    (y : ℝ) (hy : |y| < 2 * targetRadius m q.2) : actualCap m q i y ≠ crossingLocation m r := by
  by_cases hqr : q = r
  · subst r
    exact actualCap_avoids_crossingLocation m q i y hy
  · intro h
    have hq := actualCap_mem_crossingRectangle m q i y hy
    have hr : crossingLocation m r ∈ crossingRectangle m r := by
      simp [crossingRectangle]
    rw [h] at hq
    exact Set.disjoint_left.mp (crossingRectangle_disjoint m q r hqr) hq hr

/-- Complete actual cap-versus-old classification. The only intersections are
its literal original collar points; the support interior is disjoint. -/
theorem actualCap_original_collision_iff (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) (z : Circle) :
    actualCap m q i y = projectedCurve m z ↔
      targetRadius m q.2 ≤ |y| ∧ z = seamSourcePoint m q i y := by
  constructor
  · intro heq
    have hout : targetRadius m q.2 ≤ |y| := by
      by_contra hn
      exact actualCap_inner_ne_original m q i y (lt_of_not_ge hn) z heq
    have hs : projectedCurve m (seamSourcePoint m q i y) = actualCap m q i y :=
      actualDiagram_cap_collar m q i y hy hout
    refine ⟨hout, ?_⟩
    by_contra hne
    obtain ⟨r, h | h⟩ := projectedCurve_double_classify m z (seamSourcePoint m q i y) hne
      (heq.symm.trans hs.symm)
    · have hc : projectedCurve m z = crossingLocation m r := by
        rw [h.1]
        exact planarCurve_sourcePoint m r 0
      exact actualCap_avoids_all_crossingLocations m q r i y hy (heq.trans hc)
    · have hc : projectedCurve m z = crossingLocation m r := by
        rw [h.1]
        exact planarCurve_sourcePoint m r 1
      exact actualCap_avoids_all_crossingLocations m q r i y hy (heq.trans hc)
  · rintro ⟨hout, rfl⟩
    exact (actualDiagram_cap_collar m q i y hy hout).symm

/-- The actual fundamental clock of a lifted old-arc parameter. -/
def reducedClock (m : ℕ) (t : ℝ) : ℝ := if t < period m then t else t - period m

theorem oldInterval_bounds (m : ℕ) (d : CrossingDart m) (t : ℝ)
    (ht : t ∈ Icc (oldClockStart m d) (oldClockEnd m d)) : 0 < t ∧ t < 2 * period m := by
  have hs := oldClockStart_mem_Ioo m d
  have he := beforeClock_mem_Ioo m (sourceSuccessor m d)
  have hp := period_pos m
  have hwrap : wrapOffset m d ≤ period m := by
    unfold wrapOffset
    split_ifs <;> linarith
  constructor
  · linarith [ht.1, hs.1]
  · have htt := ht.2
    change t ≤ beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2 + wrapOffset m d at htt
    linarith [htt, he.2]

theorem reducedClock_mem_Ico (m : ℕ) (d : CrossingDart m) (t : ℝ)
    (ht : t ∈ Icc (oldClockStart m d) (oldClockEnd m d)) : reducedClock m t ∈ Ico 0 (period m) := by
  have hb := oldInterval_bounds m d t ht
  by_cases h : t < period m
  · simp only [reducedClock, h, ite_true]
    exact ⟨hb.1.le, h⟩
  · simp only [reducedClock, h, ite_false]
    exact ⟨sub_nonneg.mpr (le_of_not_gt h), by linarith [hb.2]⟩

theorem clockExp_reducedClock (m : ℕ) (t : ℝ) :
    Circle.exp (2 * Real.pi / period m * reducedClock m t) =
      Circle.exp (2 * Real.pi / period m * t) := by
  by_cases h : t < period m
  · simp [reducedClock, h]
  · simpa [reducedClock, h] using (AddCircle.scaled_exp_map_periodic (T := period m)).sub_eq t

/-- The literal trimmed source interval contains none of the actual crossing roots. -/
theorem oldInterval_reducedClock_ne_root (m : ℕ) (d a : CrossingDart m) (t : ℝ)
    (ht : t ∈ Icc (oldClockStart m d) (oldClockEnd m d)) : reducedClock m t ≠ dartClock m a := by
  have hs := oldClockStart_bounds m d
  have hb := beforeClock_bounds m (sourceSuccessor m d).1 (sourceSuccessor m d).2
  change dartClock m (sourceSuccessor m d) - 1 / 4 <
    beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2 ∧
    beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2 <
    dartClock m (sourceSuccessor m d) at hb
  rcases sourceSuccessor_is_actual m d with h | h
  · have ho : wrapOffset m d = 0 := by simp [wrapOffset, h.1]
    have hend : t < dartClock m (sourceSuccessor m d) := by
      have htt := ht.2
      rw [oldClockEnd, ho, add_zero] at htt
      linarith [hb.2]
    have htS : t < period m := by linarith [(dartClock_margins m (sourceSuccessor m d)).2]
    simp only [reducedClock, htS, ite_true]
    intro heq
    have ha : dartClock m d < dartClock m a := by linarith [ht.1, hs.1]
    have he := h.2 a ha
    linarith
  · have ho : wrapOffset m d = period m := by simp [wrapOffset, not_lt.mpr h.1]
    by_cases htS : t < period m
    · simp only [reducedClock, htS, ite_true]
      intro heq
      have ha := h.2.1 a
      linarith [ht.1, hs.1]
    · simp only [reducedClock, htS, ite_false]
      intro heq
      have ha := h.2.2 a
      have htt := ht.2
      rw [oldClockEnd, ho] at htt
      linarith [hb.2]

theorem oldArc_source_ne_dart (m : ℕ) (d a : CrossingDart m) (t : ℝ) (ht : t ∈ Icc 0 1) :
    Circle.exp (2 * Real.pi / period m * oldClock m d t) ≠ dartPoint m a := by
  intro heq
  have hi := oldClock_mem_interval m d t ht
  have hred := reducedClock_mem_Ico m d _ hi
  have hr := clockExp_reducedClock m (oldClock m d t)
  have hc := scaled_exp_injOn_Ico m hred (sourceClock_mem_Ico m a.1 a.2) (hr.trans heq)
  exact oldInterval_reducedClock_ne_root m d a _ hi hc

/-- Circle exponential is injective on the literal trimmed lifted interval. -/
theorem clockExp_injOn_oldInterval (m : ℕ) (d : CrossingDart m) :
    InjOn (fun t : ℝ => Circle.exp (2 * Real.pi / period m * t))
      (Icc (oldClockStart m d) (oldClockEnd m d)) := by
  have hC : 0 < 2 * Real.pi / period m := div_pos (by positivity) (period_pos m)
  have hlength : (2 * Real.pi / period m * oldClockEnd m d) -
      (2 * Real.pi / period m * oldClockStart m d) < 2 * Real.pi := by
    have hh := mul_lt_mul_of_pos_left (oldClock_length_upper m d) hC
    have hCS : 2 * Real.pi / period m * period m = 2 * Real.pi := div_mul_cancel₀ _ (period_pos m).ne'
    nlinarith
  intro t ht u hu heq
  apply mul_left_cancel₀ hC.ne'
  apply Circle.exp_injOn_Icc hlength _ _ heq
  · exact ⟨mul_le_mul_of_nonneg_left ht.1 hC.le, mul_le_mul_of_nonneg_left ht.2 hC.le⟩
  · exact ⟨mul_le_mul_of_nonneg_left hu.1 hC.le, mul_le_mul_of_nonneg_left hu.2 hC.le⟩

/-- Each literal surviving projected old arc is injective on its closed interval. -/
theorem oldArc_injOn (m : ℕ) (d : CrossingDart m) : InjOn (oldArc m d) (Icc 0 1) := by
  intro t ht u hu heq
  have hsource : Circle.exp (2 * Real.pi / period m * oldClock m d t) =
      Circle.exp (2 * Real.pi / period m * oldClock m d u) := by
    by_contra hne
    obtain ⟨q, h | h⟩ := projectedCurve_double_classify m _ _ hne heq
    · exact oldArc_source_ne_dart m d (q, 0) t ht h.1
    · exact oldArc_source_ne_dart m d (q, 1) t ht h.1
  have hc := clockExp_injOn_oldInterval m d (oldClock_mem_interval m d t ht)
    (oldClock_mem_interval m d u hu) hsource
  exact (oldClock_strictMono m d).injective hc

/-- The actual root preceding a fundamental old-arc clock, including the wrap.
This is only an order predicate on the literal crossing clocks. -/
def SourcePredecessor (m : ℕ) (d : CrossingDart m) (r : ℝ) : Prop :=
  (dartClock m d < r ∧ ∀ a : CrossingDart m, dartClock m a < r → dartClock m a ≤ dartClock m d) ∨
    ((∀ a : CrossingDart m, r < dartClock m a) ∧
      ∀ a : CrossingDart m, dartClock m a ≤ dartClock m d)

theorem sourcePredecessor_unique (m : ℕ) (d e : CrossingDart m) (r : ℝ)
    (hd : SourcePredecessor m d r) (he : SourcePredecessor m e r) : d = e := by
  have hinj : dartClock m d ≤ dartClock m e → dartClock m e ≤ dartClock m d → d = e := by
    intro hde hed
    apply sourceRank_injective m
    exact le_antisymm ((sourceClock_le_iff_sourceRank_le m d e).mp hde)
      ((sourceClock_le_iff_sourceRank_le m e d).mp hed)
  rcases hd with hd | hd <;> rcases he with he | he
  · exact hinj (he.2 d hd.1) (hd.2 e he.1)
  · exact False.elim (not_lt_of_ge hd.1.le (he.1 d))
  · exact False.elim (not_lt_of_ge he.1.le (hd.1 e))
  · exact hinj (he.2 d) (hd.2 e)

/-- The actual trimmed old source interval has its indexed root as predecessor. -/
theorem oldInterval_sourcePredecessor (m : ℕ) (d : CrossingDart m) (t : ℝ)
    (ht : t ∈ Icc (oldClockStart m d) (oldClockEnd m d)) :
    SourcePredecessor m d (reducedClock m t) := by
  have hs := oldClockStart_bounds m d
  have hb := beforeClock_bounds m (sourceSuccessor m d).1 (sourceSuccessor m d).2
  change dartClock m (sourceSuccessor m d) - 1 / 4 <
    beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2 ∧
    beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2 <
    dartClock m (sourceSuccessor m d) at hb
  rcases sourceSuccessor_is_actual m d with h | h
  · have ho : wrapOffset m d = 0 := by simp [wrapOffset, h.1]
    have hend : t < dartClock m (sourceSuccessor m d) := by
      have htt := ht.2
      rw [oldClockEnd, ho, add_zero] at htt
      linarith [hb.2]
    have htS : t < period m := by linarith [(dartClock_margins m (sourceSuccessor m d)).2]
    simp only [reducedClock, htS, ite_true]
    left
    refine ⟨by linarith [ht.1, hs.1], ?_⟩
    intro a ha
    by_contra hn
    have hnext := h.2 a (lt_of_not_ge hn)
    linarith
  · have ho : wrapOffset m d = period m := by simp [wrapOffset, not_lt.mpr h.1]
    by_cases htS : t < period m
    · simp only [reducedClock, htS, ite_true]
      exact Or.inl ⟨by linarith [ht.1, hs.1], fun a _ => h.2.1 a⟩
    · simp only [reducedClock, htS, ite_false]
      right
      refine ⟨?_, h.2.1⟩
      intro a
      have ha := h.2.2 a
      have htt := ht.2
      rw [oldClockEnd, ho] at htt
      linarith [hb.2]

/-- All literal trimmed old source arcs are mutually disjoint, including the wrap. -/
theorem oldArc_sources_union_injOn (m : ℕ) :
    InjOn (fun p : CrossingDart m × ℝ =>
      Circle.exp (2 * Real.pi / period m * oldClock m p.1 p.2)) {p | p.2 ∈ Icc 0 1} := by
  rintro ⟨d, t⟩ ht ⟨e, u⟩ hu heq
  have hdt := oldClock_mem_interval m d t ht
  have heu := oldClock_mem_interval m e u hu
  have hred : reducedClock m (oldClock m d t) = reducedClock m (oldClock m e u) := by
    apply scaled_exp_injOn_Ico m (reducedClock_mem_Ico m d _ hdt) (reducedClock_mem_Ico m e _ heu)
    exact (clockExp_reducedClock m _).trans (heq.trans (clockExp_reducedClock m _).symm)
  have hd := oldInterval_sourcePredecessor m d _ hdt
  have he := oldInterval_sourcePredecessor m e _ heu
  rw [← hred] at he
  have hde := sourcePredecessor_unique m d e _ hd he
  subst e
  have htu := clockExp_injOn_oldInterval m d hdt heu heq
  exact Prod.ext rfl ((oldClock_strictMono m d).injective htu)

/-- All actual surviving projected old arcs have mutually disjoint images. -/
theorem oldArcs_union_injOn (m : ℕ) :
    InjOn (fun p : CrossingDart m × ℝ => oldArc m p.1 p.2) {p | p.2 ∈ Icc 0 1} := by
  rintro ⟨d, t⟩ ht ⟨e, u⟩ hu heq
  apply oldArc_sources_union_injOn m ht hu
  by_contra hne
  obtain ⟨q, h | h⟩ := projectedCurve_double_classify m _ _ hne heq
  · exact oldArc_source_ne_dart m d (q, 0) t ht h.1
  · exact oldArc_source_ne_dart m d (q, 1) t ht h.1

/-- Genuine derivative injectivity of each actual old arc at every real parameter. -/
theorem oldArc_fderiv_injective (m : ℕ) (d : CrossingDart m) (t : ℝ) :
    Injective (fderiv ℝ (oldArc m d) t) := by
  intro u v huv
  have hd := ((oldArc_smooth m d).differentiable (by simp) t).hasDerivAt
  rw [hd.hasFDerivAt.fderiv] at huv
  simp only [ContinuousLinearMap.toSpanSingleton_apply] at huv
  have hz : (u - v) • deriv (oldArc m d) t = 0 := by rw [sub_smul, huv, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (oldArc_deriv_ne_zero m d t))

theorem oldArc_isImmersion (m : ℕ) (d : CrossingDart m) :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (oldArc m d) := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro t
  exact isImmersionAt_of_injective_fderiv (oldArc_smooth m d) t (oldArc_fderiv_injective m d t)

/-- Actual compact restriction, with a proved topological embedding. -/
theorem oldArc_closed_isEmbedding (m : ℕ) (d : CrossingDart m) :
    IsEmbedding (fun t : ↥(Icc (0 : ℝ) 1) => oldArc m d t) := by
  exact (((oldArc_smooth m d).continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun t u h => Subtype.ext (oldArc_injOn m d t.property u.property h))).isEmbedding

/-- Affine form of the actual four traversal clocks. -/
theorem traversalClock_affine (m : ℕ) (b : Fin 4) (s : ℝ) :
    traversalClock m b s = traversalClock m b 0 + boxOrientation b * s := by
  fin_cases b <;> norm_num [traversalClock, boxOrientation] <;> ring

theorem traversalClock_smooth (m : ℕ) (b : Fin 4) : ContDiff ℝ ∞ (traversalClock m b) := by
  have hfun : traversalClock m b = fun s => traversalClock m b 0 + boxOrientation b * s :=
    funext (traversalClock_affine m b)
  rw [hfun]
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

theorem traversalClock_hasDerivAt (m : ℕ) (b : Fin 4) (s : ℝ) :
    HasDerivAt (traversalClock m b) (boxOrientation b) s := by
  have hfun : traversalClock m b = fun s => traversalClock m b 0 + boxOrientation b * s :=
    funext (traversalClock_affine m b)
  rw [hfun]
  simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (boxOrientation b)).const_add (traversalClock m b 0)

/-- The actual fixed branch clock along the oriented transverse coordinate.
On each genuine old collar this is the literal cap source clock. -/
def strandPortalClock (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ) : ℝ :=
  traversalClock m (physicalBoxTraversal q.1 j)
    (actualInverse m q.2 (strandSign j * capSourceDirection m q * t))

theorem strandPortalClock_smooth (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    ContDiff ℝ ∞ (strandPortalClock m q j) :=
  (traversalClock_smooth m _).comp
    ((actualInverse_smooth m q.2).comp (contDiff_const.mul contDiff_id))

@[simp] theorem strandPortalClock_zero (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    strandPortalClock m q j 0 = sourceClock m q j := by simp [strandPortalClock, sourceClock]

/-- Literal orientation identity in the ordered source-clock convention. -/
theorem strandClock_direction_identity (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    boxOrientation (physicalBoxTraversal q.1 j) * strandSign j * capSourceDirection m q =
      cosineSlope m q.2 := by
  rcases q with ⟨p, k⟩
  fin_cases p <;> fin_cases j <;>
    norm_num [physicalBoxTraversal, boxOrientation, strandSign, capSourceDirection, cosineSlope]

theorem strandPortalClock_hasDerivAt (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ) :
    HasDerivAt (strandPortalClock m q j)
      (cosineSlope m q.2 * deriv (actualInverse m q.2) (strandSign j * capSourceDirection m q * t)) t := by
  have hf := (hasDerivAt_id t).const_mul (strandSign j * capSourceDirection m q)
  have hi := (((actualInverse_smooth m q.2).differentiable (by simp) _).hasDerivAt).comp t hf
  have ho := (traversalClock_hasDerivAt m (physicalBoxTraversal q.1 j) _).comp t hi
  simp only [Function.comp_def, id_eq, mul_one] at ho
  have hs : boxOrientation (physicalBoxTraversal q.1 j) *
      (deriv (actualInverse m q.2) (strandSign j * capSourceDirection m q * t) *
        (strandSign j * capSourceDirection m q)) =
      cosineSlope m q.2 * deriv (actualInverse m q.2) (strandSign j * capSourceDirection m q * t) := by
    rw [← strandClock_direction_identity m q j]
    ring
  rw [hs] at ho
  exact ho

theorem strandPortalClock_deriv_pos (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (ht : |capSourceDirection m q * t| < 4 * targetRadius m q.2) :
    0 < deriv (strandPortalClock m q j) t := by
  rw [(strandPortalClock_hasDerivAt m q j t).deriv]
  apply actualInverse_signed_deriv_pos
  have hj : |strandSign j| = 1 := by fin_cases j <;> norm_num [strandSign]
  simpa only [mul_assoc, abs_mul, hj, one_mul] using ht

/-- An actual neighborhood containing the entire compact cap has a positive source-clock derivative. -/
theorem strandPortalClock_strictMonoOn (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    StrictMonoOn (strandPortalClock m q j)
      (Ioo (-(2 * portalTime m q)) (2 * portalTime m q)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (strandPortalClock_smooth m q j).continuous.continuousOn
  intro t ht
  have hi : t ∈ Ioo (-(2 * portalTime m q)) (2 * portalTime m q) := by
    simpa only [isOpen_Ioo.interior_eq] using ht
  apply strandPortalClock_deriv_pos
  have hD := abs_pos.mpr (capSourceDirection_ne_zero m q)
  have hm := mul_lt_mul_of_pos_left (abs_lt.mpr hi) hD
  have hT : |capSourceDirection m q| * portalTime m q = 3 * targetRadius m q.2 / 2 := by
    simpa only [abs_mul, abs_of_pos (portalTime_pos m q)] using portalTime_scaled_abs m q
  rw [abs_mul]
  nlinarith [targetRadius_pos m q.2]

/-- The literal outer cap argument has the sign of its selected actual old branch. -/
theorem actualCapArgument_outer_eq (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hout : targetRadius m q.2 ≤ |y|) :
    actualCapArgument m q i y = strandSign (seamBranch i y) * y := by
  rw [actualCapArgument, capGap_outside _ _ (targetRadius_pos m q.2) y hout]
  by_cases h : 0 ≤ y
  · fin_cases i <;> simp [seamBranch, h, strandSign, abs_of_nonneg h]
  · fin_cases i <;> simp [seamBranch, h, strandSign, abs_of_neg (not_le.mp h)]

theorem incomingPortalClock_eq_strand_before (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (ht : t < 0) (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    incomingPortalClock m q j t = strandPortalClock m q j t := by
  unfold incomingPortalClock directedPortalClock portalClock
  rw [actualCapArgument_outer_eq m q _ _ hout, capForIncoming_before_branch m q j t ht]
  simp only [strandPortalClock, mul_assoc]

theorem incomingPortalClock_eq_strand_after (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (ht : 0 < t) (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    incomingPortalClock m q j t = strandPortalClock m q (Fin.rev j) t := by
  unfold incomingPortalClock directedPortalClock portalClock
  rw [actualCapArgument_outer_eq m q _ _ hout, capForIncoming_after_branch m q j t ht]
  simp only [strandPortalClock, mul_assoc]

/-- Actual old collar source clocks remain between the incoming cut and its root. -/
theorem incomingPortalClock_before_bounds (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (hlo : -portalTime m q ≤ t) (ht : t < 0)
    (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    beforeClock m q j ≤ incomingPortalClock m q j t ∧ incomingPortalClock m q j t < sourceClock m q j := by
  have hT := portalTime_pos m q
  have htm : t ∈ Ioo (-(2 * portalTime m q)) (2 * portalTime m q) := by constructor <;> linarith
  have hbm : -portalTime m q ∈ Ioo (-(2 * portalTime m q)) (2 * portalTime m q) := by constructor <;> linarith
  have hzm : (0 : ℝ) ∈ Ioo (-(2 * portalTime m q)) (2 * portalTime m q) := by constructor <;> linarith
  have hm := strandPortalClock_strictMonoOn m q j
  have hbefore : beforeClock m q j = strandPortalClock m q j (-portalTime m q) :=
    incomingPortalClock_eq_strand_before m q j _ (by linarith) (neg_portalTime_collar m q)
  rw [incomingPortalClock_eq_strand_before m q j t ht hout, hbefore, ← strandPortalClock_zero m q j]
  exact ⟨hm.monotoneOn hbm htm hlo, hm htm hzm ht⟩

/-- Actual old collar source clocks remain between the paired root and its outgoing cut. -/
theorem incomingPortalClock_after_bounds (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (ht : 0 < t) (hhi : t ≤ portalTime m q)
    (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    sourceClock m q (Fin.rev j) < incomingPortalClock m q j t ∧
      incomingPortalClock m q j t ≤ afterClock m q (Fin.rev j) := by
  have hT := portalTime_pos m q
  have htm : t ∈ Ioo (-(2 * portalTime m q)) (2 * portalTime m q) := by constructor <;> linarith
  have ham : portalTime m q ∈ Ioo (-(2 * portalTime m q)) (2 * portalTime m q) := by constructor <;> linarith
  have hzm : (0 : ℝ) ∈ Ioo (-(2 * portalTime m q)) (2 * portalTime m q) := by constructor <;> linarith
  have hm := strandPortalClock_strictMonoOn m q (Fin.rev j)
  have hafter : afterClock m q (Fin.rev j) = strandPortalClock m q (Fin.rev j) (portalTime m q) := by
    simpa [afterClock] using incomingPortalClock_eq_strand_after m q j _ hT (portalTime_collar m q)
  rw [incomingPortalClock_eq_strand_after m q j t ht hout, hafter, ← strandPortalClock_zero m q (Fin.rev j)]
  exact ⟨hm hzm htm ht, hm.monotoneOn htm ham hhi⟩

/-- Injectivity of the actual indexed root clocks. -/
theorem dartClock_injective (m : ℕ) : Injective (dartClock m) := by
  intro d e h
  apply sourceRank_injective m
  exact le_antisymm ((sourceClock_le_iff_sourceRank_le m d e).mp h.le)
    ((sourceClock_le_iff_sourceRank_le m e d).mp h.ge)

/-- Literal incoming cuts retain the actual crossing source order. -/
theorem beforeClock_monotone (m : ℕ) (d e : CrossingDart m) (h : dartClock m d ≤ dartClock m e) :
    beforeClock m d.1 d.2 ≤ beforeClock m e.1 e.2 := by
  rcases eq_or_lt_of_le h with heq | hlt
  · have hd := dartClock_injective m heq
    subst e
    rfl
  · have hg := ordered_root_gap m d e hlt
    have hd := beforeClock_bounds m d.1 d.2
    have he := beforeClock_bounds m e.1 e.2
    change dartClock m d - 1 / 4 < _ ∧ _ < dartClock m d at hd
    change dartClock m e - 1 / 4 < _ ∧ _ < dartClock m e at he
    linarith [hd.2, he.1]

/-- Literal outgoing cuts retain the actual crossing source order. -/
theorem afterClock_monotone (m : ℕ) (d e : CrossingDart m) (h : dartClock m d ≤ dartClock m e) :
    afterClock m d.1 d.2 ≤ afterClock m e.1 e.2 := by
  rcases eq_or_lt_of_le h with heq | hlt
  · have hd := dartClock_injective m heq
    subst e
    rfl
  · have hg := ordered_root_gap m d e hlt
    have hd := afterClock_bounds m d.1 d.2
    have he := afterClock_bounds m e.1 e.2
    change dartClock m d < _ ∧ _ < dartClock m d + 1 / 4 at hd
    change dartClock m e < _ ∧ _ < dartClock m e + 1 / 4 at he
    linarith [hd.2, he.1]

/-- Every actual surviving old arc avoids every removed open crossing-source interval. -/
theorem oldInterval_reducedClock_not_mem_cut (m : ℕ) (d a : CrossingDart m) (t : ℝ)
    (ht : t ∈ Icc (oldClockStart m d) (oldClockEnd m d)) :
    reducedClock m t ∉ Ioo (beforeClock m a.1 a.2) (afterClock m a.1 a.2) := by
  have hb := beforeClock_bounds m (sourceSuccessor m d).1 (sourceSuccessor m d).2
  change dartClock m (sourceSuccessor m d) - 1 / 4 < _ ∧ _ < dartClock m (sourceSuccessor m d) at hb
  have hstart : afterClock m d.1 d.2 ≤ t := ht.1
  have hbelow : dartClock m a ≤ dartClock m d → t ∉ Ioo (beforeClock m a.1 a.2) (afterClock m a.1 a.2) := by
    intro had hc
    have hcuts := afterClock_monotone m a d had
    linarith [hc.2]
  rcases sourceSuccessor_is_actual m d with h | h
  · have ho : wrapOffset m d = 0 := by simp [wrapOffset, h.1]
    have htend : t ≤ beforeClock m (sourceSuccessor m d).1 (sourceSuccessor m d).2 := by
      simpa [oldClockEnd, ho] using ht.2
    have htS : t < period m := by linarith [(dartClock_margins m (sourceSuccessor m d)).2, hb.2]
    simp only [reducedClock, htS, ite_true]
    by_cases had : dartClock m a ≤ dartClock m d
    · exact hbelow had
    · intro hc
      have hea := h.2 a (lt_of_not_ge had)
      have hcuts := beforeClock_monotone m (sourceSuccessor m d) a hea
      linarith [hc.1]
  · have ho : wrapOffset m d = period m := by simp [wrapOffset, not_lt.mpr h.1]
    by_cases htS : t < period m
    · simp only [reducedClock, htS, ite_true]
      exact hbelow (h.2.1 a)
    · simp only [reducedClock, htS, ite_false]
      intro hc
      have htend := ht.2
      rw [oldClockEnd, ho] at htend
      have hcuts := beforeClock_monotone m (sourceSuccessor m d) a (h.2.2 a)
      linarith [hc.1]

/-- The entire compact cap stays in its proved actual local window. -/
theorem capArc_window (m : ℕ) (d : CrossingDart m) (t : ℝ)
    (ht : t ∈ Icc (-portalTime m d.1) (portalTime m d.1)) :
    |capSourceDirection m d.1 * t| < 2 * targetRadius m d.1.2 := by
  have hmul := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg (capSourceDirection m d.1))
  have hT : |capSourceDirection m d.1| * portalTime m d.1 = 3 * targetRadius m d.1.2 / 2 := by
    simpa only [abs_mul, abs_of_pos (portalTime_pos m d.1)] using portalTime_scaled_abs m d.1
  rw [abs_mul]
  linarith [targetRadius_pos m d.1.2]

/-- A cap and a surviving old arc can meet only at the two literal cap endpoints. -/
theorem capArc_oldArc_only_end_parameters (m : ℕ) (e d : CrossingDart m) (t u : ℝ)
    (ht : t ∈ Icc (-portalTime m e.1) (portalTime m e.1)) (hu : u ∈ Icc 0 1)
    (heq : capArc m e t = oldArc m d u) : t = -portalTime m e.1 ∨ t = portalTime m e.1 := by
  have hw := capArc_window m e t ht
  have hc := (actualCap_original_collision_iff m e.1 (capForIncoming m e.1 e.2)
    (capSourceDirection m e.1 * t) hw (Circle.exp (2 * Real.pi / period m * oldClock m d u))).mp heq
  have hi := oldClock_mem_interval m d u hu
  have hp : incomingPortalClock m e.1 e.2 t ∈ Ico 0 (period m) :=
    portalClock_mem_Ico m e.1 (capForIncoming m e.1 e.2) (capSourceDirection m e.1 * t)
  have hexp : Circle.exp (2 * Real.pi / period m * oldClock m d u) =
      Circle.exp (2 * Real.pi / period m * incomingPortalClock m e.1 e.2 t) := by
    simpa only [incomingPortalClock, directedPortalClock, seamSourcePoint_portalClock] using hc.2
  have hclock : reducedClock m (oldClock m d u) = incomingPortalClock m e.1 e.2 t :=
    scaled_exp_injOn_Ico m (reducedClock_mem_Ico m d _ hi) hp ((clockExp_reducedClock m _).trans hexp)
  have htne : t ≠ 0 := by
    intro hz
    rw [hz, mul_zero, abs_zero] at hc
    linarith [hc.1, targetRadius_pos m e.1.2]
  rcases lt_or_gt_of_ne htne with hneg | hpos
  · have hbounds := incomingPortalClock_before_bounds m e.1 e.2 t ht.1 hneg hc.1
    have hnot := oldInterval_reducedClock_not_mem_cut m d e _ hi
    rw [hclock] at hnot
    have hafter := root_lt_afterClock m e.1 e.2
    have hcut : incomingPortalClock m e.1 e.2 t = beforeClock m e.1 e.2 := by
      apply le_antisymm _ hbounds.1
      by_contra hn
      exact hnot ⟨lt_of_not_ge hn, lt_trans hbounds.2 hafter⟩
    left
    apply (capArc_isSmoothEmbedding m e).2.injective
    rw [capArc_clock_collar m e t hc.1 hw, hcut, capArc_left_endpoint]
  · have hbounds := incomingPortalClock_after_bounds m e.1 e.2 t hpos ht.2 hc.1
    have hnot := oldInterval_reducedClock_not_mem_cut m d (crossingSwap m e) _ hi
    change reducedClock m (oldClock m d u) ∉ Ioo (beforeClock m e.1 (Fin.rev e.2))
      (afterClock m e.1 (Fin.rev e.2)) at hnot
    rw [hclock] at hnot
    have hbefore := beforeClock_lt_root m e.1 (Fin.rev e.2)
    have hcut : incomingPortalClock m e.1 e.2 t = afterClock m e.1 (Fin.rev e.2) := by
      apply le_antisymm hbounds.2
      by_contra hn
      exact hnot ⟨lt_trans hbefore hbounds.1, lt_of_not_ge hn⟩
    right
    apply (capArc_isSmoothEmbedding m e).2.injective
    rw [capArc_clock_collar m e t hc.1 hw, hcut, capArc_right_endpoint]

/-- Exact incidence of actual cap and old-arc pieces. The endpoint pairings
are the actual source predecessor and actual paired outgoing dart. -/
theorem capArc_oldArc_collision_iff (m : ℕ) (e d : CrossingDart m) (t u : ℝ)
    (ht : t ∈ Icc (-portalTime m e.1) (portalTime m e.1)) (hu : u ∈ Icc 0 1) :
    capArc m e t = oldArc m d u ↔
      (t = -portalTime m e.1 ∧ d = (sourceSuccessor m).symm e ∧ u = 1) ∨
      (t = portalTime m e.1 ∧ d = crossingSwap m e ∧ u = 0) := by
  constructor
  · intro heq
    rcases capArc_oldArc_only_end_parameters m e d t u ht hu heq with hleft | hright
    · subst t
      have hcap : capArc m e (-portalTime m e.1) = oldArc m ((sourceSuccessor m).symm e) 1 := by
        rw [oldArc_right_endpoint, Equiv.apply_symm_apply, capArc_left_endpoint]
      have hp : (d, u) = ((sourceSuccessor m).symm e, (1 : ℝ)) :=
        oldArcs_union_injOn m hu (by norm_num) (heq.symm.trans hcap)
      exact Or.inl ⟨rfl, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · subst t
      have hcap : capArc m e (portalTime m e.1) = oldArc m (crossingSwap m e) 0 := by
        rw [capArc_right_endpoint, oldArc_left_endpoint]
        rfl
      have hp : (d, u) = (crossingSwap m e, (0 : ℝ)) :=
        oldArcs_union_injOn m hu (by norm_num) (heq.symm.trans hcap)
      exact Or.inr ⟨rfl, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rw [oldArc_right_endpoint, Equiv.apply_symm_apply, capArc_left_endpoint]
    · rw [capArc_right_endpoint, oldArc_left_endpoint]
      rfl

/-- The literal incoming-dart cap selection is a bijective sheet selection. -/
theorem capForIncoming_injective (m : ℕ) (q : CrossingIndex m) : Injective (capForIncoming m q) := by
  intro j l h
  by_cases hd : 0 < capSourceDirection m q
  · simp only [capForIncoming, hd, ite_true] at h
    simpa using congrArg Fin.rev h
  · simpa only [capForIncoming, hd, ite_false] using h

/-- All actual compact caps are mutually disjoint, across both sheets and all physical crossings. -/
theorem capArcs_union_injOn (m : ℕ) :
    InjOn (fun p : CrossingDart m × ℝ => capArc m p.1 p.2)
      {p | p.2 ∈ Icc (-portalTime m p.1.1) (portalTime m p.1.1)} := by
  rintro ⟨⟨q, j⟩, t⟩ ht ⟨⟨r, l⟩, u⟩ hu heq
  have hwq := capArc_window m (q, j) t ht
  have hwr := capArc_window m (r, l) u hu
  by_cases hqr : q = r
  · subst r
    have hp : (capForIncoming m q j, t) = (capForIncoming m q l, u) :=
      orientedActualCap_local_union_injective m q hwq hwr heq
    have hj := capForIncoming_injective m q (congrArg Prod.fst hp)
    have htu : t = u := congrArg (fun p : Fin 2 × ℝ => p.2) hp
    exact Prod.ext (Prod.ext rfl hj) htu
  · exact False.elim ((actualCaps_distinct_crossings_ne m q r hqr
      (capForIncoming m q j) (capForIncoming m r l)
      (capSourceDirection m q * t) (capSourceDirection m r * u) hwq hwr) heq)
end KnotHolonomy.Family.DoubleTwistSeifertSourcePieces








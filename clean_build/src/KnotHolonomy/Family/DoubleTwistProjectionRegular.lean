import KnotHolonomy.Family.DoubleTwistProjectionCollisions
import KnotHolonomy.Family.DoubleTwistCrossingIndex

/-!
# Actual regular planar projection of the closed double-twist curve

Global Circle collisions are exhausted by the literal indexed crossing sources.
Actual angular derivatives are computed from the scaled source clock and the
actual box neighborhoods before constructing regular-projection data.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Family.DoubleTwistProjectionRegular
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistProjection DoubleTwistCrossingIndex
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- The independent crossing-index projection is the same literal actual xy map. -/
theorem planarCurve_eq_projectedCurve (m : ℕ) : planarCurve m = projectedCurve m := rfl

/-- Every actual Circle point has a clock in the one fundamental source interval. -/
theorem scaled_exp_surjective_Ico (m : ℕ) (z : Circle) :
    ∃ t : ℝ, t ∈ Ico 0 (period m) ∧ Circle.exp (2 * Real.pi / period m * t) = z := by
  obtain ⟨t, rfl⟩ := PeriodicCircleCurve.scaled_exp_surjective (period_pos m) z
  let r := toIcoMod (period_pos m) 0 t
  have hr : r ∈ Ico 0 (period m) := by
    simpa only [zero_add] using toIcoMod_mem_Ico (period_pos m) 0 t
  refine ⟨r, hr, ?_⟩
  apply (circleCurve_isSmoothEmbedding m).2.injective
  rw [circleCurve, PeriodicCircleCurve.descend_scaled_exp,
    PeriodicCircleCurve.descend_scaled_exp, periodicCurve_eq_raw m r hr]
  rfl

/-- The actual exponential clock is injective on the fundamental source interval. -/
theorem scaled_exp_injOn_Ico (m : ℕ) :
    InjOn (fun t : ℝ => Circle.exp (2 * Real.pi / period m * t)) (Ico 0 (period m)) := by
  intro t ht u hu heq
  apply rawCurve_injOn m ht hu
  have hh := congrArg (circleCurve m) heq
  simpa only [circleCurve_scaled_exp m t ht, circleCurve_scaled_exp m u hu] using hh

/-- Every literal nontrivial raw pair is one indexed actual branch pair or its swap. -/
theorem rawCrossingPair_index (m : ℕ) (t u : ℝ) (h : RawCrossingPair m t u) :
    ∃ q : CrossingIndex m,
      (t = sourceClock m q 0 ∧ u = sourceClock m q 1) ∨
      (t = sourceClock m q 1 ∧ u = sourceClock m q 0) := by
  rcases h with h | h | h | h
  · obtain ⟨k, hk⟩ := (TwistCrossings.cos_fullPhase_zero_iff m (t - 1)).mp h.1
    refine ⟨(0, k), Or.inl ⟨?_, ?_⟩⟩
    all_goals simp only [sourceClock_k_upper, sourceClock_k_lower, rootParameter]
    all_goals linarith [h.2]
  · obtain ⟨k, hk⟩ := (TwistCrossings.cos_fullPhase_zero_iff m (u - 1)).mp h.1
    refine ⟨(0, k), Or.inr ⟨?_, ?_⟩⟩
    all_goals simp only [sourceClock_k_upper, sourceClock_k_lower, rootParameter]
    all_goals linarith [h.2]
  · obtain ⟨k, hk⟩ := (TwistCrossings.cos_fullPhase_zero_iff m (3 * width m + 9 - t)).mp h.1
    refine ⟨(1, k), Or.inl ⟨?_, ?_⟩⟩
    all_goals simp only [sourceClock_l_upper, sourceClock_l_lower, rootParameter]
    all_goals linarith [h.2]
  · obtain ⟨k, hk⟩ := (TwistCrossings.cos_fullPhase_zero_iff m (3 * width m + 9 - u)).mp h.1
    refine ⟨(1, k), Or.inr ⟨?_, ?_⟩⟩
    all_goals simp only [sourceClock_l_upper, sourceClock_l_lower, rootParameter]
    all_goals linarith [h.2]

/-- Every global actual Circle collision is one of the listed physical crossings. -/
theorem projectedCurve_double_classify (m : ℕ) (x y : Circle) (hne : x ≠ y)
    (heq : projectedCurve m x = projectedCurve m y) :
    ∃ q : CrossingIndex m,
      (x = sourcePoint m q 0 ∧ y = sourcePoint m q 1) ∨
      (x = sourcePoint m q 1 ∧ y = sourcePoint m q 0) := by
  obtain ⟨t, ht, hx⟩ := scaled_exp_surjective_Ico m x
  obtain ⟨u, hu, hy⟩ := scaled_exp_surjective_Ico m y
  have hr : rawProjected m t = rawProjected m u := by
    rw [← projectedCurve_scaled_exp m t ht, ← projectedCurve_scaled_exp m u hu, hx, hy]
    exact heq
  have hclock : t ≠ u := by
    intro htu
    apply hne
    exact hx.symm.trans ((congrArg (fun s => Circle.exp (2 * Real.pi / period m * s)) htu).trans hy)
  obtain ⟨q, hq⟩ := rawCrossingPair_index m t u
    ((rawProjected_equal_classify m t u ht hu hr).resolve_left hclock)
  refine ⟨q, ?_⟩
  rcases hq with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact Or.inl ⟨by rw [← hx, h0]; rfl, by rw [← hy, h1]; rfl⟩
  · exact Or.inr ⟨by rw [← hx, h1]; rfl, by rw [← hy, h0]; rfl⟩

/-- Exact global ordered-double equivalence for the actual Circle projection. -/
theorem projectedCurve_double_iff (m : ℕ) (x y : Circle) :
    (x ≠ y ∧ projectedCurve m x = projectedCurve m y) ↔
    ∃ q : CrossingIndex m,
      (x = sourcePoint m q 0 ∧ y = sourcePoint m q 1) ∨
      (x = sourcePoint m q 1 ∧ y = sourcePoint m q 0) := by
  constructor
  · rintro ⟨hne, heq⟩
    exact projectedCurve_double_classify m x y hne heq
  · rintro ⟨q, h | h⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨sourcePoint_distinct m q, sourcePoint_xy_equal m q⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨(sourcePoint_distinct m q).symm, (sourcePoint_xy_equal m q).symm⟩

/-- The complete global no-triple property follows from actual raw source clocks. -/
theorem projectedCurve_no_triple (m : ℕ) (x y z : Circle)
    (hxy : projectedCurve m x = projectedCurve m y)
    (hxz : projectedCurve m x = projectedCurve m z) : x = y ∨ x = z ∨ y = z := by
  obtain ⟨t, ht, hx⟩ := scaled_exp_surjective_Ico m x
  obtain ⟨u, hu, hy⟩ := scaled_exp_surjective_Ico m y
  obtain ⟨v, hv, hz⟩ := scaled_exp_surjective_Ico m z
  have htu : rawProjected m t = rawProjected m u := by
    rw [← projectedCurve_scaled_exp m t ht, ← projectedCurve_scaled_exp m u hu, hx, hy]
    exact hxy
  have htv : rawProjected m t = rawProjected m v := by
    rw [← projectedCurve_scaled_exp m t ht, ← projectedCurve_scaled_exp m v hv, hx, hz]
    exact hxz
  rcases rawProjected_no_triple m t u v ht hu hv htu htv with h | h | h
  · exact Or.inl (hx.symm.trans ((congrArg (fun s => Circle.exp (2 * Real.pi / period m * s)) h).trans hy))
  · exact Or.inr (Or.inl (hx.symm.trans ((congrArg (fun s => Circle.exp (2 * Real.pi / period m * s)) h).trans hz)))
  · exact Or.inr (Or.inr (hy.symm.trans ((congrArg (fun s => Circle.exp (2 * Real.pi / period m * s)) h).trans hz)))

/-- Literal conversion from angular displacement to the global real source clock. -/
def clockScale (m : ℕ) : ℝ := period m / (2 * Real.pi)

theorem clockScale_ne_zero (m : ℕ) : clockScale m ≠ 0 :=
  div_ne_zero (period_pos m).ne' (mul_ne_zero (by norm_num) Real.pi_ne_zero)

/-- Actual angular tangent equals the derivative of the raw curve times the
literal scaled-exponential source-clock conversion factor. -/
theorem angularTangent_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    angularTangent (projectedCurve m) (Circle.exp (2 * Real.pi / period m * t)) =
      clockScale m • deriv (rawProjected m) t := by
  let Γ := PeriodicCircleCurve.periodize (period_pos m) (rawProjected m)
  have hmod : toIcoMod (period_pos m) 0 t = t :=
    (toIcoMod_eq_self (period_pos m)).mpr (by simpa only [zero_add] using ht)
  have hdΓ : HasDerivAt Γ (deriv (rawProjected m) t) t := by
    simpa only [hmod] using PeriodicCircleCurve.periodize_hasDerivAt (period_pos m)
      (rawProjected_smooth m) radius_pos (rawProjected_seam m) t
  have hclock : HasDerivAt (fun s : ℝ => t + clockScale m * s) (clockScale m) 0 := by
    convert (hasDerivAt_const 0 t).add ((hasDerivAt_id 0).const_mul (clockScale m)) using 1 <;> first | rfl | simp
  have hd : HasDerivAt (fun s : ℝ => Γ (t + clockScale m * s))
      (clockScale m • deriv (rawProjected m) t) 0 := by
    exact hdΓ.scomp_of_eq 0 hclock (by simp)
  have he : (fun s : ℝ => projectedCurve m
      (Circle.exp (2 * Real.pi / period m * t) * Circle.exp s)) =
      (fun s : ℝ => Γ (t + clockScale m * s)) := by
    funext s
    rw [projectedCurve_eq_descend, ← Circle.exp_add, PeriodicCircleCurve.descend_exp]
    congr 1
    dsimp [clockScale]
    field_simp [(period_pos m).ne', Real.pi_ne_zero]
  have ha := FiniteDiagramCrossings.angularTangent_hasDerivAt (projectedCurve_smooth m)
    (Circle.exp (2 * Real.pi / period m * t))
  rw [he] at ha
  exact ha.unique hd

/-- Literal nonzero source direction of each actual box traversal. -/
theorem boxOrientation_ne_zero (b : Fin 4) : boxOrientation b ≠ 0 := by
  fin_cases b <;> norm_num [boxOrientation]

/-- Actual raw derivatives at listed crossings come from the genuine box
source neighborhoods, with the exact forward or reverse source direction. -/
theorem rawProjected_deriv_sourceClock (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    deriv (rawProjected m) (sourceClock m q i) =
      boxOrientation (physicalBoxTraversal q.1 i) •
        TwistCrossings.planarTangent m (TwistCrossings.pairOfHalfIndex m q.2) i := by
  let b := physicalBoxTraversal q.1 i
  let t := sourceClock m q i
  have hp : HasDerivAt (boxParameter m b) (boxOrientation b) t := by
    convert (((hasDerivAt_id t).sub_const (boxStart m b)).const_mul
      (boxOrientation b)).add_const (boxPhaseStart m b) using 1 <;> first | rfl | simp
  have hparam : boxParameter m b t = rootParameter m q.2 :=
    traversalClock_parameter m b (rootParameter m q.2)
  have hstrand : HasDerivAt (planarStrand (fullPhase m) i)
      (TwistCrossings.planarTangent m (TwistCrossings.pairOfHalfIndex m q.2) i)
      (rootParameter m q.2) := by
    rw [rootParameter_eq_crossingParameter]
    exact TwistCrossings.planarStrand_hasDerivAt_crossing m _ i
  have hcomp := hstrand.scomp_of_eq t hp hparam.symm
  have hd := hcomp.const_add (PlanarLift.projection (physicalTranslation m q.1))
  have he : rawProjected m =ᶠ[𝓝 t] (fun s : ℝ =>
      PlanarLift.projection (physicalTranslation m q.1) +
        planarStrand (fullPhase m) i (boxParameter m b s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (sourceClock_mem_box_interior m q i)] with s hs
    rw [rawProjected_box_source m b s ⟨hs.1.le, hs.2.le⟩]
    simp only [b, physicalBoxTraversal_translation, physicalBoxTraversal_label]
  exact (hd.congr_of_eventuallyEq he).deriv

/-- The literal angular branch tangent includes both actual clock scalings. -/
theorem angularTangent_sourcePoint (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    angularTangent (projectedCurve m) (sourcePoint m q i) =
      (clockScale m * boxOrientation (physicalBoxTraversal q.1 i)) •
        TwistCrossings.planarTangent m (TwistCrossings.pairOfHalfIndex m q.2) i := by
  rw [sourcePoint, angularTangent_scaled_exp m _ (sourceClock_mem_Ico m q i),
    rawProjected_deriv_sourceClock, smul_smul]

/-- Actual angular tangents of the two listed branches are transverse. -/
theorem sourcePoint_transverse (m : ℕ) (q : CrossingIndex m) :
    LinearIndependent ℝ ![angularTangent (projectedCurve m) (sourcePoint m q 0),
      angularTangent (projectedCurve m) (sourcePoint m q 1)] := by
  rw [angularTangent_sourcePoint, angularTangent_sourcePoint]
  have h0 := mul_ne_zero (clockScale_ne_zero m) (boxOrientation_ne_zero (physicalBoxTraversal q.1 0))
  have h1 := mul_ne_zero (clockScale_ne_zero m) (boxOrientation_ne_zero (physicalBoxTraversal q.1 1))
  apply (LinearIndependent.pair_smul_smul_iff (isUnit_iff_ne_zero.mpr h0)
    (isUnit_iff_ne_zero.mpr h1)).mpr
  simpa only [TwistCrossings.deriv_planarStrand_crossing] using
    TwistCrossings.crossing_transverse m (TwistCrossings.pairOfHalfIndex m q.2)

/-- All actual global Circle double pairs have independent angular tangents. -/
theorem projectedCurve_transverse (m : ℕ) (c : OrderedDouble (projectedCurve m)) :
    LinearIndependent ℝ ![angularTangent (projectedCurve m) c.val.1,
      angularTangent (projectedCurve m) c.val.2] := by
  obtain ⟨q, h | h⟩ := projectedCurve_double_classify m c.val.1 c.val.2 c.property.1 c.property.2
  · rw [h.1, h.2]
    exact sourcePoint_transverse m q
  · rw [h.1, h.2]
    exact (LinearIndependent.pair_symm_iff).mpr (sourcePoint_transverse m q)

/-- Actual derivative, collision exhaustion and tangent calculations construct
the regular-projection data with no desired diagram supplied as an input. -/
theorem actualRegular (m : ℕ) : ProjectionDiagram.Regular (projectedCurve m) :=
  ⟨ProjectionDiagram.angularTangent_ne_zero_of_regular (projectedCurve_smooth m)
      (projectedCurve_regular m), projectedCurve_transverse m, projectedCurve_no_triple m⟩

/-- Finiteness of all actual ordered Circle double pairs is a proved consequence. -/
theorem projectedCurve_finite_double (m : ℕ) : (orderedDouble (projectedCurve m)).Finite :=
  (actualRegular m).finite_double (projectedCurve_smooth m)

end KnotHolonomy.Family.DoubleTwistProjectionRegular
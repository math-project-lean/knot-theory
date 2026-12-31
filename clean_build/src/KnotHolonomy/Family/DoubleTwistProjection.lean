import KnotHolonomy.Family.DoubleTwistEmbedding
import KnotHolonomy.Family.TwistCrossings
import KnotHolonomy.Unknotting.DiagramEquivalence.ProjectionDiagram

/-!
# Actual planar projection of the closed double-twist curve

The projection is the literal first two coordinates. All regularity and
crossing properties are proved from the actual smooth pieces and source
clocks; no regular-diagram certificate is supplied as an input.
-/

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Family.DoubleTwistProjection
open KnotHolonomy.Unknotting.DiagramEquivalence
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals
open DoubleTwistPieceData DoubleTwistEmbedding

/-- Literal first-two-coordinate projection of the actual raw curve. -/
def rawProjected (m : ℕ) : ℝ → Plane := PlanarLift.projection ∘ rawCurve m

/-- Literal first-two-coordinate projection of the actual closed Circle curve. -/
def projectedCurve (m : ℕ) : Circle → Plane := ProjectionDiagram.curve (circleCurve m)

@[simp] theorem projection_zero (p : Space) : PlanarLift.projection p 0 = p 0 := rfl
@[simp] theorem projection_one (p : Space) : PlanarLift.projection p 1 = p 1 := rfl

/-- The actual clock-bearing coordinate of every run lies in the plane. -/
def planarClockAxis : Fin 9 → Fin 2 := ![0, 1, 0, 1, 0, 1, 0, 1, 0]

theorem planarClockAxis_cast (r : Fin 9) :
    Fin.castLE (by decide : 2 ≤ 3) (planarClockAxis r) = runClockAxis r := by
  fin_cases r <;> rfl

theorem projection_clock (p : Space) (r : Fin 9) :
    PlanarLift.projection p (planarClockAxis r) = p (runClockAxis r) := by
  change p (Fin.castLE _ (planarClockAxis r)) = p (runClockAxis r)
  rw [planarClockAxis_cast]

/-- The ordinary derivative of a smooth actual projection is the projected
ordinary derivative; this is a proved continuous-linear chain rule. -/
theorem projection_deriv {f : ℝ → Space} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (PlanarLift.projection ∘ f) t = PlanarLift.projection (deriv f t) :=
  (PlanarLift.projection.hasFDerivAt.comp_hasDerivAt t
    (hf.differentiable (by simp) t).hasDerivAt).deriv

theorem cornerCurve_height_zero (m : ℕ) (i : Fin 8) (t : ℝ) : cornerCurve m i t 2 = 0 := by
  fin_cases i <;>
    simp [cornerCurve, SmoothRoundedCorner.corner, cornerPoint, runVelocity]

theorem cornerCurve_deriv_height_zero (m : ℕ) (i : Fin 8) (t : ℝ) :
    deriv (cornerCurve m i) t 2 = 0 := by
  have hd := ((cornerCurve_smooth m i).differentiable (by simp) t).hasDerivAt
  have hc := (ContinuousLinearMap.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hi : HasDerivAt (fun s => cornerCurve m i s 2) 0 t := by
    convert hasDerivAt_const t (0 : ℝ) using 1
    funext s
    exact cornerCurve_height_zero m i s
  exact hc.unique hi

/-- Every genuine rounded corner has a nonzero projected tangent. Its entire
curve and its tangent have zero third coordinate. -/
theorem projected_corner_deriv_ne_zero (m : ℕ) (i : Fin 8) (t : ℝ) :
    PlanarLift.projection (deriv (cornerCurve m i) t) ≠ 0 := by
  intro hz
  apply cornerCurve_deriv_ne_zero m i t
  ext a
  fin_cases a
  · exact congrFun hz 0
  · exact congrFun hz 1
  · exact cornerCurve_deriv_height_zero m i t

/-- Every actual run retains a nonzero planar source-clock component. -/
theorem projected_run_deriv_ne_zero (m : ℕ) (r : Fin 9) (t : ℝ) :
    PlanarLift.projection (deriv (runPoint m r) t) ≠ 0 := by
  intro hz
  have hc := congrFun hz (planarClockAxis r)
  rw [projection_clock, runPoint_deriv_clock] at hc
  exact runClockSlope_ne_zero r hc

theorem rawProjected_smooth (m : ℕ) : ContDiff ℝ ∞ (rawProjected m) :=
  PlanarLift.projection.contDiff.comp (rawCurve_smooth m)

theorem projectedCurve_smooth (m : ℕ) : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (projectedCurve m) :=
  ProjectionDiagram.curve_contMDiff (circleCurve_smooth m)

/-- Actual interval evaluations and the actual clocks prove planar regularity
on the full raw traversal, including all attachments and both seam endpoints. -/
theorem rawProjected_deriv_ne_zero (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (period m)) :
    deriv (rawProjected m) t ≠ 0 := by
  rw [rawProjected, projection_deriv (rawCurve_smooth m)]
  rcases source_interval_cover_closed m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [rawCurve_deriv_eq_runPoint m r t hr]
    exact projected_run_deriv_ne_zero m r t
  · rw [rawCurve_deriv_eq_cornerCurve m i t hi]
    exact projected_corner_deriv_ne_zero m i t

/-- The actual projection inherits the actual proved seam collar equality. -/
theorem rawProjected_seam (m : ℕ) (t : ℝ) (ht : t ∈ Ioo (-radius) radius) :
    rawProjected m (t + period m) = rawProjected m t :=
  congrArg PlanarLift.projection (rawCurve_seam m t ht)

theorem projectedCurve_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    projectedCurve m (Circle.exp (2 * Real.pi / period m * t)) = rawProjected m t := by
  exact congrArg PlanarLift.projection (circleCurve_scaled_exp m t ht)

/-- This actual projection is the actual smooth descent of its raw coordinates. -/
theorem projectedCurve_eq_descend (m : ℕ) : projectedCurve m =
    PeriodicCircleCurve.descend (period_pos m)
      (PeriodicCircleCurve.periodize_periodic (period_pos m) (rawProjected m)) := by
  funext z
  obtain ⟨t, rfl⟩ := PeriodicCircleCurve.scaled_exp_surjective (period_pos m) z
  rw [PeriodicCircleCurve.descend_scaled_exp]
  change PlanarLift.projection
      (PeriodicCircleCurve.descend (period_pos m) (periodicCurve_periodic m)
        (Circle.exp (2 * Real.pi / period m * t))) = _
  rw [PeriodicCircleCurve.descend_scaled_exp]
  rfl

/-- Actual nonzero projected tangents yield actual differential immersion on
the genuine source Circle, using the proved smooth descent theorem. -/
theorem projectedCurve_regular (m : ℕ) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (projectedCurve m) z := by
  rw [projectedCurve_eq_descend]
  apply PeriodicCircleCurve.descend_isDiffImmersionAt (period_pos m)
    (PeriodicCircleCurve.periodize_periodic (period_pos m) (rawProjected m))
    (PeriodicCircleCurve.periodize_contDiff (period_pos m) (rawProjected_smooth m)
      radius_pos (rawProjected_seam m))
  intro t
  rw [PeriodicCircleCurve.periodize_deriv (period_pos m) (rawProjected_smooth m)
    radius_pos (rawProjected_seam m)]
  apply rawProjected_deriv_ne_zero
  have ht := toIcoMod_mem_Ico (period_pos m) 0 t
  exact ⟨ht.1, by simpa only [zero_add] using ht.2.le⟩

end KnotHolonomy.Family.DoubleTwistProjection

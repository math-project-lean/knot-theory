import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeFrame
import KnotHolonomy.Dots.Development.ImmersedCobordism.BoundaryOrientation

/-!
# Genuine polar derivatives and local finite-angle-cover metric pullback

The polar map lands in the actual Euclidean E2 carrier. The cone pairing is
pulled back through genuine Fréchet derivatives, including the angular scale.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

/-- Literal polar map in the actual fixed oriented normal plane. -/
def polarPoint (p : ℝ × ℝ) : E2 := p.1 • circlePoint (Circle.exp p.2)

theorem polarPoint_norm (p : ℝ × ℝ) : ‖polarPoint p‖ = |p.1| := by
  simp [polarPoint, norm_smul]

theorem polarPoint_ne_zero {p : ℝ × ℝ} (hp : 0 < p.1) : polarPoint p ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [polarPoint_norm, abs_of_pos hp]
  exact ne_of_gt hp

theorem quarterTurn_circle (theta : ℝ) :
    quarterTurn (circlePoint (Circle.exp theta)) = sourceAngularVelocity theta := by
  rw [circlePoint_exp_coordinates]
  rfl

theorem radialUnit_polarPoint {p : ℝ × ℝ} (hp : 0 < p.1) :
    radialUnit (polarPoint p) = circlePoint (Circle.exp p.2) := by
  rw [radialUnit, polarPoint_norm, abs_of_pos hp, polarPoint, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hp), one_smul]

theorem angularUnit_polarPoint {p : ℝ × ℝ} (hp : 0 < p.1) :
    angularUnit (polarPoint p) = quarterTurn (circlePoint (Circle.exp p.2)) := by
  rw [angularUnit, polarPoint_norm, abs_of_pos hp, polarPoint, map_smul, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hp), one_smul]

/-- Genuine derivative matrix expressed in the actual moving polar frame. -/
def polarDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (circlePoint (Circle.exp p.2)) +
    p.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (quarterTurn (circlePoint (Circle.exp p.2)))

theorem polarDerivative_apply (p v : ℝ × ℝ) :
    polarDerivative p v = v.1 • circlePoint (Circle.exp p.2) +
      (p.1 * v.2) • quarterTurn (circlePoint (Circle.exp p.2)) := by
  simp [polarDerivative, smul_smul]

theorem polarPoint_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt polarPoint (polarDerivative p) p := by
  have h := hasFDerivAt_fst.smul
    ((circlePoint_exp_hasDerivAt p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  have he : polarDerivative p =
      p.1 • (ContinuousLinearMap.toSpanSingleton ℝ (sourceAngularVelocity p.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (circlePoint (Circle.exp p.2)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [polarDerivative, quarterTurn_circle, add_comm]
  rw [he]
  exact h

theorem polarPoint_fderiv (p : ℝ × ℝ) : fderiv ℝ polarPoint p = polarDerivative p :=
  (polarPoint_hasFDerivAt p).fderiv

theorem radialForm_polarDerivative {p : ℝ × ℝ} (hp : 0 < p.1) (v : ℝ × ℝ) :
    radialForm (polarPoint p) (polarDerivative p v) = v.1 := by
  rw [polarDerivative_apply, ← angularUnit_polarPoint hp, ← radialUnit_polarPoint hp]
  simp [polarPoint_ne_zero hp]

theorem angularForm_polarDerivative {p : ℝ × ℝ} (hp : 0 < p.1) (v : ℝ × ℝ) :
    angularForm (polarPoint p) (polarDerivative p v) = p.1 * v.2 := by
  rw [polarDerivative_apply, ← angularUnit_polarPoint hp, ← radialUnit_polarPoint hp]
  simp [polarPoint_ne_zero hp]

/-- Pullback is exactly dr²+(r/nu)²dtheta², with literal radius. -/
theorem metric_polar_pullback (nu : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) (u v : ℝ × ℝ) :
    metric nu (polarPoint p) (fderiv ℝ polarPoint p u) (fderiv ℝ polarPoint p v) =
      u.1 * v.1 + (p.1 / nu) ^ 2 * u.2 * v.2 := by
  rw [polarPoint_fderiv]
  simp only [metric, coneAngularForm_apply, radialForm_polarDerivative hp,
    angularForm_polarDerivative hp]
  ring

/-- Literal angle-multiplication on polar parameters, with radius unchanged. -/
def angleCover (nu : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (nu • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem angleCover_apply (nu : ℝ) (p : ℝ × ℝ) : angleCover nu p = (p.1, nu * p.2) := rfl

/-- Map into the actual normal plane used for the local degree-nu cone cover. -/
def coveredPolar (nu : ℝ) (p : ℝ × ℝ) : E2 := polarPoint (angleCover nu p)

theorem coveredPolar_hasFDerivAt (nu : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (coveredPolar nu) ((polarDerivative (angleCover nu p)).comp (angleCover nu)) p :=
  (polarPoint_hasFDerivAt _).comp p (angleCover nu).hasFDerivAt

/-- Actual differentiated metric pullback; no equality is assigned as a definition. -/
theorem metric_angle_cover_pullback {nu : ℝ} (hnu : nu ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.1) (u v : ℝ × ℝ) :
    metric nu (coveredPolar nu p) (fderiv ℝ (coveredPolar nu) p u)
      (fderiv ℝ (coveredPolar nu) p v) = u.1 * v.1 + p.1 ^ 2 * u.2 * v.2 := by
  rw [(coveredPolar_hasFDerivAt nu p).fderiv]
  change metric nu (polarPoint (angleCover nu p))
    (polarDerivative (angleCover nu p) (angleCover nu u))
    (polarDerivative (angleCover nu p) (angleCover nu v)) = _
  rw [← polarPoint_fderiv, metric_polar_pullback nu (p := angleCover nu p) hp]
  simp only [angleCover_apply]
  field_simp

/-- The pulled-back metric agrees with genuine Euclidean polar tangents. -/
theorem metric_angle_cover_eq_euclidean {nu : ℝ} (hnu : nu ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.1) (u v : ℝ × ℝ) :
    metric nu (coveredPolar nu p) (fderiv ℝ (coveredPolar nu) p u)
      (fderiv ℝ (coveredPolar nu) p v) =
        ⟪fderiv ℝ polarPoint p u, fderiv ℝ polarPoint p v⟫_ℝ := by
  rw [← metric_one (polarPoint_ne_zero hp), metric_polar_pullback 1 hp,
    metric_angle_cover_pullback hnu hp]
  simp

/-- Literal connection-form scaling through the genuine angle-multiplying map. -/
theorem thetaForm_angle_cover {p : ℝ × ℝ} (hp : 0 < p.1) (nu : ℝ) (u : ℝ × ℝ) :
    thetaForm (coveredPolar nu p) (fderiv ℝ (coveredPolar nu) p u) = nu * u.2 := by
  rw [(coveredPolar_hasFDerivAt nu p).fderiv]
  change thetaForm (polarPoint (angleCover nu p))
    (polarDerivative (angleCover nu p) (angleCover nu u)) = _
  rw [thetaForm_eq (polarPoint_ne_zero (p := angleCover nu p) hp)]
  change ‖polarPoint (angleCover nu p)‖⁻¹ *
    angularForm (polarPoint (angleCover nu p))
      (polarDerivative (angleCover nu p) (angleCover nu u)) = _
  rw [angularForm_polarDerivative (p := angleCover nu p) hp, polarPoint_norm]
  simp only [angleCover_apply, abs_of_pos hp]
  field_simp

end KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

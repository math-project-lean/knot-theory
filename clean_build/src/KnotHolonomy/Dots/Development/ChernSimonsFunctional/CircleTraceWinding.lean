import KnotHolonomy.Topology.CircleFundamentalGroup
import Mathlib.Tactic

/-! The actual winding of a continuous Circle map. Its normalized positive
loop is genuinely lifted through the real exponential covering. The endpoint
is an integer multiple of2*pi by the proved kernel of that covering. No global
logarithm or supplied integer-period certificate is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Topology unitInterval
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Topology.CircleFundamentalGroup

def circleTraceLoop (f : C(Circle, Circle)) : Path (1 : Circle) 1 where
  toFun t := f (positiveLoop t) * (f 1)⁻¹
  continuous_toFun := (f.continuous.comp positiveLoop.continuous).mul continuous_const
  source' := by simp
  target' := by simp

def circleTraceAngle (f : C(Circle, Circle)) : C(I, ℝ) :=
  Circle.isCoveringMap_exp.liftPath (circleTraceLoop f).toContinuousMap 0 (by simp)

theorem circleTraceAngle_exp (f : C(Circle, Circle)) (t : I) :
    Circle.exp (circleTraceAngle f t) = circleTraceLoop f t :=
  congrFun (Circle.isCoveringMap_exp.liftPath_lifts (circleTraceLoop f).toContinuousMap 0 (by simp)) t

theorem circleTraceAngle_zero (f : C(Circle, Circle)) : circleTraceAngle f 0 = 0 :=
  Circle.isCoveringMap_exp.liftPath_zero (circleTraceLoop f).toContinuousMap 0 (by simp)

theorem circleTraceAngle_endpoint_integer (f : C(Circle, Circle)) :
    ∃ n : ℤ, circleTraceAngle f 1 = (n : ℝ) * (2 * Real.pi) := by
  apply Circle.exp_eq_one.mp
  rw [circleTraceAngle_exp, (circleTraceLoop f).target]

def circleTraceWinding (f : C(Circle, Circle)) : ℤ :=
  (circleTraceAngle_endpoint_integer f).choose

theorem circleTraceWinding_period (f : C(Circle, Circle)) :
    circleTraceAngle f 1 = (circleTraceWinding f : ℝ) * (2 * Real.pi) :=
  (circleTraceAngle_endpoint_integer f).choose_spec

theorem circleTraceLoop_mul (f g : C(Circle, Circle)) (t : I) :
    circleTraceLoop (f*g) t = circleTraceLoop f t * circleTraceLoop g t := by
  change (f (positiveLoop t) * g (positiveLoop t)) * (f 1 * g 1)⁻¹ =
    (f (positiveLoop t) * (f 1)⁻¹) * (g (positiveLoop t) * (g 1)⁻¹)
  simp only [mul_inv_rev]
  ac_rfl

/-- Actual path-lift uniqueness proves additivity of the real angle lifts. -/
theorem circleTraceAngle_mul (f g : C(Circle, Circle)) :
    circleTraceAngle (f*g) = circleTraceAngle f + circleTraceAngle g := by
  symm
  apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
  constructor
  · funext t
    change Circle.exp (circleTraceAngle f t + circleTraceAngle g t) = circleTraceLoop (f*g) t
    rw [Circle.exp_add, circleTraceAngle_exp, circleTraceAngle_exp, circleTraceLoop_mul]
  · change circleTraceAngle f 0 + circleTraceAngle g 0 = 0
    rw [circleTraceAngle_zero, circleTraceAngle_zero, zero_add]

theorem circleTraceWinding_mul (f g : C(Circle, Circle)) :
    circleTraceWinding (f*g) = circleTraceWinding f + circleTraceWinding g := by
  have h := congrArg (fun L : C(I, ℝ) => L 1) (circleTraceAngle_mul f g)
  change circleTraceAngle (f*g) 1 = circleTraceAngle f 1 + circleTraceAngle g 1 at h
  rw [circleTraceWinding_period, circleTraceWinding_period, circleTraceWinding_period] at h
  apply Int.cast_injective (α := ℝ)
  push_cast
  apply mul_right_cancel₀ Real.two_pi_pos.ne'
  rw [add_mul]
  exact h

theorem circleTraceWinding_one : circleTraceWinding (1 : C(Circle, Circle)) = 0 := by
  have h := circleTraceWinding_mul (1 : C(Circle, Circle)) 1
  rw [one_mul] at h
  omega

def circleTraceWindingHom : C(Circle, Circle) →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (circleTraceWinding f)
  map_one' := circleTraceWinding_one
  map_mul' := circleTraceWinding_mul

theorem circleTraceWinding_id : circleTraceWinding (ContinuousMap.id Circle) = 1 := by
  have hl : circleTraceAngle (ContinuousMap.id Circle) = positiveLift.toContinuousMap := by
    symm
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    constructor
    · funext t
      simp [positiveLift, circleTraceLoop, positiveLoop]
    · exact positiveLift.source
  have hv : circleTraceAngle (ContinuousMap.id Circle) 1 = 2 * Real.pi := by
    rw [hl]
    exact positiveLift.target
  rw [circleTraceWinding_period] at hv
  have hh : (circleTraceWinding (ContinuousMap.id Circle) : ℝ) * (2 * Real.pi) = 1 * (2 * Real.pi) := by
    simpa only [one_mul] using hv
  have hn := mul_right_cancel₀ Real.two_pi_pos.ne' hh
  exact_mod_cast hn

theorem circleTraceWinding_zpow (f : C(Circle, Circle)) (n : ℤ) :
    circleTraceWinding (f^n) = n * circleTraceWinding f := by
  have h := congrArg Multiplicative.toAdd (circleTraceWindingHom.map_zpow f n)
  change circleTraceWinding (f^n) = n • circleTraceWinding f at h
  simpa only [zsmul_eq_mul, Int.cast_id] using h

theorem circleTraceWinding_const (c : Circle) :
    circleTraceWinding (ContinuousMap.const Circle c) = 0 := by
  have ha : circleTraceAngle (ContinuousMap.const Circle c) = 0 := by
    symm
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    constructor
    · funext t
      simp [circleTraceLoop]
    · rfl
  have h := circleTraceWinding_period (ContinuousMap.const Circle c)
  rw [ha] at h
  have hz : (circleTraceWinding (ContinuousMap.const Circle c) : ℝ) = 0 :=
    (mul_eq_zero.mp h.symm).resolve_right Real.two_pi_pos.ne'
  exact Int.cast_eq_zero.mp hz

end KnotHolonomy.Dots.Development.ChernSimonsFunctional

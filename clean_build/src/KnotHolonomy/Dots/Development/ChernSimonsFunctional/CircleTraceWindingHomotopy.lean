import KnotHolonomy.Dots.Development.ChernSimonsFunctional.CircleTraceWinding

/-! Actual winding is invariant under a genuine continuous homotopy of Circle
maps. Endpoint normalization handles a moving value at the marked source point. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Topology unitInterval
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Topology.CircleFundamentalGroup

def circleTraceLoopHomotopy {f g : C(Circle, Circle)} (H : ContinuousMap.Homotopy f g) :
    ContinuousMap.HomotopyRel (circleTraceLoop f).toContinuousMap
      (circleTraceLoop g).toContinuousMap {0,1} where
  toFun q := H (q.1,positiveLoop q.2) * (H (q.1,1))⁻¹
  continuous_toFun :=
    (H.continuous.comp (continuous_fst.prodMk (positiveLoop.continuous.comp continuous_snd))).mul
      ((H.continuous.comp (continuous_fst.prodMk continuous_const)).inv)
  map_zero_left t := by simp [circleTraceLoop]
  map_one_left t := by simp [circleTraceLoop]
  prop' t x hx := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [circleTraceLoop]

theorem circleTraceWinding_homotopy {f g : C(Circle, Circle)} (H : ContinuousMap.Homotopy f g) :
    circleTraceWinding f = circleTraceWinding g := by
  have h := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    ⟨circleTraceLoopHomotopy H⟩ 0 (by simp) (by simp)
  change circleTraceAngle f 1 = circleTraceAngle g 1 at h
  rw [circleTraceWinding_period, circleTraceWinding_period] at h
  exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ Real.two_pi_pos.ne' h)

end KnotHolonomy.Dots.Development.ChernSimonsFunctional

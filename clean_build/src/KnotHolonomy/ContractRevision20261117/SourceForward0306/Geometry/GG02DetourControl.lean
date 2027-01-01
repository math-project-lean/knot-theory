import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02Waypoint
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry

theorem nativeSegment_right_difference (x w m : Model 4) (t : ℝ) :
    nativeSegment x w t-nativeSegment x m t=t • (w-m) := by
  unfold nativeSegment
  module

theorem nativeSegment_left_difference (w m y : Model 4) (t : ℝ) :
    nativeSegment w y t-nativeSegment m y t=(1-t) • (w-m) := by
  unfold nativeSegment
  module

theorem nativeSegment_right_close (x w m : Model 4) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    dist (nativeSegment x w t) (nativeSegment x m t) ≤ dist w m := by
  rw [dist_eq_norm,nativeSegment_right_difference,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht.1,dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem nativeSegment_left_close (w m y : Model 4) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    dist (nativeSegment w y t) (nativeSegment m y t) ≤ dist w m := by
  rw [dist_eq_norm,nativeSegment_left_difference,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])

theorem nativeSegment_right_velocity (x w m : Model 4) : dist (w-x) (m-x)=dist w m := by
  simp only [dist_eq_norm]
  congr 1
  module

theorem nativeSegment_left_velocity (w m y : Model 4) : dist (y-w) (y-m)=dist w m := by
  rw [dist_eq_norm,dist_eq_norm]
  have h : (y-w)-(y-m)= -(w-m) := by module
  rw [h,norm_neg]

/-- Uniform position AND derivative control for the two smooth pieces. This
is the input to actual variable-metric length continuity, not yet that theorem. -/
theorem exists_actual_ball_detour_control (c x y m : Model 4) (r ε : ℝ)
    (hx : x∈Metric.ball c r) (hy : y∈Metric.ball c r) (hm : m∈Metric.ball c r)
    (hx0 : normalProjection x≠0) (hy0 : normalProjection y≠0) (hε : 0<ε) :
    ∃ w : Model 4, w∈Metric.ball c r ∧
      dist (w-x) (m-x)<ε ∧ dist (y-w) (y-m)<ε ∧
      (∀t∈Icc (0:ℝ) 1, nativeSegment x w t∈Metric.ball c r ∧
        normalProjection (nativeSegment x w t)≠0 ∧
        dist (nativeSegment x w t) (nativeSegment x m t)<ε) ∧
      (∀t∈Icc (0:ℝ) 1, nativeSegment w y t∈Metric.ball c r ∧
        normalProjection (nativeSegment w y t)≠0 ∧
        dist (nativeSegment w y t) (nativeSegment m y t)<ε) := by
  obtain ⟨w,hw,hwb,hfirst,hsecond⟩ := exists_actual_ball_detour c x y m r ε hx hy hm hx0 hy0 hε
  refine ⟨w,hwb,?_,?_,?_,?_⟩
  · simpa only [nativeSegment_right_velocity] using hw
  · simpa only [nativeSegment_left_velocity] using hw
  · intro t ht
    exact ⟨(hfirst t ht).1,(hfirst t ht).2,lt_of_le_of_lt (nativeSegment_right_close x w m t ht) hw⟩
  · intro t ht
    exact ⟨(hsecond t ht).1,(hsecond t ht).2,lt_of_le_of_lt (nativeSegment_left_close w m y t ht) hw⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.exists_actual_ball_detour_control

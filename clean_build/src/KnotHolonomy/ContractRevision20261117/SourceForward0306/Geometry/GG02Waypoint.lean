import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02TransversePerturbation
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry

theorem original_normalProjection_inclusion (v : Model 2) :
    normalProjection (normalInclusion v)=v := by
  ext i
  fin_cases i <;> simp [normalProjection,normalInclusion,EuclideanSpace.inner_single_left]

theorem normalDet_add_scaled (a m v : Model 2) (t : ℝ) :
    normalDet a (m+t • v)=normalDet a m+t*normalDet a v := by
  simp only [normalDet,PiLp.add_apply,PiLp.smul_apply]
  ring

theorem normalDet_swap (a b : Model 2) : normalDet a b= -normalDet b a := by
  unfold normalDet
  ring

/-- A waypoint arbitrarily near any chosen point, constructed by finite normal
perturbation; both adjoining segments avoid the original codimension-two axis. -/
theorem exists_actual_transverse_waypoint (x y m : Model 4)
    (hx : normalProjection x≠0) (hy : normalProjection y≠0) (ε : ℝ) (hε : 0<ε) :
    ∃ w : Model 4, dist w m<ε ∧
      normalDet (normalProjection x) (normalProjection w)≠0 ∧
      normalDet (normalProjection w) (normalProjection y)≠0 := by
  obtain ⟨v,hv1,hv2⟩ := exists_common_normal_transverse _ _ hx hy
  let r := ε/(‖normalInclusion v‖+1)
  have hr : 0<r := div_pos hε (by positivity)
  obtain ⟨t,ht,h1,h2⟩ := exists_small_avoiding_two_affine
    (normalDet (normalProjection x) (normalProjection m))
    (normalDet (normalProjection y) (normalProjection m))
    (normalDet (normalProjection x) v) (normalDet (normalProjection y) v) r hv1 hv2 hr
  refine ⟨m+t • normalInclusion v,?_,?_,?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    have hb : t*(‖normalInclusion v‖+1)<ε := (lt_div_iff₀ (by positivity)).mp ht.2
    nlinarith [ht.1]
  · simpa only [map_add,map_smul,original_normalProjection_inclusion,normalDet_add_scaled] using h1
  · rw [normalDet_swap]
    apply neg_ne_zero.mpr
    simpa only [map_add,map_smul,original_normalProjection_inclusion,normalDet_add_scaled] using h2

/-- Endpoint-fixed two-segment detour in the SAME actual ball. -/
theorem exists_actual_ball_detour (c x y m : Model 4) (r ε : ℝ)
    (hx : x∈Metric.ball c r) (hy : y∈Metric.ball c r) (hm : m∈Metric.ball c r)
    (hx0 : normalProjection x≠0) (hy0 : normalProjection y≠0) (hε : 0<ε) :
    ∃ w : Model 4, dist w m<ε ∧ w∈Metric.ball c r ∧
      (∀t∈Icc (0:ℝ) 1, nativeSegment x w t∈Metric.ball c r ∧ normalProjection (nativeSegment x w t)≠0) ∧
      (∀t∈Icc (0:ℝ) 1, nativeSegment w y t∈Metric.ball c r ∧ normalProjection (nativeSegment w y t)≠0) := by
  have hgap : 0<r-dist m c := sub_pos.mpr hm
  obtain ⟨w,hw,hxw,hwy⟩ := exists_actual_transverse_waypoint x y m hx0 hy0
    (min ε (r-dist m c)) (lt_min hε hgap)
  have hwm : dist w m<r-dist m c := lt_of_lt_of_le hw (min_le_right _ _)
  have hwball : w∈Metric.ball c r := by
    change dist w c<r
    linarith [dist_triangle w m c]
  refine ⟨w,lt_of_lt_of_le hw (min_le_left _ _),hwball,?_,?_⟩
  · intro t ht
    exact ⟨nativeSegment_mem_ball c x w r hx hwball t ht,nativeSegment_avoids_axis x w hxw t⟩
  · intro t ht
    exact ⟨nativeSegment_mem_ball c w y r hwball hy t ht,nativeSegment_avoids_axis w y hwy t⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.exists_actual_transverse_waypoint
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.exists_actual_ball_detour

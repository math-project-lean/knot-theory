import DG11R996DerivativeHomotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996
open KnotHolonomy.Dots.SharedGeometry

/-- The same original open coordinate window is retained. This applies to any
actual 2+2 source chart, with no sphere-specific topology. -/
theorem regular_zero_same_window_homotopy
 (H:E4→E4) (p:E4) (U:Set E4) (hU:IsOpen U) (hp:p∈U)
 (L:E4≃L[ℝ]E4) (hzero:H p=0)
 (hd:HasFDerivAt H (L:E4→L[ℝ]E4) p) :
 ∃r:ℝ,0<r ∧ ball p r⊆U ∧ ∀x:E4,x∈ball p r→x≠p→∀t:ℝ,t∈Icc (0:ℝ) 1→
 L (x-p)+t • (H x-L (x-p))≠0 := by
 have ht:HasFDerivAt (fun u:E4=>p+u) (ContinuousLinearMap.id ℝ E4) 0 :=
   (hasFDerivAt_id (0:E4)).const_add p
 have hh:HasFDerivAt (fun u:E4=>H (p+u)) (L:E4→L[ℝ]E4) 0 := by
   have hd':HasFDerivAt H (L:E4→L[ℝ]E4) (p+0):=by simpa using hd
   convert hd'.comp 0 ht using 1 <;> rfl
 obtain ⟨r,hr,hreg⟩:=derivative_straight_homotopy_nonzero (fun u=>H (p+u)) L (by simpa using hzero) hh
 obtain ⟨s,hs,hball⟩:=Metric.isOpen_iff.mp hU p hp
 refine ⟨min r s,lt_min hr hs,(ball_subset_ball (min_le_right _ _)).trans hball,?_⟩
 intro x hx hxp t hti
 have hnorm:‖x-p‖<r := (by simpa only [mem_ball,dist_eq_norm] using hx : ‖x-p‖<min r s).trans_le (min_le_left _ _)
 have hne:x-p≠0:=sub_ne_zero.mpr hxp
 have hread:p+(x-p)=x := by abel
 simpa only [hread] using hreg (x-p) hnorm hne t hti
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996

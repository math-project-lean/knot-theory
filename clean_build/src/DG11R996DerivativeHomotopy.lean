import DG11R996BaseJoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996
open KnotHolonomy.Dots.SharedGeometry

/-- A genuine invertible derivative supplies a puncture-preserving straight
homotopy to its linearization. No sphere, source atlas, or orientation premise. -/
theorem derivative_straight_homotopy_nonzero
 (h:E4→E4) (L:E4≃L[ℝ]E4) (h0:h 0=0)
 (hd:HasFDerivAt h (L:E4→L[ℝ]E4) 0) :
 ∃r:ℝ,0<r ∧ ∀x:E4,‖x‖<r→x≠0→∀t:ℝ,t∈Icc (0:ℝ) 1→
 L x+t • (h x-L x)≠0 := by
 let k:E4→E4:=fun x=>L.symm (h x)
 have hk:HasFDerivAt k (ContinuousLinearMap.id ℝ E4) 0 := by
   have hh:HasFDerivAt k ((L.symm:E4→L[ℝ]E4).comp (L:E4→L[ℝ]E4)) 0 :=
     L.symm.hasFDerivAt.comp 0 hd
   convert hh using 1
   ext u
   simp
 have hb:∀ᶠ x:E4 in 𝓝 0,‖k x-x‖≤(1/2:ℝ)*‖x‖ := by
   simpa [k,h0] using hk.isLittleO.bound (c:=(1/2:ℝ)) (by norm_num)
 obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hb
 refine ⟨r,hr,?_⟩
 intro x hx hx0 t ht heq
 have hb':‖k x-x‖≤(1/2:ℝ)*‖x‖:=hball (mem_ball_zero_iff.mpr hx)
 have he:x+t • (k x-x)=0 := by
   simpa [k] using congrArg L.symm heq
 have he':x=-(t • (k x-x)):=eq_neg_of_add_eq_zero_left he
 have hn:‖x‖≤(1/2:ℝ)*‖x‖ := calc
   ‖x‖=‖t • (k x-x)‖ := by simpa only [norm_neg] using congrArg norm he'
   _=‖t‖*‖k x-x‖ := norm_smul _ _
   _≤‖k x-x‖ := mul_le_of_le_one_left (norm_nonneg _) (by simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2)
   _≤(1/2:ℝ)*‖x‖ := hb'
 have hp:0<‖x‖:=norm_pos_iff.mpr hx0
 linarith
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996

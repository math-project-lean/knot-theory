import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
import KnotHolonomy.ContractRevision20261109.SourceCapBranchedTopology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualNormalDiskContraction (R : ℝ) (t : unitInterval) (v : ball (0:E2) R) : ball (0:E2) R :=
  ⟨(1-(t:ℝ)) • v.val,by
    simp only [mem_ball,dist_zero_right]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v.val) (by linarith [t.property.1]))
      (by simpa only [mem_ball,dist_zero_right] using v.property)⟩

theorem actualNormalDiskContraction_continuous (R : ℝ) :
    Continuous (fun tv : unitInterval × ball (0:E2) R => actualNormalDiskContraction R tv.1 tv.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def actualAxisDiskMap (n : ℕ) (p : CapSurface x) (u : capContractibleChart x d p) :
    C(ball (0:E2) (capLocalNativeRadius x d),CapFilledCarrier x d n) :=
  ⟨fun v => capFullChartMap x d n p (u,v),
    (capFullChartMap_continuous x d n p).comp (continuous_const.prodMk continuous_id)⟩

/-- Fill through the SAME native axis chart, retaining its actual q_n
projection. This is a local axis filling, not a global loop-avoidance premise. -/
def actualNativeAxisFilling (n : ℕ) (p : CapSurface x) (u : capContractibleChart x d p) :
    (actualAxisDiskMap x d n p u).Homotopy
      (ContinuousMap.const _ (capBranchInclusion x d n u.val)) where
  toFun tv := capFullChartMap x d n p (u,actualNormalDiskContraction (capLocalNativeRadius x d) tv.1 tv.2)
  continuous_toFun := (capFullChartMap_continuous x d n p).comp
    (continuous_const.prodMk (actualNormalDiskContraction_continuous (capLocalNativeRadius x d)))
  map_zero_left v := by
    change capFullChartMap x d n p (u,_)=capFullChartMap x d n p (u,v)
    congr 1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [actualNormalDiskContraction]
  map_one_left v := by
    have hv : actualNormalDiskContraction (capLocalNativeRadius x d) 1 v=
        ⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩ := by
      apply Subtype.ext
      simp [actualNormalDiskContraction]
    change capFullChartMap x d n p (u,_)=capBranchInclusion x d n u.val
    rw [hv]
    exact capFullChartMap_axis x d n p u

theorem actualNativeAxisFilling_projection (n : ℕ) (p : CapSurface x) (u : capContractibleChart x d p)
    (t : unitInterval) (v : ball (0:E2) (capLocalNativeRadius x d)) :
    capBranchedProjection x d n (actualNativeAxisFilling x d n p u (t,v))=
      capLocalNativeTube x d p (capFullLocalProductCover x d n p
        (u,actualNormalDiskContraction (capLocalNativeRadius x d) t v)) :=
  capBranchedProjection_chart x d n p _

theorem actualNormalDiskContraction_nonzero (R : ℝ) (t : unitInterval) (ht : (t:ℝ)<1)
    (v : ball (0:E2) R) (hv : v.val≠0) : (actualNormalDiskContraction R t v).val≠0 :=
  smul_ne_zero (ne_of_gt (sub_pos.mpr ht)) hv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualNativeAxisFilling
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualNativeAxisFilling_projection

import KnotHolonomy.ContractRevision20261109.SourceCurtainGlobalWedge
import KnotHolonomy.ContractRevision20261109.SourceIntrinsicClampSurfaceReadback

/-!
One actual terminal-collapse homotopy of the original whole-curtain ball
neighborhood. The base follows the original intrinsic collar clamp, the
transverse coordinate contracts, and the radius tends to min(alpha,1).
No cover or completion is assumed to admit this homotopy in this module.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainBaseHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualCapIntrinsicCollar
open SourceCurtainTrimmedBase SourceCurtainShiftedRibbon SourceCurtainShiftedRadius
open SourceCurtainPolarNeighborhood SourceCurtainGlobalWedge
open SourceIntervalClampHomotopy SourceIntrinsicCollarClamp SourceIntrinsicClampSurfaceReadback
open SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capClampCore_radius_iff (p : CapSurface x) :
    p∈capClampCore x d ↔ shiftedCapRadius x d p≤1 :=
  (capClampCore_shift_surface_iff x d p).trans (shiftedCapRadius_retained_iff x d p)

def curtainRawHomotopy (s : ClampTime) (q : CurtainGlobalPolarModel x) : CurtainGlobalPolarModel x :=
  ((capClamp x d s q.1.1,(1-(s:ℝ))*q.1.2),
    (1-(s:ℝ))*q.2+(s:ℝ)*min (shiftedCapRadius x d (capClamp x d s q.1.1)) 1)

theorem curtainRawHomotopy_continuous :
    Continuous (fun q : ClampTime × CurtainGlobalPolarModel x=>curtainRawHomotopy x d q.1 q.2) := by
  have hP : Continuous (fun q : ClampTime × CurtainGlobalPolarModel x=>capClamp x d q.1 q.2.1.1) :=
    (capClamp_continuous x d).comp (continuous_fst.prodMk continuous_snd.fst.fst)
  have ht : Continuous (fun q : ClampTime × CurtainGlobalPolarModel x=>(q.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hA : Continuous (fun q : ClampTime × CurtainGlobalPolarModel x=>
      min (shiftedCapRadius x d (capClamp x d q.1 q.2.1.1)) 1) :=
    ((shiftedCapRadius_continuous x d).comp hP).min continuous_const
  exact (hP.prodMk ((continuous_const.sub ht).mul continuous_snd.fst.snd)).prodMk
    (((continuous_const.sub ht).mul continuous_snd.snd).add (ht.mul hA))

theorem curtainRawHomotopy_mem (s : ClampTime) (q : CurtainBallParameters x d) :
    curtainRawHomotopy x d s q.val∈curtainBallParameterSet x d := by
  let p := capClamp x d s q.val.1.1
  let a := min (shiftedCapRadius x d p) 1
  have hs0 : 0≤(s:ℝ) := s.property.1
  have hs1 : (s:ℝ)≤1 := s.property.2
  have ha0 : 1/2<a := lt_min (shiftedCapRadius_gt_half x d p) (by norm_num)
  have ha1 : a≤1 := min_le_right _ _
  have hr0 := q.property.2.1
  have hr1 := q.property.2.2
  have hb0 : ‖q.val.1.2‖<curtainTrimRibbonRadius x d := by
    simpa only [Metric.mem_ball,dist_zero_right] using q.property.1.2
  have hmul : ‖(1-(s:ℝ))*q.val.1.2‖≤‖q.val.1.2‖ := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs1)]
    nlinarith [norm_nonneg q.val.1.2]
  change (p,(1-(s:ℝ))*q.val.1.2)∈curtainTrimRibbonDomain x d ∧
    1/4<(1-(s:ℝ))*q.val.2+(s:ℝ)*a ∧ (1-(s:ℝ))*q.val.2+(s:ℝ)*a≤1
  refine ⟨⟨capClamp_preserves_actual_trim x d s q.property.1.1,?_⟩,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_zero_right] using hmul.trans_lt hb0
  · by_cases hz : (s:ℝ)=0
    · simpa only [hz,sub_zero,one_mul,zero_mul,add_zero] using hr0
    · have hs : 0<(s:ℝ) := lt_of_le_of_ne hs0 (Ne.symm hz)
      have h0 := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hr0.le)
      have h1 : 0<(s:ℝ)*(a-1/4) := mul_pos hs (by linarith)
      nlinarith
  · have h0 := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hr1)
    have h1 := mul_nonneg hs0 (sub_nonneg.mpr ha1)
    nlinarith

def curtainParameterHomotopy : C(ClampTime × CurtainBallParameters x d,CurtainBallParameters x d) where
  toFun q := ⟨curtainRawHomotopy x d q.1 q.2.val,curtainRawHomotopy_mem x d q.1 q.2⟩
  continuous_toFun := ((curtainRawHomotopy_continuous x d).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem curtainParameterHomotopy_zero (q : CurtainBallParameters x d) :
    curtainParameterHomotopy x d (⟨0,by norm_num⟩,q)=q := by
  apply Subtype.ext
  simp only [curtainParameterHomotopy,ContinuousMap.coe_mk,curtainRawHomotopy,capClamp_zero,
    sub_zero,one_mul,zero_mul,add_zero,Prod.mk.eta]

theorem curtainParameterHomotopy_endpoint_divisor (q : CurtainBallParameters x d) :
    ((curtainBallCoordinates x d).symm
      (curtainParameterHomotopy x d (⟨1,by norm_num⟩,q))).val.val∈sourceCapDivisor x d := by
  apply (curtainBallCoordinates_divisor_iff x d _).mpr
  have hA : shiftedCapRadius x d (capClamp x d ⟨1,by norm_num⟩ q.val.1.1)≤1 :=
    (capClampCore_radius_iff x d _).mp (capClamp_endpoint_core x d _)
  simp only [curtainParameterHomotopy,ContinuousMap.coe_mk,curtainRawHomotopy,sub_self,
    zero_mul,one_mul,zero_add,min_eq_left hA]
  simp

theorem curtainParameterHomotopy_fixed_divisor (s : ClampTime) (q : CurtainBallParameters x d)
    (hq : ((curtainBallCoordinates x d).symm q).val.val∈sourceCapDivisor x d) :
    curtainParameterHomotopy x d (s,q)=q := by
  have hz := (curtainBallCoordinates_divisor_iff x d q).mp hq
  have hA : shiftedCapRadius x d q.val.1.1≤1 := hz.2 ▸ q.property.2.2
  have hc := capClamp_fixed_core x d s q.val.1.1 ((capClampCore_radius_iff x d _).mpr hA)
  apply Subtype.ext
  change ((capClamp x d s q.val.1.1,(1-(s:ℝ))*q.val.1.2),
    (1-(s:ℝ))*q.val.2+(s:ℝ)*min (shiftedCapRadius x d (capClamp x d s q.val.1.1)) 1)=q.val
  rw [hc,min_eq_left hA]
  apply Prod.ext
  · exact Prod.ext rfl (by rw [hz.1,mul_zero])
  · rw [hz.2]
    ring

def curtainBaseHomotopy : C(ClampTime × curtainBallNeighborhood x d,curtainBallNeighborhood x d) :=
  ⟨fun q=>(curtainBallCoordinates x d).symm
      (curtainParameterHomotopy x d (q.1,curtainBallCoordinates x d q.2)),
    (curtainBallCoordinates x d).symm.continuous.comp
      ((curtainParameterHomotopy x d).continuous.comp
        (continuous_fst.prodMk ((curtainBallCoordinates x d).continuous.comp continuous_snd)))⟩

theorem curtainBaseHomotopy_zero (y : curtainBallNeighborhood x d) :
    curtainBaseHomotopy x d (⟨0,by norm_num⟩,y)=y := by
  change (curtainBallCoordinates x d).symm
    (curtainParameterHomotopy x d (⟨0,by norm_num⟩,curtainBallCoordinates x d y))=y
  rw [curtainParameterHomotopy_zero,(curtainBallCoordinates x d).symm_apply_apply]

theorem curtainBaseHomotopy_endpoint_divisor (y : curtainBallNeighborhood x d) :
    (curtainBaseHomotopy x d (⟨1,by norm_num⟩,y)).val.val∈sourceCapDivisor x d :=
  curtainParameterHomotopy_endpoint_divisor x d (curtainBallCoordinates x d y)

theorem curtainBaseHomotopy_fixed_divisor (s : ClampTime) (y : curtainBallNeighborhood x d)
    (hy : y.val.val∈sourceCapDivisor x d) : curtainBaseHomotopy x d (s,y)=y := by
  change (curtainBallCoordinates x d).symm
    (curtainParameterHomotopy x d (s,curtainBallCoordinates x d y))=y
  have hq : ((curtainBallCoordinates x d).symm (curtainBallCoordinates x d y)).val.val∈
      sourceCapDivisor x d := by rwa [(curtainBallCoordinates x d).symm_apply_apply]
  rw [curtainParameterHomotopy_fixed_divisor x d s _ hq,(curtainBallCoordinates x d).symm_apply_apply]

/-- Actual endpoint parameter readback through the SAME cap embedding. -/
def curtainEndpointParameter : C(curtainBallNeighborhood x d,CapSurface x) where
  toFun y := (capParameterCoordinates x d).symm
    ⟨(curtainBaseHomotopy x d (⟨1,by norm_num⟩,y)).val.val,curtainBaseHomotopy_endpoint_divisor x d y⟩
  continuous_toFun := by
    have h : Continuous (fun y : curtainBallNeighborhood x d=>
        (curtainBaseHomotopy x d ((⟨1,by norm_num⟩:ClampTime),y)).val.val) :=
      (continuous_subtype_val.comp continuous_subtype_val).comp
        ((curtainBaseHomotopy x d).continuous.comp (continuous_const.prodMk continuous_id))
    exact (capParameterCoordinates x d).symm.continuous.comp
      (h.subtype_mk (curtainBaseHomotopy_endpoint_divisor x d))

theorem curtainEndpointParameter_value (y : curtainBallNeighborhood x d) :
    (sourceCap x d).map (curtainEndpointParameter x d y)=
      (curtainBaseHomotopy x d (⟨1,by norm_num⟩,y)).val.val :=
  congrArg Subtype.val ((capParameterCoordinates x d).apply_symm_apply
    ⟨(curtainBaseHomotopy x d (⟨1,by norm_num⟩,y)).val.val,curtainBaseHomotopy_endpoint_divisor x d y⟩)

theorem curtainEndpointParameter_axis (p : CapSurface x) (y : curtainBallNeighborhood x d)
    (hy : y.val.val=(sourceCap x d).map p) : curtainEndpointParameter x d y=p := by
  apply (sourceCap x d).map.isEmbedding.injective
  rw [curtainEndpointParameter_value,curtainBaseHomotopy_fixed_divisor x d _ y (by rw [hy];exact ⟨p,rfl⟩)]
  exact hy

#print axioms curtainBaseHomotopy
#print axioms curtainBaseHomotopy_fixed_divisor
#print axioms curtainEndpointParameter_value
end KnotHolonomy.ContractRevision20261109.SourceCurtainBaseHomotopy

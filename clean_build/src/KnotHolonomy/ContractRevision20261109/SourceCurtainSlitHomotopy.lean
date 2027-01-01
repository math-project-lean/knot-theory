import KnotHolonomy.ContractRevision20261109.SourceCurtainBaseRetraction

/-!
An explicit homotopy within the actual slit part of the whole-curtain
neighborhood. It moves to radius 1/3 while applying the same intrinsic
clamp. The genuine whole cut is avoided at EVERY time, including time1.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainSlitHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain
open SourceCurtainTrimmedBase SourceCurtainShiftedRibbon SourceCurtainShiftedRadius
open SourceCurtainPolarNeighborhood SourceCurtainGlobalWedge SourceCurtainBaseHomotopy SourceCurtainBaseRetraction
open SourceIntervalClampHomotopy SourceIntrinsicCollarClamp SourceIntrinsicClampSurfaceReadback

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def curtainSlitRaw (s : ClampTime) (q : CurtainGlobalPolarModel x) : CurtainGlobalPolarModel x :=
  ((capClamp x d s q.1.1,(1-(s:ℝ))*q.1.2),(1-(s:ℝ))*q.2+(s:ℝ)/3)

theorem curtainSlitRaw_continuous :
    Continuous (fun q : ClampTime × CurtainGlobalPolarModel x=>curtainSlitRaw x d q.1 q.2) := by
  have hP : Continuous (fun q : ClampTime × CurtainGlobalPolarModel x=>capClamp x d q.1 q.2.1.1) :=
    (capClamp_continuous x d).comp (continuous_fst.prodMk continuous_snd.fst.fst)
  have ht : Continuous (fun q : ClampTime × CurtainGlobalPolarModel x=>(q.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (hP.prodMk ((continuous_const.sub ht).mul continuous_snd.fst.snd)).prodMk
    (((continuous_const.sub ht).mul continuous_snd.snd).add (ht.div_const 3))

theorem curtainSlitRaw_mem (s : ClampTime) (q : CurtainBallParameters x d) :
    curtainSlitRaw x d s q.val∈curtainBallParameterSet x d := by
  have hs0 : 0≤(s:ℝ) := s.property.1
  have hs1 : (s:ℝ)≤1 := s.property.2
  have hr0 := q.property.2.1
  have hr1 := q.property.2.2
  have hb0 : ‖q.val.1.2‖<curtainTrimRibbonRadius x d := by
    simpa only [Metric.mem_ball,dist_zero_right] using q.property.1.2
  have hmul : ‖(1-(s:ℝ))*q.val.1.2‖≤‖q.val.1.2‖ := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs1)]
    nlinarith [norm_nonneg q.val.1.2]
  change (capClamp x d s q.val.1.1,(1-(s:ℝ))*q.val.1.2)∈curtainTrimRibbonDomain x d ∧
    1/4<(1-(s:ℝ))*q.val.2+(s:ℝ)/3 ∧ (1-(s:ℝ))*q.val.2+(s:ℝ)/3≤1
  refine ⟨⟨capClamp_preserves_actual_trim x d s q.property.1.1,?_⟩,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_zero_right] using hmul.trans_lt hb0
  · by_cases hz : (s:ℝ)=0
    · simpa only [hz,sub_zero,one_mul,zero_div,add_zero] using hr0
    · have hs : 0<(s:ℝ) := lt_of_le_of_ne hs0 (Ne.symm hz)
      have h0 := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hr0.le)
      nlinarith
  · have h0 := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hr1)
    nlinarith

def curtainSlitParameterHomotopy : C(ClampTime × CurtainBallParameters x d,CurtainBallParameters x d) where
  toFun q := ⟨curtainSlitRaw x d q.1 q.2.val,curtainSlitRaw_mem x d q.1 q.2⟩
  continuous_toFun := ((curtainSlitRaw_continuous x d).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem curtainSlitParameterHomotopy_zero (q : CurtainBallParameters x d) :
    curtainSlitParameterHomotopy x d (⟨0,by norm_num⟩,q)=q := by
  apply Subtype.ext
  simp only [curtainSlitParameterHomotopy,ContinuousMap.coe_mk,curtainSlitRaw,capClamp_zero,
    sub_zero,one_mul,zero_div,add_zero,Prod.mk.eta]

theorem curtainSlitParameterHomotopy_stays_slit (s : ClampTime) (q : CurtainBallParameters x d)
    (hq : ((curtainBallCoordinates x d).symm q).val.val∉sourceRadialCurtain x d) :
    ((curtainBallCoordinates x d).symm (curtainSlitParameterHomotopy x d (s,q))).val.val∉
      sourceRadialCurtain x d := by
  apply (curtainBallCoordinates_slit_iff x d _).mpr
  by_cases hs : (s:ℝ)=1
  · right
    change (1-(s:ℝ))*q.val.2+(s:ℝ)/3<shiftedCapRadius x d (capClamp x d s q.val.1.1)
    rw [hs]
    have hA := shiftedCapRadius_gt_half x d (capClamp x d s q.val.1.1)
    norm_num only [sub_self,zero_mul,zero_add]
    linarith
  · have hslt : (s:ℝ)<1 := lt_of_le_of_ne s.property.2 hs
    have hspos : 0<1-(s:ℝ) := sub_pos.mpr hslt
    have hn := (curtainBallCoordinates_slit_iff x d q).mp hq
    by_cases hc : q.val.1.1∈capClampCore x d
    · have hP := capClamp_fixed_core x d s q.val.1.1 hc
      rcases hn with hb|hr
      · left
        exact mul_ne_zero hspos.ne' hb
      · right
        change (1-(s:ℝ))*q.val.2+(s:ℝ)/3<shiftedCapRadius x d (capClamp x d s q.val.1.1)
        rw [hP]
        have hA := shiftedCapRadius_gt_half x d q.val.1.1
        have h0 := mul_pos hspos (sub_pos.mpr hr)
        have h1 := mul_nonneg s.property.1 (show 0≤shiftedCapRadius x d q.val.1.1-1/3 by linarith)
        nlinarith
    · right
      have hA : 1<shiftedCapRadius x d q.val.1.1 :=
        not_le.mp (fun h=>hc ((capClampCore_radius_iff x d _).mpr h))
      exact lt_of_le_of_lt (curtainSlitParameterHomotopy x d (s,q)).property.2.2
        (capClamp_strict_radius x d s hslt q.val.1.1 hA)

#print axioms curtainSlitRaw_mem
#print axioms curtainSlitParameterHomotopy_stays_slit
end KnotHolonomy.ContractRevision20261109.SourceCurtainSlitHomotopy

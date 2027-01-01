import KnotHolonomy.ContractRevision20261109.SourceCurtainSlitHomotopy

/-!
The literal slit part of the actual whole-curtain neighborhood retracts
onto a radius-1/3 copy of the SAME original CapSurface. The endpoint
parameter is the same one used by the terminal cap homotopy.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainSlitBaseRetraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualSphereBoundaryExtension SourceSphereBoundaryShift
open SourceCurtainTrimmedBase SourceCurtainShiftedRibbon SourceCurtainShiftedRadius
open SourceCurtainPolarNeighborhood SourceCurtainGlobalWedge SourceCurtainBaseHomotopy SourceCurtainSlitHomotopy
open SourceIntervalClampHomotopy SourceIntrinsicCollarClamp SourceIntrinsicClampSurfaceReadback
open SeifertRadialPushIn (unitDirection unitDirection_smul_sphere norm_smul_sphere
  smul_sphere_ne_zero ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def curtainSlitBaseSet : Set (curtainBallNeighborhood x d) :=
  {y | y.val.val∉sourceRadialCurtain x d}

abbrev CurtainSlitBase := curtainSlitBaseSet x d

def curtainSlitBallRaw : C(ClampTime × curtainBallNeighborhood x d,curtainBallNeighborhood x d) :=
  ⟨fun q=>(curtainBallCoordinates x d).symm
      (curtainSlitParameterHomotopy x d (q.1,curtainBallCoordinates x d q.2)),
    (curtainBallCoordinates x d).symm.continuous.comp
      ((curtainSlitParameterHomotopy x d).continuous.comp
        (continuous_fst.prodMk ((curtainBallCoordinates x d).continuous.comp continuous_snd)))⟩

theorem curtainSlitBallRaw_stays (s : ClampTime) (y : CurtainSlitBase x d) :
    curtainSlitBallRaw x d (s,y.val)∈curtainSlitBaseSet x d := by
  have hq : ((curtainBallCoordinates x d).symm (curtainBallCoordinates x d y.val)).val.val∉
      sourceRadialCurtain x d := by
    rw [(curtainBallCoordinates x d).symm_apply_apply]
    exact y.property
  exact curtainSlitParameterHomotopy_stays_slit x d s (curtainBallCoordinates x d y.val) hq

def curtainSlitBallHomotopy : C(ClampTime × CurtainSlitBase x d,CurtainSlitBase x d) where
  toFun q := ⟨curtainSlitBallRaw x d (q.1,q.2.val),curtainSlitBallRaw_stays x d q.1 q.2⟩
  continuous_toFun := ((curtainSlitBallRaw x d).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

def curtainInnerSectionPoint (p : CapSurface x) : E4 := (1/3:ℝ) • (sourceCapSphereEmbedding x d p:E4)

theorem curtainInnerSectionPoint_continuous : Continuous (curtainInnerSectionPoint x d) := by
  unfold curtainInnerSectionPoint
  exact (continuous_const : Continuous (fun _ : CapSurface x=>(1/3:ℝ))).smul
    (continuous_subtype_val.comp (sourceCapSphereEmbedding x d).contMDiff.continuous)

theorem curtainInnerSectionPoint_ball (p : CapSurface x) : curtainInnerSectionPoint x d p∈closedBall (0:E4) 1 := by
  apply mem_closedBall_zero_iff.mpr
  rw [curtainInnerSectionPoint,norm_smul_sphere _ (by norm_num : (0:ℝ)<1/3)]
  norm_num

theorem curtainInnerSectionPoint_neighborhood (p : CapSurface x) :
    curtainInnerSectionPoint x d p∈curtainAmbientNeighborhood x d := by
  refine ⟨⟨smul_sphere_ne_zero _ (by norm_num : (0:ℝ)<1/3) _,?_⟩,?_⟩
  · change unitDirection ((1/3:ℝ) • (sourceCapSphereEmbedding x d p:E4))∈
      (shiftedRibbonHomeomorph x d).target
    rw [unitDirection_smul_sphere _ (by norm_num : (0:ℝ)<1/3)]
    exact shiftedRibbonHomeomorph_contains_original_surface x d (mem_range_self p)
  · change 1/4<‖(1/3:ℝ) • (sourceCapSphereEmbedding x d p:E4)‖
    rw [norm_smul_sphere _ (by norm_num : (0:ℝ)<1/3)]
    norm_num

theorem curtainInnerSectionPoint_slit (p : CapSurface x) :
    curtainInnerSectionPoint x d p∉sourceRadialCurtain x d := by
  intro h
  obtain ⟨q,r,hl,hu,he⟩ := (sourceRadialCurtain_mem_iff x d _).mp h
  have hn := congrArg norm he
  change ‖r • (sourceCapSphereEmbedding x d q:E4)‖=‖(1/3:ℝ) • (sourceCapSphereEmbedding x d p:E4)‖ at hn
  rw [norm_smul_sphere _ ((capRadialScale_pos x d q).trans_le hl),
    norm_smul_sphere _ (by norm_num : (0:ℝ)<1/3)] at hn
  have hs := (capRadialScale_bounds x d q).1
  linarith

def curtainSlitSection : C(CapSurface x,CurtainSlitBase x d) where
  toFun p := ⟨⟨⟨curtainInnerSectionPoint x d p,curtainInnerSectionPoint_ball x d p⟩,
    curtainInnerSectionPoint_neighborhood x d p⟩,curtainInnerSectionPoint_slit x d p⟩
  continuous_toFun := (((curtainInnerSectionPoint_continuous x d).subtype_mk _).subtype_mk _).subtype_mk _

theorem curtainSlitSection_value (p : CapSurface x) :
    (curtainSlitSection x d p).val.val.val=curtainInnerSectionPoint x d p := rfl

theorem curtainSlitSection_coordinates (p : CapSurface x) :
    (curtainBallCoordinates x d (curtainSlitSection x d p).val).val=
      ((shiftedOriginalParameter x d p,0),(1/3:ℝ)) :=
  curtainGlobalPolar_curtain_parameter x d p _ (by norm_num)

theorem curtainEndpointParameter_direction (y : curtainBallNeighborhood x d) :
    sourceCapSphereEmbedding x d (curtainEndpointParameter x d y)=
      sphereBoundaryShift x d (sourceCapSphereEmbedding x d
        (capClamp x d ⟨1,by norm_num⟩ (curtainBallCoordinates x d y).val.1.1)) := by
  let p := (curtainBallCoordinates x d y).val.1.1
  have hA : shiftedCapRadius x d (capClamp x d ⟨1,by norm_num⟩ p)≤1 :=
    (capClampCore_radius_iff x d _).mp (capClamp_endpoint_core x d p)
  have h := curtainEndpointParameter_value x d y
  change (sourceCap x d).map (curtainEndpointParameter x d y)=
    ((curtainBallCoordinates x d).symm
      (curtainParameterHomotopy x d (⟨1,by norm_num⟩,curtainBallCoordinates x d y))).val.val at h
  rw [curtainBallCoordinates_inverse_value] at h
  change (sourceCap x d).map (curtainEndpointParameter x d y)=
    ((1-(1:ℝ))*(curtainBallCoordinates x d y).val.2+
      (1:ℝ)*min (shiftedCapRadius x d (capClamp x d ⟨1,by norm_num⟩ p)) 1) •
      (shiftedRibbonHomeomorph x d (capClamp x d ⟨1,by norm_num⟩ p,
        (1-(1:ℝ))*(curtainBallCoordinates x d y).val.1.2):E4) at h
  simp only [sub_self,zero_mul,one_mul,zero_add,min_eq_left hA,shiftedRibbonHomeomorph_zero] at h
  have hd := congrArg unitDirection h
  rw [unitDirection_sourceCap,unitDirection_smul_sphere _
    (lt_trans (by norm_num : (0:ℝ)<1/2) (shiftedCapRadius_gt_half x d _))] at hd
  exact hd

def curtainSlitRetraction : C(CurtainSlitBase x d,CapSurface x) :=
  (curtainEndpointParameter x d).comp (ContinuousMap.subtypeVal (curtainSlitBaseSet x d))

theorem curtainSlitRetraction_section (p : CapSurface x) :
    curtainSlitRetraction x d (curtainSlitSection x d p)=p := by
  apply (sourceCapSphereEmbedding x d).isEmbedding.injective
  change sourceCapSphereEmbedding x d (curtainEndpointParameter x d (curtainSlitSection x d p).val)=_
  rw [curtainEndpointParameter_direction,curtainSlitSection_coordinates,capClamp_fixed_shifted,
    shiftedOriginalParameter_shift_value]

theorem curtainSlitBallHomotopy_zero (y : CurtainSlitBase x d) :
    curtainSlitBallHomotopy x d (⟨0,by norm_num⟩,y)=y := by
  apply Subtype.ext
  change (curtainBallCoordinates x d).symm
    (curtainSlitParameterHomotopy x d (⟨0,by norm_num⟩,curtainBallCoordinates x d y.val))=y.val
  rw [curtainSlitParameterHomotopy_zero,(curtainBallCoordinates x d).symm_apply_apply]

theorem curtainSlitBallHomotopy_one (y : CurtainSlitBase x d) :
    curtainSlitBallHomotopy x d (⟨1,by norm_num⟩,y)=
      curtainSlitSection x d (curtainSlitRetraction x d y) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change ((curtainBallCoordinates x d).symm
    (curtainSlitParameterHomotopy x d (⟨1,by norm_num⟩,curtainBallCoordinates x d y.val))).val.val=
      (1/3:ℝ) • (sourceCapSphereEmbedding x d (curtainEndpointParameter x d y.val):E4)
  rw [curtainBallCoordinates_inverse_value,curtainEndpointParameter_direction]
  change ((1-(1:ℝ))*(curtainBallCoordinates x d y.val).val.2+(1:ℝ)/3) •
    (shiftedRibbonHomeomorph x d (capClamp x d ⟨1,by norm_num⟩ (curtainBallCoordinates x d y.val).val.1.1,
      (1-(1:ℝ))*(curtainBallCoordinates x d y.val).val.1.2):E4)=_
  simp only [sub_self,zero_mul,zero_add,shiftedRibbonHomeomorph_zero]

def curtainSlitContraction : (ContinuousMap.id (CurtainSlitBase x d)).Homotopy
    ((curtainSlitSection x d).comp (curtainSlitRetraction x d)) where
  toFun := curtainSlitBallHomotopy x d
  continuous_toFun := (curtainSlitBallHomotopy x d).continuous
  map_zero_left := curtainSlitBallHomotopy_zero x d
  map_one_left := curtainSlitBallHomotopy_one x d

def curtainSlitBaseHomotopyEquivCap : ContinuousMap.HomotopyEquiv (CurtainSlitBase x d) (CapSurface x) where
  toFun := curtainSlitRetraction x d
  invFun := curtainSlitSection x d
  left_inv := ⟨(curtainSlitContraction x d).symm⟩
  right_inv := by
    have he : (curtainSlitRetraction x d).comp (curtainSlitSection x d)=ContinuousMap.id (CapSurface x) :=
      ContinuousMap.ext (curtainSlitRetraction_section x d)
    rw [he]

#print axioms curtainSlitSection
#print axioms curtainSlitRetraction_section
#print axioms curtainSlitBaseHomotopyEquivCap
end KnotHolonomy.ContractRevision20261109.SourceCurtainSlitBaseRetraction

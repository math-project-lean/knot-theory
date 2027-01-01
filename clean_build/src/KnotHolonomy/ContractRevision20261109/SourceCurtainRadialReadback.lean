import KnotHolonomy.ContractRevision20261109.SourceCurtainFilledHomotopy

/-! The SAME actual retraction reads every positive original radial ray as its
original cap parameter. This identifies later physical middle-loop maps exactly.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCurtainRadialReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain
open SourceCurtainShiftedRibbon SourceCurtainShiftedRadius SourceCurtainPolarNeighborhood
open SourceCurtainBaseHomotopy SourceCurtainFilledOpenCover SourceCurtainFilledHomotopy
open SourceIntervalClampHomotopy SourceIntrinsicCollarClamp SourceIntrinsicClampSurfaceReadback
open SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem curtainParameterHomotopy_endpoint_value (q : CurtainBallParameters x d) :
    (curtainParameterHomotopy x d (⟨1,by norm_num⟩,q)).val=
      ((capClamp x d ⟨1,by norm_num⟩ q.val.1.1,0),
        shiftedCapRadius x d (capClamp x d ⟨1,by norm_num⟩ q.val.1.1)) := by
  have hA : shiftedCapRadius x d (capClamp x d ⟨1,by norm_num⟩ q.val.1.1)≤1 :=
    (capClampCore_radius_iff x d _).mp (capClamp_endpoint_core x d _)
  simp only [curtainParameterHomotopy,ContinuousMap.coe_mk,curtainRawHomotopy,
    sub_self,zero_mul,one_mul,zero_add,min_eq_left hA]

theorem curtainParameterHomotopy_original_ray (q : CurtainBallParameters x d)
    (p : CapSurface x) (hq : q.val.1=(shiftedOriginalParameter x d p,0)) :
    (curtainParameterHomotopy x d (⟨1,by norm_num⟩,q)).val=
      ((shiftedOriginalParameter x d p,0),capRadialScale x d p) := by
  rw [curtainParameterHomotopy_endpoint_value,hq,capClamp_fixed_shifted]
  rw [shiftedCapRadius_matches_original x d _ p (shiftedOriginalParameter_shift_value x d p)]

theorem curtainEndpointParameter_original_ray (p : CapSurface x) (r : ℝ) (hr : 0<r)
    (y : curtainBallNeighborhood x d)
    (hy : y.val.val=r • (sourceCapSphereEmbedding x d p:E4)) :
    curtainEndpointParameter x d y=p := by
  have hcoord : (curtainBallCoordinates x d y).val=((shiftedOriginalParameter x d p,0),r) := by
    change curtainGlobalPolar x d y.val.val=_
    rw [hy]
    exact curtainGlobalPolar_curtain_parameter x d p r hr
  have hpoint := curtainParameterHomotopy_original_ray x d (curtainBallCoordinates x d y) p
    (congrArg Prod.fst hcoord)
  apply (sourceCap x d).isClosedEmbedding.injective
  rw [curtainEndpointParameter_value]
  change ((curtainBallCoordinates x d).symm
    (curtainParameterHomotopy x d (⟨1,by norm_num⟩,curtainBallCoordinates x d y))).val.val=
      (sourceCap x d).map p
  rw [curtainBallCoordinates_inverse_value,hpoint,shiftedRibbonHomeomorph_original_parameter]
  exact ((sourceCap x d).formula p).symm

theorem curtainFilledRetraction_original_ray (n : ℕ) (p : CapSurface x) (r : ℝ) (hr : 0<r)
    (z : curtainFilledNeighborhood x d n)
    (hz : (capBranchedProjection x d n z.val).val=r • (sourceCapSphereEmbedding x d p:E4)) :
    curtainFilledRetraction x d n z=p := by
  rw [curtainFilledRetraction_base]
  exact curtainEndpointParameter_original_ray x d p r hr (curtainFilledBase x d n z) hz

#print axioms curtainEndpointParameter_original_ray
#print axioms curtainFilledRetraction_original_ray
end KnotHolonomy.ContractRevision20261109.SourceCurtainRadialReadback

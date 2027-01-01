import KnotHolonomy.ContractRevision20261109.SourceCurtainBaseHomotopy
import KnotHolonomy.ContractRevision20261109.SourceIntervalClampStrict

/-!
The actual terminal homotopy stays in the complement of the SAME divisor
at every time <1. This supplies the geometric hypothesis needed for a
covering-homotopy lift; it is not an added input assumption.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainBaseRetraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryCoordinates SourceActualCapIntrinsicCollar
open SourceCurtainTrimmedBase SourceCurtainShiftedRibbon SourceCurtainShiftedRadius
open SourceCurtainPolarNeighborhood SourceCurtainGlobalWedge SourceCurtainBaseHomotopy
open SourceIntervalClampHomotopy SourceIntervalClampStrict SourceIntrinsicCollarClamp

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capClamp_strict_noncore (s : ClampTime) (hs : s.val<1) (p : CapSurface x)
    (hp : p∉capClampCore x d) : capClamp x d s p∉capClampCore x d := by
  have hpO : p∈capInitialOpenCollar x d (capClampThreshold x d) := not_not.mp hp
  have hi : p∈capIntrinsicCollarRegion x d :=
    ⟨hpO.1,hpO.2.trans (capClampThreshold_lt_collar x d)⟩
  let q := capIntrinsicCollarInverse x d p
  have hq : q.2.val<capCollarWidth x d := (capIntrinsicCollar x d).map_target hi
  have he : capCollarParameter x d q=p := capIntrinsicCollarInverse_right x d p hi
  have ht : q.2.val<capClampThreshold x d :=
    (capInitialOpenCollar_parameter_iff x d _ q).mp (he.symm ▸ hpO)
  have hnew : (capCoordinateClamp x d s q).2.val<capClampThreshold x d :=
    coordinateClamp_strict_initial Circle _ _ (capClampThreshold_lt_collar x d).le s hs q ht
  have hopen : capClamp x d s p∈capInitialOpenCollar x d (capClampThreshold x d) := by
    rw [←he,capClamp_source x d s q hq,capInitialOpenCollar_parameter_iff]
    exact hnew
  exact fun hc=>hc hopen

theorem capClamp_strict_radius (s : ClampTime) (hs : s.val<1) (p : CapSurface x)
    (hp : 1<shiftedCapRadius x d p) : 1<shiftedCapRadius x d (capClamp x d s p) := by
  have hn : p∉capClampCore x d := fun h=>(not_le_of_gt hp) ((capClampCore_radius_iff x d p).mp h)
  exact not_le.mp (fun h=>capClamp_strict_noncore x d s hs p hn
    ((capClampCore_radius_iff x d _).mpr h))

theorem curtainParameterHomotopy_complement (s : ClampTime) (hs : s.val<1)
    (q : CurtainBallParameters x d)
    (hq : ((curtainBallCoordinates x d).symm q).val.val∉sourceCapDivisor x d) :
    ((curtainBallCoordinates x d).symm (curtainParameterHomotopy x d (s,q))).val.val∉
      sourceCapDivisor x d := by
  intro hnew
  have hz := (curtainBallCoordinates_divisor_iff x d (curtainParameterHomotopy x d (s,q))).mp hnew
  have hsne : 1-(s:ℝ)≠0 := (sub_pos.mpr hs).ne'
  have hb : q.val.1.2=0 := (mul_eq_zero.mp hz.1).resolve_left hsne
  by_cases hc : q.val.1.1∈capClampCore x d
  · have hA := (capClampCore_radius_iff x d _).mp hc
    have hp := capClamp_fixed_core x d s q.val.1.1 hc
    have hr : (1-(s:ℝ))*q.val.2+(s:ℝ)*shiftedCapRadius x d q.val.1.1=
        shiftedCapRadius x d q.val.1.1 := by
      simpa only [curtainParameterHomotopy,ContinuousMap.coe_mk,curtainRawHomotopy,hp,min_eq_left hA] using hz.2
    have hmul : (1-(s:ℝ))*(q.val.2-shiftedCapRadius x d q.val.1.1)=0 := by nlinarith
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsne)
    exact hq ((curtainBallCoordinates_divisor_iff x d q).mpr ⟨hb,heq⟩)
  · have hA : 1<shiftedCapRadius x d q.val.1.1 :=
      not_le.mp (fun h=>hc ((capClampCore_radius_iff x d _).mpr h))
    have hnewA := capClamp_strict_radius x d s hs q.val.1.1 hA
    have hr := (curtainParameterHomotopy x d (s,q)).property.2.2
    rw [hz.2] at hr
    exact (not_le_of_gt hnewA) hr

theorem curtainBaseHomotopy_complement (s : ClampTime) (hs : s.val<1)
    (y : curtainBallNeighborhood x d) (hy : y.val.val∉sourceCapDivisor x d) :
    (curtainBaseHomotopy x d (s,y)).val.val∉sourceCapDivisor x d := by
  have hq : ((curtainBallCoordinates x d).symm (curtainBallCoordinates x d y)).val.val∉
      sourceCapDivisor x d := by rwa [(curtainBallCoordinates x d).symm_apply_apply]
  exact curtainParameterHomotopy_complement x d s hs (curtainBallCoordinates x d y) hq

#print axioms capClamp_strict_radius
#print axioms curtainParameterHomotopy_complement
#print axioms curtainBaseHomotopy_complement
end KnotHolonomy.ContractRevision20261109.SourceCurtainBaseRetraction

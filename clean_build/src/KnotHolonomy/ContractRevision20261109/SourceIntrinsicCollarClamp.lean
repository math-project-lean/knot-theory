import KnotHolonomy.ContractRevision20261109.SourceCurtainShiftedRibbon
import KnotHolonomy.ContractRevision20261109.SourceCompactChartFamily
import KnotHolonomy.ContractRevision20261109.SourceIntervalClampHomotopy

/-!
Actual continuous collar clamp on the SAME original CapSurface. Its support
is compactly contained in the original intrinsic collar; it preserves the
actual open trimmed base and retracts onto the complement of the exact
initial open collar. The separate next readback identifies that endpoint
set with the original sphere shift's preimage of the original surface.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceIntrinsicCollarClamp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapBoundaryCoordinates SourceActualCapBallTube
open SourceActualCapIntrinsicCollar SourceSphereBoundaryUniformTube SourceSphereBoundarySurfacePair
open SourceSphereBoundaryShift SourceCurtainTrimmedBase SourceCurtainShiftedRibbon
open SourceCompactChartFamily SourceIntervalClampHomotopy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capClampThreshold : ℝ := sphereBoundaryShiftRadius x d/4

theorem capClampThreshold_pos : 0<capClampThreshold x d :=
  div_pos (sphereBoundaryShiftRadius_pos x d) (by norm_num)

theorem capClampThreshold_lt_collar : capClampThreshold x d<capCollarWidth x d := by
  have h1 := sphereBoundaryShiftRadius_lt x d
  have h2 := boundarySurfacePairWidth_lt x d
  have h3 := boundaryRibbonWidth_lt_collar x d
  unfold capClampThreshold
  linarith [sphereBoundaryShiftRadius_pos x d]

def capCoordinateClamp (s : ClampTime) : CapCollarSource x d→CapCollarSource x d :=
  coordinateClamp Circle (capCollarWidth x d) (capClampThreshold x d)
    (capClampThreshold_lt_collar x d).le s

def capClampCoordinateSupport : Set (CapCollarSource x d) := {q | q.2.val≤capClampThreshold x d}

theorem capClampCoordinateSupport_isCompact : IsCompact (capClampCoordinateSupport x d) :=
  (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd)).isCompact

theorem capClampCoordinateSupport_source :
    capClampCoordinateSupport x d⊆(capIntrinsicCollar x d).source := by
  intro q hq
  exact lt_of_le_of_lt hq (capClampThreshold_lt_collar x d)

theorem capCoordinateClamp_fixed (s : ClampTime) (q : CapCollarSource x d)
    (hq : q∉capClampCoordinateSupport x d) : capCoordinateClamp x d s q=q :=
  coordinateClamp_fixed Circle _ _ _ s q (not_le.mp hq).le

theorem capCoordinateClamp_source (s : ClampTime) :
    MapsTo (capCoordinateClamp x d s) (capIntrinsicCollar x d).source (capIntrinsicCollar x d).source := by
  intro q hq
  exact clampInterval_lt (capClampThreshold_lt_collar x d) s q.2 hq

def capClamp (s : ClampTime) (p : CapSurface x) : CapSurface x :=
  chartMapFamily (capIntrinsicCollar x d).toOpenPartialHomeomorph (capCoordinateClamp x d) s p

theorem capClamp_continuous : Continuous (fun q : ClampTime×CapSurface x=>capClamp x d q.1 q.2) :=
  chartMapFamily_continuous (capIntrinsicCollar x d).toOpenPartialHomeomorph _
    (coordinateClamp_continuous Circle _ _ _) (capClampCoordinateSupport x d)
    (capClampCoordinateSupport_isCompact x d) (capClampCoordinateSupport_source x d)
    (capCoordinateClamp_fixed x d) (capCoordinateClamp_source x d)

theorem capClamp_source (s : ClampTime) (q : CapCollarSource x d)
    (hq : q.2.val<capCollarWidth x d) :
    capClamp x d s (capCollarParameter x d q)=capCollarParameter x d (capCoordinateClamp x d s q) :=
  chartMapFamily_source (capIntrinsicCollar x d).toOpenPartialHomeomorph _ s hq

theorem capClamp_fixed_outside (s : ClampTime) (p : CapSurface x)
    (hp : p∉capClosedInitialCollar x d (capClampThreshold x d)) : capClamp x d s p=p :=
  chartMapFamily_fixed (capIntrinsicCollar x d).toOpenPartialHomeomorph _
    (capClampCoordinateSupport x d) (capCoordinateClamp_fixed x d) s p hp

theorem capClamp_fixed_outside_intrinsic (s : ClampTime) (p : CapSurface x)
    (hp : p∉capIntrinsicCollarRegion x d) : capClamp x d s p=p := by
  classical
  change (if p∈(capIntrinsicCollar x d).target then _ else p)=p
  exact if_neg hp

theorem capClamp_zero (p : CapSurface x) : capClamp x d ⟨0,by norm_num⟩ p=p :=
  chartMapFamily_identity (capIntrinsicCollar x d).toOpenPartialHomeomorph _ _
    (coordinateClamp_zero Circle _ _ _) p

theorem capInitialOpenCollar_parameter_iff (a : ℝ) (q : CapCollarSource x d) :
    capCollarParameter x d q∈capInitialOpenCollar x d a ↔ q.2.val<a := by
  change (capCollarParameter x d q∈capBoundaryRegion x d ∧
    (capBoundaryCoordinates x d (capCollarParameter x d q)).2<a) ↔ _
  rw [capCollarParameter_coordinates,and_iff_right (capCollarParameter_mem_region x d q)]

def capClampCore : Set (CapSurface x) := (capInitialOpenCollar x d (capClampThreshold x d))ᶜ

theorem capClampCore_parameter_iff (q : CapCollarSource x d) :
    capCollarParameter x d q∈capClampCore x d ↔ capClampThreshold x d≤q.2.val := by
  change (capCollarParameter x d q∉capInitialOpenCollar x d (capClampThreshold x d)) ↔ _
  rw [capInitialOpenCollar_parameter_iff,not_lt]

theorem capClampCore_isClosed : IsClosed (capClampCore x d) :=
  (capInitialOpenCollar_isOpen x d _).isClosed_compl

theorem capClampCore_subset_trim : capClampCore x d⊆CurtainTrimBase x d := by
  intro p hp
  rintro ⟨q,hq,rfl⟩
  have hcore := (capClampCore_parameter_iff x d q).mp hp
  have hlt := curtainTrimTime_lt_shift_threshold x d
  change q.2.val≤curtainTrimTime x d at hq
  change sphereBoundaryShiftRadius x d/4≤q.2.val at hcore
  linarith

theorem capClamp_fixed_core (s : ClampTime) (p : CapSurface x) (hp : p∈capClampCore x d) :
    capClamp x d s p=p := by
  by_cases hi : p∈capIntrinsicCollarRegion x d
  · let q := capIntrinsicCollarInverse x d p
    have hq : q.2.val<capCollarWidth x d := (capIntrinsicCollar x d).map_target hi
    have he : capCollarParameter x d q=p := capIntrinsicCollarInverse_right x d p hi
    have ht := (capClampCore_parameter_iff x d q).mp (he.symm ▸ hp)
    rw [←he,capClamp_source x d s q hq]
    change capCollarParameter x d (coordinateClamp Circle _ _ _ s q)=_
    rw [coordinateClamp_fixed Circle _ _ _ s q ht]
  · exact capClamp_fixed_outside_intrinsic x d s p hi

theorem capClamp_endpoint_core (p : CapSurface x) :
    capClamp x d ⟨1,by norm_num⟩ p∈capClampCore x d := by
  by_cases hi : p∈capIntrinsicCollarRegion x d
  · let q := capIntrinsicCollarInverse x d p
    have hq : q.2.val<capCollarWidth x d := (capIntrinsicCollar x d).map_target hi
    have he : capCollarParameter x d q=p := capIntrinsicCollarInverse_right x d p hi
    rw [←he,capClamp_source x d _ q hq,capClampCore_parameter_iff]
    exact coordinateClamp_endpoint_ge Circle _ _ _ q
  · rw [capClamp_fixed_outside_intrinsic x d _ p hi]
    intro hp
    exact hi ⟨hp.1,hp.2.trans (capClampThreshold_lt_collar x d)⟩

theorem capClamp_endpoint_range : range (capClamp x d ⟨1,by norm_num⟩)=capClampCore x d := by
  apply Subset.antisymm
  · rintro p ⟨q,rfl⟩
    exact capClamp_endpoint_core x d q
  · intro p hp
    exact ⟨p,capClamp_fixed_core x d _ p hp⟩

theorem capClamp_preserves_trimmed (a : ℝ) (s : ClampTime) :
    MapsTo (capClamp x d s) (capTrimmedBase x d a) (capTrimmedBase x d a) := by
  intro p hp
  by_cases hi : p∈capIntrinsicCollarRegion x d
  · let q := capIntrinsicCollarInverse x d p
    have hq : q.2.val<capCollarWidth x d := (capIntrinsicCollar x d).map_target hi
    have he : capCollarParameter x d q=p := capIntrinsicCollarInverse_right x d p hi
    have ht := (capTrimmedBase_parameter_iff x d a q).mp (he.symm ▸ hp)
    rw [←he,capClamp_source x d s q hq,capTrimmedBase_parameter_iff]
    exact ht.trans_le (clampTime_ge _ s q.2.val)
  · rwa [capClamp_fixed_outside_intrinsic x d s p hi]

theorem capClamp_preserves_actual_trim (s : ClampTime) :
    MapsTo (capClamp x d s) (CurtainTrimBase x d) (CurtainTrimBase x d) :=
  capClamp_preserves_trimmed x d _ s

#print axioms capClamp_continuous
#print axioms capClamp_endpoint_range
#print axioms capClamp_preserves_actual_trim
end KnotHolonomy.ContractRevision20261109.SourceIntrinsicCollarClamp

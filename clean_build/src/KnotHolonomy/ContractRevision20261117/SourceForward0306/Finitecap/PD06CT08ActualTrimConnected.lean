import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08PushFullSeifertFillIntoTrim
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open SourceActualSeifertCap SourceActualCapIntrinsicCollar SourceActualCapBoundaryTube
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open DG08 DG08.CurrentCompactChartFamily DG08.CurrentIntervalClampHomotopy
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "F" => (sourceCapSurface x).core.carrier

local notation "O" => outgoingParameterOpen x d

private def originalTrimPositiveClock (p : O) : ℝ := by
  classical
  exact if p.val ∈ capIntrinsicCollarRegion x d then
    (capIntrinsicCollarInverse x d p.val).2.val else capCollarWidth x d

private theorem originalTrimPositiveClock_pos (p : O) :
    0 < originalTrimPositiveClock x d p := by
  unfold originalTrimPositiveClock
  split
  · rename_i hp
    let q := capIntrinsicCollarInverse x d p.val
    have e : capCollarParameter x d q = p.val := capIntrinsicCollarInverse_right x d p.val hp
    have pi : boundaryModel.IsInteriorPoint p.val :=
      (actual_outgoing_trim_iff_intrinsic_interior x d p.val).mp p.property
    apply lt_of_le_of_ne q.2.property.1
    intro zero
    exact ((boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p.val).mp pi)
      (e ▸ (capCollarParameter_boundary_iff x d q).mpr zero.symm)
  · exact capCollarWidth_pos x d

private theorem originalTrimClamp_fixes_below (p : O) (c : ℝ)
    (hc : c < capCollarWidth x d) (low : c ≤ originalTrimPositiveClock x d p) :
    currentIntrinsicCapClamp x d c hc 1 p.val = p.val := by
  by_cases hp : p.val ∈ capIntrinsicCollarRegion x d
  · let q := capIntrinsicCollarInverse x d p.val
    have src : q.2.val < capCollarWidth x d := (capIntrinsicCollar x d).map_target hp
    have e : capCollarParameter x d q = p.val := capIntrinsicCollarInverse_right x d p.val hp
    rw [originalTrimPositiveClock, ite_eq_left hp] at low
    have same : currentIntrinsicCapClamp x d c hc 1 (capCollarParameter x d q) =
        capCollarParameter x d (coordinateClamp Circle (capCollarWidth x d) c hc.le 1 q) :=
      chartMapFamily_source (capIntrinsicCollar x d).toOpenPartialHomeomorph _ 1 src
    rw [←e,same,coordinateClamp_fixed Circle _ _ _ 1 q low]
  · classical
    change (if p.val ∈ (capIntrinsicCollar x d).target then _ else p.val) = p.val
    exact ite_eq_right hp

/-- Any two actual trimmed points are fixed by one genuine full-to-trim
collar push from the exact original compact Seifert surface. -/
theorem ct08_two_trim_points_in_actual_connected_image (p q : O) :
    ∃ R : C(F,O), R p.val = p ∧ R q.val = q := by
  let a := originalTrimPositiveClock x d p
  let b := originalTrimPositiveClock x d q
  let c := min (min a b) (capCollarWidth x d)/2
  have pos : 0 < c := div_pos (lt_min
    (lt_min (originalTrimPositiveClock_pos x d p) (originalTrimPositiveClock_pos x d q))
    (capCollarWidth_pos x d)) (by norm_num)
  have h : c < capCollarWidth x d := by
    unfold c
    linarith [min_le_right (min a b) (capCollarWidth x d),capCollarWidth_pos x d]
  let push := currentIntrinsicCapClampIntoInterior x d c h pos
  have inside (p : F) : (push p).val ∈ O := by
    have hn : ‖(sourceCap x d).map (push p).val‖ < 1 := (push p).property
    change (sourceCap x d).map (push p).val ∈ Metric.ball _ 1
    rw [Metric.mem_ball,dist_zero_right]
    exact hn
  let R : C(F,O) :=
    ⟨fun p => ⟨(push p).val,inside p⟩,(push.continuous.subtype_val).subtype_mk inside⟩
  have pn : 0 ≤ min (min a b) (capCollarWidth x d) := (lt_min
    (lt_min (originalTrimPositiveClock_pos x d p) (originalTrimPositiveClock_pos x d q))
    (capCollarWidth_pos x d)).le
  have m : c ≤ min a b :=
    (div_le_self pn (by norm_num : (1:ℝ) ≤ 2)).trans (min_le_left _ _)
  have ca : c ≤ a := m.trans (min_le_left _ _)
  have cb : c ≤ b := m.trans (min_le_right _ _)
  exact ⟨R,Subtype.ext (originalTrimClamp_fixes_below x d p c h ca),
    Subtype.ext (originalTrimClamp_fixes_below x d q c h cb)⟩

/-- Connectedness is read from the original compact Seifert's actual
manifold data; no inference from homology dimensions is needed. -/
theorem ct08_trim_points_same_component (p q : O) :
    q ∈ connectedComponent p := by
  letI : ConnectedSpace F := (sourceCapSurface x).core.connected
  obtain ⟨R,hp,hq⟩ := ct08_two_trim_points_in_actual_connected_image x d p q
  exact (isPreconnected_univ.image R R.continuous.continuousOn).subset_connectedComponent
    (show p ∈ R '' univ from ⟨p.val,mem_univ _,hp⟩) ⟨q.val,mem_univ _,hq⟩

#print axioms ct08_two_trim_points_in_actual_connected_image
#print axioms ct08_trim_points_same_component
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

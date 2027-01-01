import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OutgoingSeifertBoundaryHomotopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentOriginalLoopClamp
noncomputable section
set_option autoImplicit false
set_option warningAsError true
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "F" => (sourceCapSurface x).core.carrier

theorem exists_trim_push_fixing_actual_outgoing_circle :
    ∃ t : capAttachmentTimeOpen x d, ∃ R : C(F,outgoingParameterOpen x d),
      ∀ θ, R ((actual_CT01_outgoing_source_collar x d G) (θ,t)).val.val =
        ((actual_CT01_outgoing_source_collar x d G) (θ,t)).val := by
  let r := min (capAttachmentWidth x d) (capCollarWidth x d) / 2
  have rp : 0 < r :=
    div_pos (lt_min (capAttachmentWidth_pos x d) (capCollarWidth_pos x d)) (by norm_num)
  have rA : r < capAttachmentWidth x d := by
    unfold r
    linarith [min_le_left (capAttachmentWidth x d) (capCollarWidth x d),capAttachmentWidth_pos x d]
  have rF : r < capCollarWidth x d := by
    unfold r
    linarith [min_le_right (capAttachmentWidth x d) (capCollarWidth x d),capCollarWidth_pos x d]
  let t : capAttachmentTimeOpen x d := ⟨r,rp,rA⟩
  have hp : 0 < r/2 := div_pos rp (by norm_num)
  have hc : r/2 < capCollarWidth x d := by linarith
  let push := currentIntrinsicCapClampIntoInterior x d (r/2) hc hp
  have hm : ∀ p : F, (push p).val ∈ outgoingParameterOpen x d := by
    intro p
    have hn : ‖(sourceCap x d).map (push p).val‖ < 1 := (push p).property
    change (sourceCap x d).map (push p).val ∈ Metric.ball _ 1
    rw [Metric.mem_ball,dist_zero_right]
    exact hn
  let R : C(F,outgoingParameterOpen x d) :=
    ⟨fun p => ⟨(push p).val,hm p⟩, (push.continuous.subtype_val).subtype_mk hm⟩
  refine ⟨t,R,?_⟩
  intro θ
  apply Subtype.ext
  let q : CapCollarSource x d := (θ,⟨r,rp.le,rF.le⟩)
  have hslice : (((actual_CT01_outgoing_source_collar x d G) (θ,t)).val).val =
      capCollarParameter x d q := by
    rw [actual_CT01_outgoing_source_collar_read]
    apply (sourceCap x d).map.isEmbedding.injective
    change (pushedOutgoing x d (physicalOutgoingOverlapParam x d G (θ,t)).val).val.val =
      (sourceCap x d).map (capCollarParameter x d q)
    have l := capCollarParameter_value x d q
    change _ = (capBoundaryTube x d) ((θ,0),r) at l
    rw [l,capBoundaryTube_axis_value,physicalOutgoingOverlapParam_point]
    rfl
  change currentIntrinsicCapClamp x d (r/2) hc 1
    (((actual_CT01_outgoing_source_collar x d G) (θ,t)).val).val =
      (((actual_CT01_outgoing_source_collar x d G) (θ,t)).val).val
  rw [hslice]
  have hsrc : currentIntrinsicCapClamp x d (r/2) hc 1 (capCollarParameter x d q) =
      capCollarParameter x d (coordinateClamp Circle (capCollarWidth x d) (r/2) hc.le 1 q) :=
    chartMapFamily_source (capIntrinsicCollar x d).toOpenPartialHomeomorph _ 1 rF
  rw [hsrc,coordinateClamp_fixed Circle _ _ _ 1 q (by change r/2 ≤ r; linarith)]
#print axioms exists_trim_push_fixing_actual_outgoing_circle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

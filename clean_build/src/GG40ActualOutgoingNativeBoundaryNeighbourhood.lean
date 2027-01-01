import GG40ActualOutgoingTrimmedClosedNativeBand
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Topology Metric
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapFilledCompact SourceCapFilledHausdorff
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapSphereCollar
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def outgoingPhysicalSphereNeighbourhood : Set E4 :=
  (fun p : capSphereTimeDomain x d => capSphereTimeMap x d p.val) ''
    {p | p.val.2 ∈ Ioo (-(outgoingTrimWidth x d)) (outgoingTrimWidth x d)}

theorem outgoingPhysicalSphereNeighbourhood_isOpen :
    IsOpen (outgoingPhysicalSphereNeighbourhood x d) := by
  have ho : IsOpen {p : capSphereTimeDomain x d |
      p.val.2 ∈ Ioo (-(outgoingTrimWidth x d)) (outgoingTrimWidth x d)} :=
    isOpen_Ioo.preimage (continuous_snd.comp (continuous_subtype_val :
      Continuous (Subtype.val : capSphereTimeDomain x d → UnitS3 × ℝ)))
  exact capSphereTimeMap_isOpenMap_restrict x d _ ho

theorem outgoingPhysicalSphereNeighbourhood_contains (y : UnitS3) :
    y.val ∈ outgoingPhysicalSphereNeighbourhood x d := by
  have w := (actualCapSphereFlowData x d).width_pos
  have hm : (y,(0:ℝ)) ∈ capSphereTimeDomain x d := ⟨neg_lt_zero.mpr w,w⟩
  refine ⟨⟨(y,0),hm⟩,?_,originalCapSphereFlow_zero x d y⟩
  exact ⟨neg_lt_zero.mpr (outgoingTrimWidth_pos x d),outgoingTrimWidth_pos x d⟩

def outgoingActualNativeBoundaryNeighbourhood : Set (CapFilledCarrier x d n) :=
  (nativeAuxCapProj x d n) ⁻¹' outgoingPhysicalSphereNeighbourhood x d

theorem outgoingActualNativeBoundaryNeighbourhood_isOpen :
    IsOpen (outgoingActualNativeBoundaryNeighbourhood x d n) :=
  (outgoingPhysicalSphereNeighbourhood_isOpen x d).preimage
    (nativeAuxCapProj_continuous x d n)

theorem outgoingActualNativeBoundaryNeighbourhood_contains
    (a : CapFilledCarrier x d n)
    (hs : (capBranchedProjection x d n a).val ∈ sphere (0:E4) 1) :
    a ∈ outgoingActualNativeBoundaryNeighbourhood x d n :=
  outgoingPhysicalSphereNeighbourhood_contains x d ⟨_,hs⟩

private theorem outgoingSphereTime_nonneg_ofClosedProjection
    (a : CapFilledCarrier x d n) (q : capSphereTimeDomain x d)
    (hq : capSphereTimeMap x d q.val = (capBranchedProjection x d n a).val) :
    0 ≤ q.val.2 := by
  have ht := capSphereTimeMap_time x d q.val q.property
  rw [hq,ballDefiner,real_inner_self_eq_norm_sq] at ht
  have hh := (capBranchedProjection x d n a).property
  have hnorm : ‖(capBranchedProjection x d n a).val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hh
  have hnn := norm_nonneg (capBranchedProjection x d n a).val
  nlinarith

theorem outgoingActualNativeBoundaryNeighbourhood_subset_band (hn : 0<n) :
    outgoingActualNativeBoundaryNeighbourhood x d n ⊆
      range (outgoingTrimmedNativeCapBand x d n) := by
  intro a ha
  obtain ⟨q,hq,e⟩ := ha
  have eq : capSphereTimeMap x d q.val = (capBranchedProjection x d n a).val := e
  have hq0 : 0 ≤ q.val.2 := outgoingSphereTime_nonneg_ofClosedProjection x d n a q eq
  have hq1 : q.val.2 < outgoingTrimWidth x d := hq.2
  by_cases hz : q.val.2 = 0
  · have he : (capBranchedProjection x d n a).val=q.val.1.val := by
      rw [←eq]
      change capSphereTimeMap x d (q.val.1,q.val.2) = q.val.1.val
      rw [hz,originalCapSphereFlow_zero]
    let y : originalFullBoundary x d n := ⟨(a,q.val.1),he⟩
    let v : OriginalOutgoingTrimmedBand x d n := (y,⟨q.val.2,hq0,hq1.le⟩)
    exact ⟨v,originalClosedNativeCapFamily_zero x d n (outgoingTrimmedBandIncl x d n v) hz⟩
  · have hp : 0 < q.val.2 := lt_of_le_of_ne hq0 (fun h => hz h.symm)
    have hb : q.val.2 < capAttachmentWidth x d := hq1.trans (outgoingTrimWidth_lt x d)
    let s : capAttachmentTimeOpen x d := ⟨q.val.2,hp,hb⟩
    let z : ActualOutgoingFilledSeam x d n := ⟨((q.val.1,s),a),eq.symm⟩
    let h := actualFullCollarHomeomorph x d n hn
    let m : boundaryCylinder x d n := h.symm z
    have ht : m.2 = s := rfl
    let v : OriginalOutgoingTrimmedBand x d n := (m.1,⟨q.val.2,hq0,hq1.le⟩)
    have hf : (m.1,s) = m := Prod.ext rfl ht.symm
    refine ⟨v,?_⟩
    have hsame := originalClosedNativeCapFamily_same_original x d n hn
      (outgoingTrimmedBandIncl x d n v) hp hb
    change outgoingTrimmedNativeCapBand x d n v = (h (m.1,s)).val.2 at hsame
    rw [hf,show h m=z from h.apply_symm_apply z] at hsame
    exact hsame

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingPhysicalSphereNeighbourhood
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingPhysicalSphereNeighbourhood_isOpen
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingPhysicalSphereNeighbourhood_contains
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeBoundaryNeighbourhood
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeBoundaryNeighbourhood_isOpen
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeBoundaryNeighbourhood_contains
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeBoundaryNeighbourhood_subset_band

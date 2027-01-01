import GG40ActualOutgoingClosedRegularAgreement
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedTopology
open SourceCapProjectionMatchingNeighborhood SourceCapFilledHausdorff
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01 KnotHolonomy.Family.KnotComplement

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

abbrev OriginalClosedNativeBoundaryBand :=
  originalFullBoundary x d n × OriginalClosedCapTime x d

private def originalClosedNativeForget (z : OriginalClosedNativeBoundaryBand x d n) :
    OriginalClosedCapBase x d :=
  (z.1.val.2,z.2)

private theorem originalClosedNativeForget_continuous :
    Continuous (originalClosedNativeForget x d n) :=
  (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd

def originalClosedNativeProjection :
    C(OriginalClosedNativeBoundaryBand x d n,ClosedBall4) :=
  (originalClosedCapTrace x d).comp
    ((ContinuousMap.const _ (1:unitInterval)).prodMk
      ⟨originalClosedNativeForget x d n, originalClosedNativeForget_continuous x d n⟩)

theorem originalClosedNativeProjection_at_zero (z : OriginalClosedNativeBoundaryBand x d n)
    (hz : z.2.val = 0) :
    (originalClosedNativeProjection x d n z).val = z.1.val.2.val := by
  change capSphereTimeMap x d (z.1.val.2,(1:ℝ)*z.2.val) = _
  rw [hz,mul_zero,originalCapSphereFlow_zero]

theorem originalClosedNativeProjection_branch (z : OriginalClosedNativeBoundaryBand x d n)
    (hb : z.1.val.2 ∈ range d.representative) :
    (originalClosedNativeProjection x d n z).val ∈ sourceCapDivisor x d := by
  by_cases hz : z.2.val = 0
  · rw [originalClosedNativeProjection_at_zero x d n z hz]
    exact (sphereKnot_divisor x d z.1.val.2).mpr hb
  · have hp : 0 < z.2.val := lt_of_le_of_ne z.2.property.1 (fun h => hz h.symm)
    let q : capInteriorParameterOpen x d :=
      ⟨(z.1.val.2,z.2.val),hp,z.2.property.2.trans_lt (capAttachmentWidth_lt x d)⟩
    change capSphereTimeMap x d (z.1.val.2,(1:ℝ)*z.2.val) ∈ sourceCapDivisor x d
    rw [one_mul]
    exact (capInteriorCollar_divisor_iff x d q).mpr hb

/-- The true regular covered lift is retained. The only choice is the
unique original filled branch fibre on the other branch of the definition. -/
def originalClosedNativeCapFamily (z : OriginalClosedNativeBoundaryBand x d n) :
    CapFilledCarrier x d n := by
  classical
  exact if hr : z.1.val.2 ∉ range d.representative then
    capCoverInclusion x d n (originalClosedRegularEnd x d n (⟨z.1,hr⟩,z.2))
  else Classical.choose (capBranchedProjection_surjective x d n (originalClosedNativeProjection x d n z))

theorem originalClosedNativeCapFamily_project (z : OriginalClosedNativeBoundaryBand x d n) :
    capBranchedProjection x d n (originalClosedNativeCapFamily x d n z) =
      originalClosedNativeProjection x d n z := by
  classical
  unfold originalClosedNativeCapFamily
  split
  · rename_i hr
    change (capCyclicCoverProjection x d n
      (originalClosedRegularEnd x d n (⟨z.1,hr⟩,z.2))).val = originalClosedNativeProjection x d n z
    exact congrArg Subtype.val (originalClosedRegularEnd_proj x d n (⟨z.1,hr⟩,z.2))
  · exact Classical.choose_spec
      (capBranchedProjection_surjective x d n (originalClosedNativeProjection x d n z))

theorem originalClosedNativeCapFamily_continuous (hn : 0<n) :
    Continuous (originalClosedNativeCapFamily x d n) := by
  classical
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hr : z.1.val.2 ∉ range d.representative
  · let O : Set (OriginalClosedNativeBoundaryBand x d n) :=
      {p | p.1.val.2 ∉ range d.representative}
    have ho : IsOpen O := (complementOpen d.representative).isOpen.preimage
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    let e (p : O) : ActualClosedRegularCapBase x d n := (⟨p.val.1,p.property⟩,p.val.2)
    have ce : Continuous e :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have c : Continuous (fun p : O => originalClosedNativeCapFamily x d n p.val) := by
      have ch := (capCoverInclusion_continuous x d n).comp
        ((originalClosedRegularEnd x d n).continuous.comp ce)
      apply ch.congr
      intro p
      have hp : p.val.1.val.2 ∉ range d.representative := p.property
      change capCoverInclusion x d n
        (originalClosedRegularEnd x d n (⟨p.val.1,hp⟩,p.val.2)) =
          originalClosedNativeCapFamily x d n p.val
      unfold originalClosedNativeCapFamily
      rw [dif_pos hp]
    exact (continuousOn_iff_continuous_restrict.mpr c).continuousAt (ho.mem_nhds hr)
  · have hb : z.1.val.2 ∈ range d.representative := not_not.mp hr
    obtain ⟨p,hp⟩ := originalClosedNativeProjection_branch x d n z hb
    have hip : originalClosedNativeProjection x d n z = capAxisPointInBall x d p :=
      Subtype.ext hp.symm
    have hf : originalClosedNativeCapFamily x d n z = capBranchInclusion x d n p :=
      actual_branch_fibre_singleton x d n p _
        ((originalClosedNativeCapFamily_project x d n z).trans hip)
    change Tendsto (originalClosedNativeCapFamily x d n) (nhds z)
      (nhds (originalClosedNativeCapFamily x d n z))
    rw [hf]
    apply actual_filled_axis_from_projection x d n hn p _
    have hproj : (fun w => capBranchedProjection x d n (originalClosedNativeCapFamily x d n w)) =
        originalClosedNativeProjection x d n :=
      funext (originalClosedNativeCapFamily_project x d n)
    rw [hproj,← hip]
    exact (originalClosedNativeProjection x d n).continuous.continuousAt

theorem originalClosedNativeCapFamily_zero (z : OriginalClosedNativeBoundaryBand x d n)
    (hz : z.2.val = 0) :
    originalClosedNativeCapFamily x d n z = z.1.val.1 := by
  classical
  by_cases hr : z.1.val.2 ∉ range d.representative
  · unfold originalClosedNativeCapFamily
    rw [dif_pos hr]
    exact originalClosedRegularEnd_at_zero x d n (⟨z.1,hr⟩,z.2) hz
  · have hb : z.1.val.2 ∈ range d.representative := not_not.mp hr
    obtain ⟨p,hp⟩ := originalClosedNativeProjection_branch x d n z hb
    have hip : originalClosedNativeProjection x d n z = capAxisPointInBall x d p := Subtype.ext hp.symm
    have hbound : capBranchedProjection x d n z.1.val.1 =
        originalClosedNativeProjection x d n z := by
      apply Subtype.ext
      exact z.1.property.trans (originalClosedNativeProjection_at_zero x d n z hz).symm
    exact (actual_branch_fibre_singleton x d n p _
      ((originalClosedNativeCapFamily_project x d n z).trans hip)).trans
      (actual_branch_fibre_singleton x d n p _ (hbound.trans hip)).symm

theorem originalClosedNativeCapFamily_same_original (hn : 0<n)
    (z : OriginalClosedNativeBoundaryBand x d n)
    (hp : 0 < z.2.val) (hb : z.2.val < capAttachmentWidth x d) :
    originalClosedNativeCapFamily x d n z =
      (actualFullCollarHomeomorph x d n hn (z.1,⟨z.2.val,hp,hb⟩)).val.2 := by
  classical
  by_cases hr : z.1.val.2 ∉ range d.representative
  · unfold originalClosedNativeCapFamily
    rw [dif_pos hr]
    exact originalClosedRegularEnd_agrees_old x d n hn (⟨z.1,hr⟩,z.2) hp hb
  · have hbr : z.1.val.2 ∈ range d.representative := not_not.mp hr
    obtain ⟨p,heq⟩ := originalClosedNativeProjection_branch x d n z hbr
    have hip : originalClosedNativeProjection x d n z = capAxisPointInBall x d p := Subtype.ext heq.symm
    let e := actualFullCollarHomeomorph x d n hn (z.1,⟨z.2.val,hp,hb⟩)
    have hcap : capBranchedProjection x d n e.val.2 =
        originalClosedNativeProjection x d n z := by
      apply Subtype.ext
      change (capBranchedProjection x d n e.val.2).val =
        capSphereTimeMap x d (z.1.val.2,(1:ℝ)*z.2.val)
      rw [one_mul]
      exact e.property
    exact (actual_branch_fibre_singleton x d n p _
      ((originalClosedNativeCapFamily_project x d n z).trans hip)).trans
      (actual_branch_fibre_singleton x d n p _ (hcap.trans hip)).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.OriginalClosedNativeBoundaryBand
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedNativeProjection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedNativeProjection_at_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedNativeProjection_branch
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedNativeCapFamily
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedNativeCapFamily_project
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedNativeCapFamily_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedNativeCapFamily_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedNativeCapFamily_same_original

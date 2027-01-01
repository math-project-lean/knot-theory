import GG40ActualOutgoingClosedFullNative
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Metric Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem originalOutgoingNativeBoundary_compact (hn : 0<n) :
    CompactSpace (originalFullBoundary x d n) := by
  letI := capFilled_compactSpace x d n hn
  have h₁ : Continuous (fun a : CapFilledCarrier x d n × UnitS3 =>
      (capBranchedProjection x d n a.1).val) :=
    (nativeAuxCapProj_continuous x d n).comp continuous_fst
  have h₂ : Continuous (fun a : CapFilledCarrier x d n × UnitS3 => a.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact isCompact_iff_compactSpace.mp (isClosed_eq h₁ h₂).isCompact

def outgoingClosedNativeGraphPacket (p : OriginalClosedNativeBoundaryBand x d n) :
    CapFilledCarrier x d n × (originalFullBoundary x d n × ℝ) :=
  (originalClosedNativeCapFamily x d n p,(p.1,-p.2.val))

theorem outgoingClosedNativeGraphPacket_continuous (hn : 0<n) :
    Continuous (outgoingClosedNativeGraphPacket x d n) :=
  (originalClosedNativeCapFamily_continuous x d n hn).prodMk
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).neg)

def outgoingNativeGraphForget
    (p : nativeAuxCapInterior x d n × OriginalOutgoingNativeTail x d n) :
    CapFilledCarrier x d n × (originalFullBoundary x d n × ℝ) :=
  (p.1.val,(p.2.1,p.2.2.val))

theorem outgoingNativeGraphForget_continuous :
    Continuous (outgoingNativeGraphForget x d n) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

theorem outgoingNative_crossGraph_as_closedBand :
    crossGraph (outgoingActualNativeOverlap x d n hn) =
      (outgoingNativeGraphForget x d n) ⁻¹' range (outgoingClosedNativeGraphPacket x d n) := by
  ext z
  constructor
  · rintro ⟨hx,hz⟩
    rw [outgoingActualNativeOverlap_source] at hx
    obtain ⟨p,hp⟩ := hx
    have ht : outgoingActualNativeTailLeg x d n p = z.2 := by
      rw [←outgoingActualNativeOverlap_apply x d n hn p,hp]
      exact hz
    let w : OriginalClosedNativeBoundaryBand x d n :=
      (p.1,⟨p.2.val,p.2.property.1.le,p.2.property.2.le⟩)
    refine ⟨w,?_⟩
    apply Prod.ext
    · exact (originalClosedNativeCapFamily_same_original x d n hn w
        p.2.property.1 p.2.property.2).trans
          (congrArg (fun a : nativeAuxCapInterior x d n => a.val) hp)
    · exact congrArg (fun a : OriginalOutgoingNativeTail x d n => (a.1,a.2.val)) ht
  · rintro ⟨w,hw⟩
    have hc : originalClosedNativeCapFamily x d n w = z.1.val := congrArg Prod.fst hw
    have ht : (w.1,-w.2.val) = (z.2.1,z.2.2.val) := congrArg Prod.snd hw
    have hs : 0 < w.2.val := by
      apply lt_of_le_of_ne w.2.property.1
      intro zero
      have w0 : w.2.val=0 := zero.symm
      have hy := originalClosedNativeCapFamily_zero x d n w w0
      have hball := z.1.property
      change (capBranchedProjection x d n z.1.val).val ∈ ball (0:E4) 1 at hball
      rw [←hc,hy] at hball
      have he : (capBranchedProjection x d n w.1.val.1).val = w.1.val.2.val := w.1.property
      rw [he,mem_ball_zero_iff] at hball
      have hsph := mem_sphere_zero_iff_norm.mp w.1.val.2.property
      linarith
    have hb : w.2.val < capAttachmentWidth x d := by
      have h := z.2.2.property
      change -capAttachmentWidth x d < z.2.2.val at h
      have he : -w.2.val = z.2.2.val :=
        congrArg (fun a : originalFullBoundary x d n × ℝ => a.2) ht
      rw [←he] at h
      linarith
    let p : boundaryCylinder x d n := (w.1,⟨w.2.val,hs,hb⟩)
    have hl : outgoingOriginalBoundaryToNativeCap x d n hn p = z.1 := by
      apply Subtype.ext
      exact (originalClosedNativeCapFamily_same_original x d n hn w hs hb).symm.trans hc
    have hr : outgoingActualNativeTailLeg x d n p = z.2 := by
      have he₁ : w.1 = z.2.1 := congrArg (fun a : originalFullBoundary x d n × ℝ => a.1) ht
      have he₂ : -w.2.val = z.2.2.val := congrArg (fun a : originalFullBoundary x d n × ℝ => a.2) ht
      apply Prod.ext
      · exact he₁
      · apply Subtype.ext
        exact he₂
    refine ⟨?_,?_⟩
    · rw [outgoingActualNativeOverlap_source]
      exact ⟨p,hl⟩
    · rw [←hl,outgoingActualNativeOverlap_apply]
      exact hr

theorem outgoingNative_crossGraph_closed :
    IsClosed (crossGraph (outgoingActualNativeOverlap x d n hn)) := by
  letI := capFilled_t2Space x d n
  letI := originalOutgoingNativeBoundary_compact x d n hn
  rw [outgoingNative_crossGraph_as_closedBand x d n hn]
  exact (isCompact_range (outgoingClosedNativeGraphPacket_continuous x d n hn)).isClosed.preimage
    (outgoingNativeGraphForget_continuous x d n)

theorem outgoingNativeAuxiliary_hausdorff :
    T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) := by
  letI := capFilled_t2Space x d n
  exact gluedCollar_t2Space_of_closedCrossGraph _
    (outgoingNative_crossGraph_closed x d n hn)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalOutgoingNativeBoundary_compact
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingClosedNativeGraphPacket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingClosedNativeGraphPacket_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeGraphForget
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeGraphForget_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNative_crossGraph_as_closedBand
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNative_crossGraph_closed
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff

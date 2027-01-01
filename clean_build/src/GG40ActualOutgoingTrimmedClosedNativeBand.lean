import GG40ActualOutgoingClosedNativeHausdorff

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
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapFilledCompact SourceCapFilledHausdorff
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def outgoingTrimWidth : ℝ := capAttachmentWidth x d / 2

theorem outgoingTrimWidth_pos : 0 < outgoingTrimWidth x d :=
  div_pos (capAttachmentWidth_pos x d) (by norm_num)

theorem outgoingTrimWidth_lt : outgoingTrimWidth x d < capAttachmentWidth x d := by
  have h := capAttachmentWidth_pos x d
  unfold outgoingTrimWidth
  linarith

abbrev OriginalOutgoingTrimmedBand :=
  originalFullBoundary x d n × Icc (0:ℝ) (outgoingTrimWidth x d)

def outgoingTrimmedBandIncl (p : OriginalOutgoingTrimmedBand x d n) :
    OriginalClosedNativeBoundaryBand x d n :=
  (p.1,⟨p.2.val,p.2.property.1,p.2.property.2.trans (outgoingTrimWidth_lt x d).le⟩)

theorem outgoingTrimmedBandIncl_continuous :
    Continuous (outgoingTrimmedBandIncl x d n) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

def outgoingTrimmedNativeCapBand (p : OriginalOutgoingTrimmedBand x d n) :
    CapFilledCarrier x d n :=
  originalClosedNativeCapFamily x d n (outgoingTrimmedBandIncl x d n p)

theorem outgoingTrimmedNativeCapBand_continuous (hn : 0<n) :
    Continuous (outgoingTrimmedNativeCapBand x d n) :=
  (originalClosedNativeCapFamily_continuous x d n hn).comp
    (outgoingTrimmedBandIncl_continuous x d n)

private theorem outgoingTrimmedNativeCapBand_projection (p : OriginalOutgoingTrimmedBand x d n) :
    (capBranchedProjection x d n (outgoingTrimmedNativeCapBand x d n p)).val =
      capSphereTimeMap x d (p.1.val.2,p.2.val) := by
  unfold outgoingTrimmedNativeCapBand
  rw [originalClosedNativeCapFamily_project]
  change capSphereTimeMap x d (p.1.val.2,(1:ℝ)*p.2.val) = _
  rw [one_mul]

private theorem outgoingTrimmedNativeBand_mem_flow (p : OriginalOutgoingTrimmedBand x d n) :
    (p.1.val.2,p.2.val) ∈ capSphereTimeDomain x d := by
  have hpos := (actualCapSphereFlowData x d).width_pos
  refine ⟨?_,p.2.property.2.trans_lt ((outgoingTrimWidth_lt x d).trans (capAttachmentWidth_lt x d))⟩
  have h0 := p.2.property.1
  change -capFlowWidth x d < p.2.val
  linarith

theorem outgoingTrimmedNativeCapBand_injective (hn : 0<n) :
    Injective (outgoingTrimmedNativeCapBand x d n) := by
  intro p q he
  have hm := congrArg (fun a : CapFilledCarrier x d n => (capBranchedProjection x d n a).val) he
  rw [outgoingTrimmedNativeCapBand_projection,outgoingTrimmedNativeCapBand_projection] at hm
  have hh : (p.1.val.2,p.2.val) = (q.1.val.2,q.2.val) :=
    capSphereTimeMap_injOn x d (outgoingTrimmedNativeBand_mem_flow x d n p)
      (outgoingTrimmedNativeBand_mem_flow x d n q) hm
  have hy : p.1.val.2 = q.1.val.2 := congrArg (fun w : UnitS3 × ℝ => w.1) hh
  have ht : p.2.val = q.2.val := congrArg (fun w : UnitS3 × ℝ => w.2) hh
  refine Prod.ext ?_ (Subtype.ext ht)
  by_cases hz : p.2.val = 0
  · have hp := originalClosedNativeCapFamily_zero x d n (outgoingTrimmedBandIncl x d n p) hz
    have hq := originalClosedNativeCapFamily_zero x d n (outgoingTrimmedBandIncl x d n q) (ht.symm.trans hz)
    exact Subtype.ext (Prod.ext (hp.symm.trans (he.trans hq)) hy)
  · have hpt : 0 < p.2.val := lt_of_le_of_ne p.2.property.1 (fun h => hz h.symm)
    have hqt : 0 < q.2.val := ht ▸ hpt
    have hpb : p.2.val < capAttachmentWidth x d := p.2.property.2.trans_lt (outgoingTrimWidth_lt x d)
    have hqb : q.2.val < capAttachmentWidth x d := q.2.property.2.trans_lt (outgoingTrimWidth_lt x d)
    let p₀ : boundaryCylinder x d n := (p.1,⟨p.2.val,hpt,hpb⟩)
    let q₀ : boundaryCylinder x d n := (q.1,⟨q.2.val,hqt,hqb⟩)
    let h := actualFullCollarHomeomorph x d n hn
    have hp : outgoingTrimmedNativeCapBand x d n p = (h p₀).val.2 :=
      originalClosedNativeCapFamily_same_original x d n hn (outgoingTrimmedBandIncl x d n p) hpt hpb
    have hq : outgoingTrimmedNativeCapBand x d n q = (h q₀).val.2 :=
      originalClosedNativeCapFamily_same_original x d n hn (outgoingTrimmedBandIncl x d n q) hqt hqb
    have hab : h p₀ = h q₀ := by
      apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext hy (Subtype.ext ht)
      · exact hp.symm.trans (he.trans hq)
    exact congrArg (fun v : boundaryCylinder x d n => v.1) (h.injective hab)

theorem outgoingTrimmedNativeCapBand_isClosedEmbedding (hn : 0<n) :
    IsClosedEmbedding (outgoingTrimmedNativeCapBand x d n) := by
  letI := capFilled_t2Space x d n
  letI := originalOutgoingNativeBoundary_compact x d n hn
  exact (outgoingTrimmedNativeCapBand_continuous x d n hn).isClosedEmbedding
    (outgoingTrimmedNativeCapBand_injective x d n hn)

def outgoingTrimmedNativeCapBandHomeomorph (hn : 0<n) :
    OriginalOutgoingTrimmedBand x d n ≃ₜ range (outgoingTrimmedNativeCapBand x d n) :=
  (outgoingTrimmedNativeCapBand_isClosedEmbedding x d n hn).isEmbedding.toHomeomorph

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimWidth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimWidth_pos
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimWidth_lt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.OriginalOutgoingTrimmedBand
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimmedBandIncl
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimmedBandIncl_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimmedNativeCapBand
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimmedNativeCapBand_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimmedNativeCapBand_injective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimmedNativeCapBand_isClosedEmbedding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimmedNativeCapBandHomeomorph

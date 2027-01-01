import P043CapOutgoingFieldRead
import P043SourceLocalInversePhysicalEndsAssembly

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart2
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

section SourceAssemblyPart8

/-! The original g entry is supported on the actual disjoint deep ends. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalEndPartition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG41Original Geometry.GG26CanonicalFibre
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct GG39bOriginalEnds
open P037OriginalFlat P037OriginalProduct P037ActualNative P043RotationPhysicalCutoff
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "PI" => P043OriginalIncomingInverseGeometry.posting n x d S
local notation "PO" => P043OriginalOutgoingInverseGeometry.posting x d n S
local instance : TopologicalSpace (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

p043_incoming_canonical_observe "physical_ends_040"
theorem outgoing_range_iff (q : Complement S.completion) :
    q∈range PO ↔ q.val∈actualEndOpen S.completion true ∧ 1<actualAttachedTime d.disk q.val := by
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨P043OriginalOutgoingCylinderTensor.point_mem x d n S
      (P043OriginalOutgoingInverseGeometry.activePoint x d n p),?_⟩
    change 1<actualAttachedTime d.disk
      (P043OriginalOutgoingCylinderTensor.point x d n S
        (P043OriginalOutgoingInverseGeometry.activePoint x d n p)).val
    rw [P043OriginalOutgoingCylinderTensor.point_eq_source]
    change 1<actualAttachedTime d.disk (openEndMap (d:=d.disk) true
      (p.val.1.val.2,⟨p.val.2,(show (0 : ℝ) < p.val.2 from lt_trans (show (0 : ℝ) < 1 from zero_lt_one) (show (1 : ℝ) < p.val.2 from p.property.2))⟩))
    rw [actualAttachedTime_openEnd_all]
    exact p.property.2
  · rintro ⟨hq,ht⟩
    obtain ⟨⟨y,t⟩,hpoint⟩ := hq
    have ht1 : 1<t.val := by
      rw [←hpoint,actualAttachedTime_openEnd_all] at ht
      exact ht
    obtain ⟨z,hz⟩ := P043PhysicalCylinderProjection.Outgoing.projection_surjective x d n (y,t.val)
    have hy : z.1.val.2=y := congrArg Prod.fst hz
    have htime : z.2=t.val := congrArg Prod.snd hz
    have hreg : z.1∈outgoingRegularBoundaryOpen x d n := by
      change z.1.val.2∉range d.representative
      rintro ⟨c,hc⟩
      apply q.property
      refine ⟨KnotHolonomy.ContractRevision20261125.P003.BoundaryConnectionRestriction.endSurfacePoint (d:=d.disk) true t c,?_⟩
      rw [KnotHolonomy.ContractRevision20261125.P003.BoundaryConnectionRestriction.surfaceMap_endSurfacePoint]
      have hpair : (d.representative c,t)=(y,t) :=
        Prod.ext (hc.trans hy) rfl
      exact (congrArg (openEndMap (d:=d.disk) true) hpair).trans hpoint
    let p : P043OriginalOutgoingInverseGeometry.deep x d n := ⟨z,hreg,by rw [htime];exact ht1⟩
    refine ⟨p,?_⟩
    apply Subtype.ext
    change (P043OriginalOutgoingCylinderTensor.point x d n S
      (P043OriginalOutgoingInverseGeometry.activePoint x d n p)).val=q.val
    rw [P043OriginalOutgoingCylinderTensor.point_eq_source]
    change openEndMap (d:=d.disk) true
      (z.1.val.2,⟨z.2,(show (0 : ℝ) < p.val.2 from lt_trans (show (0 : ℝ) < 1 from zero_lt_one) (show (1 : ℝ) < p.val.2 from p.property.2))⟩)=q.val
    have hpair : (z.1.val.2,(⟨z.2,(show (0 : ℝ) < p.val.2 from lt_trans (show (0 : ℝ) < 1 from zero_lt_one) (show (1 : ℝ) < p.val.2 from p.property.2))⟩ : Completion.PositiveTime))=(y,t) :=
      Prod.ext hy (Subtype.ext htime)
    exact (congrArg (openEndMap (d:=d.disk) true) hpair).trans hpoint

p043_incoming_canonical_observe "physical_ends_041"
theorem ranges_disjoint : Disjoint (range PI) (range PO) := by
  apply Set.disjoint_left.mpr
  intro q hi ho
  exact Set.disjoint_left.mp (original_ends_disjoint x d n S)
    ((P043OriginalIncomingInverseGeometry.posting_range_iff n x d S q).mp hi).1
    ((outgoing_range_iff x d n S q).mp ho).1

p043_incoming_canonical_observe "physical_ends_042"
theorem incoming_g_at_posting (p : P043OriginalIncomingInverseGeometry.deep) :
    gIncoming x d n S hn anchor B p.val=gA x d n S hn anchor B (PI p).val :=
  incoming_g_read x d n S hn anchor B
    (p.val.1,⟨p.val.2,(show (0 : ℝ) < p.val.2 from lt_trans (show (0 : ℝ) < 1 from zero_lt_one) (show (1 : ℝ) < p.val.2 from p.property.2))⟩)

p043_incoming_canonical_observe "physical_ends_043"
theorem outgoing_g_at_posting (p : P043OriginalOutgoingInverseGeometry.deep x d n) :
    gOutgoing x d n S hn anchor B p.val=gA x d n S hn anchor B (PO p).val := by
  change gOutgoing x d n S hn anchor B p.val=gA x d n S hn anchor B
    (P043OriginalOutgoingCylinderTensor.point x d n S
      (P043OriginalOutgoingInverseGeometry.activePoint x d n p)).val
  rw [P043OriginalOutgoingCylinderTensor.point_eq_source]
  exact outgoing_g_read x d n S hn anchor B
    (p.val.1,⟨p.val.2,(show (0 : ℝ) < p.val.2 from lt_trans (show (0 : ℝ) < 1 from zero_lt_one) (show (1 : ℝ) < p.val.2 from p.property.2))⟩)

p043_incoming_canonical_observe "physical_ends_044"
theorem nonzero_g_in_deep (q : Complement S.completion) (hg : gA x d n S hn anchor B q.val≠0) :
    q∈range PI ∨ q∈range PO := by
  have ht : 2+B.gamma/3<actualAttachedTime d.disk q.val := by
    by_contra h
    have htheta : thetaA x d n S hn anchor B q.val=1 :=
      originalCutoff_one x d n S hn B.D (sameBandLevels x d n S hn anchor B) q.val (le_of_not_gt h)
    apply hg
    change entryG (thetaA x d n S hn anchor B q.val)=0
    rw [htheta,entryG_one]
  have ht1 : 1<actualAttachedTime d.disk q.val := by linarith [show 0 < B.gamma from B.gamma_pos]
  obtain ⟨side,hside⟩ := Geometry.GG13StrictEndLocation.actualAttachedTime_gt_one_mem_end S.completion q.val ht1
  cases side with
  | false => exact Or.inl ((P043OriginalIncomingInverseGeometry.posting_range_iff n x d S q).mpr ⟨hside,ht1⟩)
  | true => exact Or.inr ((outgoing_range_iff x d n S q).mpr ⟨hside,ht1⟩)

p043_incoming_canonical_observe "physical_ends_045"
theorem g_zero_outside (q : Complement S.completion) (hi : q∉range PI) (ho : q∉range PO) :
    gA x d n S hn anchor B q.val=0 := by
  by_contra hg
  exact (nonzero_g_in_deep x d n S hn anchor B q hg).elim hi ho

#print axioms outgoing_range_iff
#print axioms ranges_disjoint
#print axioms g_zero_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalEndPartition

end
end SourceAssemblyPart8

end P043SourceLocalInverseAssemblyPart2

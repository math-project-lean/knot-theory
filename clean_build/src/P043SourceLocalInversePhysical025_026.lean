import P043CapOutgoingFieldRead
import P043SourceLocalInversePhysicalEndsAssembly

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart2
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

section SourceAssemblyPart4

/-! The actual cap g entry vanishes off the original cap-interior posting.
This follows from the literal full signed-tail seam, including its endpoints. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapCutoffZeros
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort
open P037Postings P037OutgoingAtlas
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

p043_incoming_canonical_observe "physical_ends_025"
theorem incoming_outside (p : ActualIncomingNativeCap x d)
    (hp : p∉range (capPoint x d)) :
    P043RotationIncomingCapCutoff.g x d n S hn anchor B p=0 := by
  have hc : p∈range (capPoint x d)∪
      range (shortTailPoint x d B.gamma B.gamma_lt_width.le) := by
    rw [cap_shortTail_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le]
    exact mem_univ p
  obtain ⟨q,rfl⟩ := hc.resolve_left hp
  have ht : 0≤q.2.val := by
    by_contra h
    have hm : tailInclusion x d B.gamma B.gamma_lt_width.le q∈range (productLeg x d) := by
      rw [productLeg_range]
      exact lt_of_not_ge h
    obtain ⟨z,hz⟩ := hm
    apply hp
    refine ⟨incomingAttachmentCapPoint x d z,?_⟩
    change capPoint x d (incomingAttachmentCapPoint x d z)=
      tailPoint x d (tailInclusion x d B.gamma B.gamma_lt_width.le q)
    rw [←hz]
    exact (cap_tail_exact x d _ _).mpr ⟨z,rfl,rfl⟩
  rw [P043RotationIncomingCapCutoff.g_tail]
  exact (P043RotationPhysicalCutoff.incoming_lower x d n S hn anchor B
    (q.1,2-q.2.val) (by change 2-q.2.val≤2+B.gamma/3;linarith [show 0 < B.gamma from B.gamma_pos])).2

variable (hS : S.GeometryConditions)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

p043_incoming_canonical_observe "physical_ends_026"
theorem outgoing_outside (p : ActualOutgoingAuxiliaryNativeCap x d n hn)
    (hp : p∉range (leftInclusion (outgoingActualNativeOverlap x d n hn))) :
    P043RotationOutgoingCapCutoff.g x d n S hn anchor B hS p=0 := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hc : p∈range (leftInclusion (outgoingActualNativeOverlap x d n hn))∪
      range (actualGG40SignedTailPosting x d n hn S anchor B) := by
    rw [actualGG40SignedTailPosting_cover x d n hn S anchor B]
    exact mem_univ p
  obtain ⟨q,rfl⟩ := hc.resolve_left hp
  have ht : 0≤q.2.val := by
    by_contra h
    let z : OutgoingBoundary x d n×gg40NegativeTime B.gamma :=
      (q.1,⟨q.2.val,q.2.property,lt_of_not_ge h⟩)
    apply hp
    refine ⟨negativeCap x d n hn S anchor B hS z,?_⟩
    exact P043CoreCapCylinderSupport.Outgoing.negative_posted x d n S hn anchor B hS z
  rw [P043RotationOutgoingCapCutoff.g_tail]
  exact (P043RotationPhysicalCutoff.outgoing_lower x d n S hn anchor B
    (q.1,2-q.2.val) (by change 2-q.2.val≤2+B.gamma/3;linarith [show 0 < B.gamma from B.gamma_pos])).2

#print axioms incoming_outside
#print axioms outgoing_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapCutoffZeros

end
end SourceAssemblyPart4

end P043SourceLocalInverseAssemblyPart2

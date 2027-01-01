import GG39bOriginalSeamReadback
import GG39bBoundedCollarClock

/-! The actual native cap collars, with the same gamma and literal original
quotient seam, produce globally smooth fixed-product extensions. The bounded
clock is unchanged on [gamma/3,2 gamma/3]; its tails lie where the original
cutoff/core functions are respectively constant or zero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1700000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalBounded
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualIncomingBallNative001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG02.Outgoing809
open GG39bOriginalNative GG39bNativeCapScalar GG39bOriginalSeam GG39bOriginalEnds
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem outgoing_copy (p : OutgoingProductCollar x d n) :
    outgoingProjection x d n S (outgoingFullPiece x d n p)=
      copy x d n S (capAttachmentOriginalPoint x d S.completion (p.1.val.2,p.2)) := by
  have hp : (capBranchedProjection x d n (outgoingFullProductMap x d n p).val.2).val=
      (capAttachmentCapPoint x d (p.1.val.2,p.2)).val := by
    rw [(outgoingFullProductMap x d n p).property,outgoingFullProductMap_parameter]
  calc
    outgoingProjection x d n S (outgoingFullPiece x d n p)=
        Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
          (capAttachmentCapPoint x d (p.1.val.2,p.2)) :=
      congrArg (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion) (Subtype.ext hp)
    _=copy x d n S (capAttachmentOriginalPoint x d S.completion (p.1.val.2,p.2)) :=
      seam_exact x d n S (.inl (p.1.val.2,p.2))

theorem incoming_original_value (p : UnitS3×capAttachmentTimeOpen x d) :
    (incomingAttachmentOriginalPoint x d S.completion (incomingNativeSphereMap n p.1,p.2)).val=
      incomingPosting x d n (p.1,capAttachmentShift x d p.2) := rfl

theorem outgoing_original_value (p : OutgoingProductCollar x d n) :
    (capAttachmentOriginalPoint x d S.completion (p.1.val.2,p.2)).val=
      outgoingPosting x d n (p.1,capAttachmentShift x d p.2) := rfl

def smallClock (t : ℝ) : outgoingSmallTime B.gamma :=
  ⟨GG39bClockClamp.bounded B.gamma (t-2),GG39bClockClamp.bounded_mem B.gamma (t-2) B.gamma_pos⟩

theorem smallClock_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (smallClock x d n S hn anchor B) := by
  apply (ContMDiff.subtypeVal_comp_iff (outgoingSmallTime B.gamma) _).mp
  exact ((GG39bClockClamp.bounded_smooth B.gamma).comp (contDiff_id.sub contDiff_const)).contMDiff

def attachmentClock (t : ℝ) : capAttachmentTimeOpen x d :=
  outgoingSmallTimeToAttachment x d B.gamma B.gamma_lt_width.le (smallClock x d n S hn anchor B t)
def positiveClock (t : ℝ) : Completion.PositiveTime := capAttachmentShift x d (attachmentClock x d n S hn anchor B t)

def incomingNative (f : ActualTwoCapAttachment x d S.completion→ℝ) (p : IncomingBoundary×ℝ) : ℝ :=
  f (incomingCollarProjection x d n S (p.1,attachmentClock x d n S hn anchor B p.2))

def outgoingPoint (p : OutgoingBoundary x d n×ℝ) : actual962FullPiece x d n :=
  outgoingFullPiece x d n (p.1,attachmentClock x d n S hn anchor B p.2)
def outgoingNative (f : ActualTwoCapAttachment x d S.completion→ℝ) (p : OutgoingBoundary x d n×ℝ) : ℝ :=
  f (outgoingProjection x d n S (outgoingPoint x d n S hn anchor B p))

variable (f : ActualTwoCapAttachment x d S.completion→ℝ)
  (hf : (GC10Primitive1085.calculus (actual1085Atlas x d n S hn B.D)).regular f)

include hf in
theorem incomingNative_smooth : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (incomingNative x d n S hn anchor B f) :=
  (incoming_collar_smooth x d n S hn anchor B f hf).comp
    (contMDiff_id.prodMap ((outgoingSmallTimeToAttachment_smooth x d B.gamma B.gamma_lt_width.le).comp
      (smallClock_smooth x d n S hn anchor B)))

theorem outgoingPoint_smooth (hS : S.GeometryConditions) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingPoint x d n S hn anchor B) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (actual962FullPiece x d n) _).mp
  exact (sameOutgoingAcceptedProductCap_smooth x d n S hn anchor B hS).comp
    (contMDiff_id.prodMap (smallClock_smooth x d n S hn anchor B))

include hf in
theorem outgoingNative_smooth (hS : S.GeometryConditions) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel 𝓘(ℝ) ∞ (outgoingNative x d n S hn anchor B f) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (outgoing_smooth x d n S hn anchor B f hf).comp (outgoingPoint_smooth x d n S hn anchor B hS)

theorem incomingNative_readback (p : IncomingBoundary×ℝ) : incomingNative x d n S hn anchor B f p=
    GG39bOriginalPartition.transport x d n S f
      (incomingPosting x d n (p.1,positiveClock x d n S hn anchor B p.2)) := by
  unfold incomingNative
  rw [incoming_copy]
  exact (GG39bOriginalPartition.transport_at_retained x d n S f _).symm

theorem outgoingNative_readback (p : OutgoingBoundary x d n×ℝ) : outgoingNative x d n S hn anchor B f p=
    GG39bOriginalPartition.transport x d n S f
      (outgoingPosting x d n (p.1,positiveClock x d n S hn anchor B p.2)) := by
  unfold outgoingNative outgoingPoint
  rw [outgoing_copy]
  exact (GG39bOriginalPartition.transport_at_retained x d n S f _).symm

theorem positiveClock_low (t : ℝ) (ht : t≤(sameBandLevels x d n S hn anchor B).low) :
    (positiveClock x d n S hn anchor B t).val≤(sameBandLevels x d n S hn anchor B).low := by
  have hh := GG39bClockClamp.bounded_low B.gamma (t-2) B.gamma_pos
    (show t-2≤B.gamma/3 by change t≤2+B.gamma/3 at ht;linarith)
  change 2+GG39bClockClamp.bounded B.gamma (t-2)≤2+B.gamma/3
  linarith

theorem positiveClock_high (t : ℝ) (ht : (sameBandLevels x d n S hn anchor B).high≤t) :
    (sameBandLevels x d n S hn anchor B).high≤(positiveClock x d n S hn anchor B t).val := by
  have hh := GG39bClockClamp.bounded_high B.gamma (t-2) B.gamma_pos
    (show 2*B.gamma/3≤t-2 by change 2+2*B.gamma/3≤t at ht;linarith)
  change 2+2*B.gamma/3≤2+GG39bClockClamp.bounded B.gamma (t-2)
  linarith

theorem positiveClock_identity (t : ℝ) (ht : t∈Icc (sameBandLevels x d n S hn anchor B).low
    (sameBandLevels x d n S hn anchor B).high) : (positiveClock x d n S hn anchor B t).val=t := by
  have hh := GG39bClockClamp.bounded_identity B.gamma (t-2) B.gamma_pos
    (show t-2∈Icc (B.gamma/3) (2*B.gamma/3) by
      change t∈Icc (2+B.gamma/3) (2+2*B.gamma/3) at ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  change 2+GG39bClockClamp.bounded B.gamma (t-2)=t
  rw [hh]
  ring

#print axioms incomingNative_smooth
#print axioms outgoingNative_smooth
#print axioms incomingNative_readback
#print axioms outgoingNative_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalBounded

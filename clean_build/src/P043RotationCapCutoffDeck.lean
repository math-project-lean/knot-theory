import P043RotationIncomingCapCutoff
import P043RotationOutgoingCapCutoff
import P037OutgoingCapDeckReadback
import P053E29OriginalPhysicalCylinderProjection


/-! The entire auxiliary cutoff retains the actual finite deck action.
On the cap piece this is invariance of the physical branched projection;
on the attached tail it is invariance of the original boundary projection.
The two literal readings cover every point, including both axes and tips. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapCutoffDeck
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct GG39bOriginalEnds
open GG39bOriginalBounded
open GG39bNativeCapScalar Geometry.GG41Original Geometry.GG41Product
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort
open P037OriginalFlat P037ActualNative P037ActualProductDeck P043RotationPhysicalCutoff
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

namespace Incoming
open P043RotationIncomingCapCutoff
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le

theorem theta_positive (p : ActualIncomingNativeCap x d) :
    theta x d n S hn anchor B (positiveDeck x d n p)=theta x d n S hn anchor B p := by
  have hp : p∈range (capPoint x d)∪range (shortTailPoint x d B.gamma B.gamma_lt_width.le) := by
    rw [cap_shortTail_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le]
    trivial
  rcases hp with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · rw [positiveDeck_cap,theta_cap,theta_cap]
    change thetaC x d n S hn anchor B
      (Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incomingMetricDeck n 1 a)))=_
    rw [incomingMetricDeck_cover n hn 1]
    rfl
  · change theta x d n S hn anchor B
      (nativeRotation x d (deckCircle n 1)
        (shortTailPoint x d B.gamma B.gamma_lt_width.le q))=_
    rw [nativeRotation_shortTail,theta_tail,theta_tail,incomingCutoff_clamped,
      incomingCutoff_clamped]
    apply congrArg (cutoff x d n S hn anchor B)
    exact incoming_projection_invariant x d n hn
      (q.1,positiveClock x d n S hn anchor B (2-q.2.val))

theorem theta_signed (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    letI := CS
    theta x d n S hn anchor B
      (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k p)=
      theta x d n S hn anchor B p := by
  letI := CS
  have h : Semiconj (theta x d n S hn anchor B) (positiveDeck x d n) id :=
    theta_positive x d n S hn anchor B
  change theta x d n S hn anchor B
    (nativeIterateHomeomorph (positiveDeck x d n) k.val p)=_
  rw [nativeIterateHomeomorph_apply]
  simpa using h.iterate_right k.val p

theorem f_signed (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    letI := CS
    f x d n S hn anchor B
      (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k p)=
      f x d n S hn anchor B p := by
  letI := CS
  exact congrArg entryF (theta_signed x d n S hn anchor B k p)

theorem g_signed (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    letI := CS
    g x d n S hn anchor B
      (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k p)=
      g x d n S hn anchor B p := by
  letI := CS
  exact congrArg entryG (theta_signed x d n S hn anchor B k p)
end Incoming

namespace Outgoing
open P043RotationOutgoingCapCutoff P037OutgoingCapDeck
variable (hS : S.GeometryConditions)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn

theorem theta_signed (k : ZMod n) (p : N) :
    letI := CS
    theta x d n S hn anchor B hS
      (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k p)=
      theta x d n S hn anchor B hS p := by
  letI := CS
  have hp : p∈range (leftInclusion (outgoingActualNativeOverlap x d n hn))∪
      range (actualGG40SignedTailPosting x d n hn S anchor B) := by
    rw [actualGG40SignedTailPosting_cover x d n hn S anchor B]
    trivial
  rcases hp with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · rw [finite_cap_posting,theta_cap,theta_cap]
    apply congrArg (thetaC x d n S hn anchor B)
    apply congrArg (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion)
    apply Subtype.ext
    exact congrArg (fun b : KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4 => b.val)
      (capIterate_projection x d n k.val a)
  · rw [outgoingTail_action,theta_tail,theta_tail,outgoingCutoff_clamped,
      outgoingCutoff_clamped]
    apply congrArg (cutoff x d n S hn anchor B)
    change openEndMap true
      ((outgoingBoundaryAction n x d hn k q.1).val.2,
        positiveClock x d n S hn anchor B (2-q.2.val))=_
    rw [show (outgoingBoundaryAction n x d hn k q.1).val.2=q.1.val.2 from
      P043PhysicalCylinderProjection.Outgoing.boundary_projection_deck x d n hn k q.1]
    rfl

theorem f_signed (k : ZMod n) (p : N) :
    letI := CS
    f x d n S hn anchor B hS
      (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k p)=
      f x d n S hn anchor B hS p := by
  letI := CS
  exact congrArg entryF (theta_signed x d n S hn anchor B hS k p)

theorem g_signed (k : ZMod n) (p : N) :
    letI := CS
    g x d n S hn anchor B hS
      (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k p)=
      g x d n S hn anchor B hS p := by
  letI := CS
  exact congrArg entryG (theta_signed x d n S hn anchor B hS k p)
end Outgoing

#print axioms Incoming.f_signed
#print axioms Outgoing.f_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapCutoffDeck

import P053N12OriginalActualWeightMatching
import P043IncomingPhysicalChannel
import P043OutgoingPhysicalChannel
import P043IncomingCylinderChannel
import P043OutgoingCylinderChannel

/-! Actual-channel weight equalities on every nonzero cap-to-cylinder
and original-to-cylinder entry of the rotation. Original S.delta is fixed
by the admitted source weight; each auxiliary outward rate stays independent. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01PhysicalWeightMatching
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037ActualNative P037OriginalFlat P037BandMaps P037BandPoints P037IncomingAuxiliary
open P037IncomingGeometry P037IncomingShort P037Postings
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.P043OriginalWeight P043N01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)

namespace Incoming
local notation "rate" => effectiveRate (reducible:=reducible) (delta:=S.delta) false
local notation "Cap" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 rate
local notation "D" => P043IncomingCylinderChannel.originalChannel x d n hn S hS hAb anchor B D26 hphi

theorem cap_cylinder_active (mu : ℝ) (q : ShortTail B.gamma)
    (hq : -5*B.gamma/6≤q.2.val) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (Cap mu).weight.val (physicalProjection x d n
        (shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le q))=
      (D mu).weight.val (P043PhysicalCylinderProjection.Incoming.projection n (q.1,2-q.2.val)) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  rw [P043IncomingPhysicalChannel.original_weight]
  exact P043N01CapWeights.Incoming.value_posted x d n hn S anchor B rate mu q hq

theorem original_cylinder_active (mu : ℝ) (p : IncomingBoundary×Completion.PositiveTime)
    (hp : 2+B.gamma/3≤p.2.val) :
    (D mu).weight.val (P043PhysicalCylinderProjection.Incoming.projection n (p.1,p.2.val))=
      (originalBaseWeight S hphi).val (GG39bOriginalEnds.incomingPosting x d n p) :=
  P043N01ActualWeightMatching.Incoming.cylinder_original_active_tail x d n hn S anchor B hphi mu p hp

theorem cap_original_common (mu : ℝ) (p : IncomingBoundary×BandOffset B.gamma) :
    (Cap mu).weight.val (physicalProjection x d n (incomingCapPoint x d n hn S anchor B p))=
      (originalBaseWeight S hphi).val (GG39bOriginalEnds.incomingPosting x d n
        (p.1,P043N01ActualWeightMatching.bandPositiveTime x d n hn S anchor B p.2)) := by
  rw [P043IncomingPhysicalChannel.original_weight]
  exact P043N01ActualWeightMatching.Incoming.cap_original_common_band x d n hn S anchor B hphi mu p
end Incoming

namespace Outgoing
local notation "rate" => effectiveRate (reducible:=reducible) (delta:=S.delta) true
local notation "Cap" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 rate
local notation "D" => P043OutgoingCylinderChannel.originalChannel x d n hn S hS hAb anchor B D26 hphi

theorem cap_cylinder_active (mu : ℝ) (q : OutgoingBoundary x d n×gg40SignedTailTime B.gamma)
    (hq : -5*B.gamma/6≤q.2.val) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (Cap mu).weight.val (outgoingNativeToPhysical x d n hn
        (outgoingTailPosting x d n hn S anchor B hS q))=
      (D mu).weight.val (P043PhysicalCylinderProjection.Outgoing.projection x d n (q.1,2-q.2.val)) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  rw [P043OutgoingPhysical.original_weight]
  exact P043N01CapWeights.Outgoing.value_posted x d n hn S hS anchor B rate mu q hq

theorem original_cylinder_active (mu : ℝ) (p : OutgoingBoundary x d n×Completion.PositiveTime)
    (hp : 2+B.gamma/3≤p.2.val) :
    (D mu).weight.val (P043PhysicalCylinderProjection.Outgoing.projection x d n (p.1,p.2.val))=
      (originalBaseWeight S hphi).val (GG39bOriginalEnds.outgoingPosting x d n p) :=
  P043N01ActualWeightMatching.Outgoing.cylinder_original_active_tail x d n hn S anchor B hphi mu p hp

theorem cap_original_common (mu : ℝ) (p : OutgoingBoundary x d n×BandOffset B.gamma) :
    (Cap mu).weight.val (outgoingNativeToPhysical x d n hn (outgoingCapPoint x d n hn S anchor B p))=
      (originalBaseWeight S hphi).val (GG39bOriginalEnds.outgoingPosting x d n
        (p.1,P043N01ActualWeightMatching.bandPositiveTime x d n hn S anchor B p.2)) := by
  rw [P043OutgoingPhysical.original_weight]
  exact P043N01ActualWeightMatching.Outgoing.cap_original_common_band x d n hn S hS anchor B hphi mu p
end Outgoing

#print axioms Incoming.cap_cylinder_active
#print axioms Incoming.original_cylinder_active
#print axioms Outgoing.cap_cylinder_active
#print axioms Outgoing.original_cylinder_active
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01PhysicalWeightMatching

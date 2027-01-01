import P043N01PhysicalWeightMatching
import P043CoreCapCylinderCutoffSupport

/-! The actual I13 weights agree exactly wherever the true f column is
nonzero. The cutoff's upper plateau supplies the admitted active clock. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedCapCylinderMatching
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037ActualNative P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P043RotationPhysicalCutoff KnotHolonomy.P043OriginalWeight
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : ℝ)
namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "rate" => effectiveRate (reducible:=reducible) (delta:=S.delta) false
local notation "Cap" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 rate mu
local notation "Cyl" => P043IncomingCylinderChannel.originalChannel x d n hn S hS hAb anchor B D26 hphi mu
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B

include hphi in
theorem active (p : IncomingCylinder) (hp : fZ p≠0) : letI := CS;
    (Cap).weight.val (physicalProjection x d n (F p))=
      (Cyl).weight.val (P043PhysicalCylinderProjection.Incoming.projection n p) := by
  letI := CS
  have ht : p.2<2+2*B.gamma/3 := by
    by_contra hh
    exact hp (incoming_upper x d n S hn anchor B p (le_of_not_gt hh)).1
  have htF : p.2<2+B.gamma := by have hgamma : 0<B.gamma := B.gamma_pos; linarith
  let q : ShortTail B.gamma := (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [htF]⟩)
  have hq : -5*B.gamma/6≤q.2.val := by
    change -5*B.gamma/6≤2-p.2
    have hgamma : 0<B.gamma := B.gamma_pos
    linarith
  have hclock : (q.1,2-q.2.val)=p := by
    apply Prod.ext
    · rfl
    · change 2-(2-p.2)=p.2
      ring
  rw [P043RotationIncomingCylinderPosting.toCap_value x d n S hn anchor B p htF]
  have hh := P043N01PhysicalWeightMatching.Incoming.cap_cylinder_active
    x d n hn S hS hAb anchor B D26 hphi mu q hq
  rw [hclock] at hh
  exact hh
end Incoming
namespace Outgoing
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "rate" => effectiveRate (reducible:=reducible) (delta:=S.delta) true
local notation "Cap" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 rate mu
local notation "Cyl" => P043OutgoingCylinderChannel.originalChannel x d n hn S hS hAb anchor B D26 hphi mu
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "fZ" => fOutgoing x d n S hn anchor B

include hphi in
theorem active (p : OutgoingCylinder x d n) (hp : fZ p≠0) : letI := CS;
    (Cap).weight.val (outgoingNativeToPhysical x d n hn (F p))=
      (Cyl).weight.val (P043PhysicalCylinderProjection.Outgoing.projection x d n p) := by
  letI := CS
  have ht : p.2<2+2*B.gamma/3 := by
    by_contra hh
    exact hp (outgoing_upper x d n S hn anchor B p (le_of_not_gt hh)).1
  have htF : p.2<2+B.gamma := by have hgamma : 0<B.gamma := B.gamma_pos; linarith
  let q : OutgoingBoundary x d n×gg40SignedTailTime B.gamma :=
    (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [htF]⟩)
  have hq : -5*B.gamma/6≤q.2.val := by
    change -5*B.gamma/6≤2-p.2
    have hgamma : 0<B.gamma := B.gamma_pos
    linarith
  have hclock : (q.1,2-q.2.val)=p := by
    apply Prod.ext
    · rfl
    · change 2-(2-p.2)=p.2
      ring
  rw [P043RotationOutgoingCylinderPosting.toCap_value x d n hn S anchor B hS p htF]
  have hh := P043N01PhysicalWeightMatching.Outgoing.cap_cylinder_active
    x d n hn S hS hAb anchor B D26 hphi mu q hq
  rw [hclock] at hh
  exact hh
end Outgoing
#print axioms Incoming.active
#print axioms Outgoing.active
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedCapCylinderMatching

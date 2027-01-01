import P053N12OriginalIncomingPhysicalChannel
import P053N12OriginalOutgoingPhysicalChannel
import P053N12OriginalIncomingCylinderChannel
import P053N12OriginalOutgoingCylinderChannel
import P053N12OriginalCompactChannel

/-! The actual N01 channel tuple on the single unchanged Paired witness.
The two independent outward rates are retained; original tail rates are
exactly the admitted S.delta on reducible ends and zero otherwise. All
constituent values are the previously constructed physical channels. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 160000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01ActualChannels
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P036OriginalTargetDensity P037SameWitness KnotHolonomy.P043OriginalWeight
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

def caps (side : Bool) : OriginalNativeAnalyticChannel :=
  match side with
  | false => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26
      (effectiveRate (reducible:=reducible) (delta:=S.delta) false) (mu false)
  | true => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26
      (effectiveRate (reducible:=reducible) (delta:=S.delta) true) (mu true)

def cylinders (side : Bool) : OriginalNativeAnalyticChannel :=
  match side with
  | false => P043IncomingCylinderChannel.originalChannel x d n hn S hS hAb anchor w.B D26 hphi (mu false)
  | true => P043OutgoingCylinderChannel.originalChannel x d n hn S hS hAb anchor w.B D26 hphi (mu true)

/-- The compact receiver is literally the original N11 constructor at the
same w.Q, original late reduction, proved first-arrow law and constructed
same-Q weight. -/
def compact (pos : PositiveNormalConvention S)
    (hReduction : ReductionEndCondition S.bundle S.normalReduction) : OriginalNativeAnalyticChannel :=
  P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hReduction

#print axioms caps
#print axioms cylinders
#print axioms compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01ActualChannels

import P037ActualPhysicalFlat

/-! The actual four native total bundles carry the original finite action.
The carrier index chooses four distinct geometric spaces and never replaces
one cap or boundary by the other. The same original initial fibre supplies
rank, bracket, metric, Cartan line and LOWER root action in every case. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
open Set Function
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17 GG41Original GG41Product P037OriginalFlat
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply

inductive AuxiliaryComponent
  | outgoingCap | incomingCap | outgoingCylinder | incomingCylinder
  deriving DecidableEq, Fintype

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def AuxiliaryCarrier : AuxiliaryComponent → Type
  | .outgoingCap => ActualOutgoingAuxiliaryNativeCap x d n hn
  | .incomingCap => ActualIncomingNativeCap x d
  | .outgoingCylinder => OutgoingCylinder x d n
  | .incomingCylinder => IncomingCylinder

instance auxiliaryCarrierTopology (c : AuxiliaryComponent) :
    TopologicalSpace (AuxiliaryCarrier x d n hn c) := by
  cases c <;> dsimp only [AuxiliaryCarrier] <;> exact inferInstance

def auxiliaryPositive : (c : AuxiliaryComponent) →
    AuxiliaryCarrier x d n hn c ≃ₜ AuxiliaryCarrier x d n hn c
  | .outgoingCap => outgoingActualPositiveDeckHomeomorph x d n hn
  | .incomingCap => P037IncomingGeometry.positiveDeck x d n
  | .outgoingCylinder => outgoingCylinderPositive x d n hn
  | .incomingCylinder => incomingCylinderPositive n

theorem auxiliaryPositive_period (c : AuxiliaryComponent)
    (p : AuxiliaryCarrier x d n hn c) :
    (auxiliaryPositive x d n hn c)^[n] p = p := by
  cases c with
  | outgoingCap => exact outgoingActualPositiveDeck_iterate_period x d n hn p
  | incomingCap => exact P037IncomingGeometry.positiveDeck_period x d n hn p
  | outgoingCylinder => exact outgoingCylinderPositive_period x d n hn p
  | incomingCylinder => exact incomingCylinderPositive_period n hn p

variable [NeZero n]

def auxiliaryFiniteDeck (c : AuxiliaryComponent) (k : ZMod n) :=
  nativeFiniteDeck (auxiliaryPositive x d n hn c) k

theorem auxiliaryFiniteDeck_zero (c : AuxiliaryComponent)
    (p : AuxiliaryCarrier x d n hn c) : auxiliaryFiniteDeck x d n hn c 0 p = p :=
  nativeFiniteDeck_zero (auxiliaryPositive x d n hn c) p

theorem auxiliaryFiniteDeck_add (c : AuxiliaryComponent) (k l : ZMod n)
    (p : AuxiliaryCarrier x d n hn c) :
    auxiliaryFiniteDeck x d n hn c (k+l) p =
      auxiliaryFiniteDeck x d n hn c k (auxiliaryFiniteDeck x d n hn c l p) :=
  nativeFiniteDeck_add (auxiliaryPositive x d n hn c) (auxiliaryPositive_period x d n hn c) k l p

universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)

def auxiliaryTotalDeck (c : AuxiliaryComponent) (k : ZMod n) :
    NativeTotalSpace x d S hS hAb anchor (AuxiliaryCarrier x d n hn c) ≃ₜ
      NativeTotalSpace x d S hS hAb anchor (AuxiliaryCarrier x d n hn c) :=
  totalDeck x d S hS hAb anchor D26 (auxiliaryFiniteDeck x d n hn c) k

theorem auxiliaryTotalDeck_zero (c : AuxiliaryComponent)
    (p : NativeTotalSpace x d S hS hAb anchor (AuxiliaryCarrier x d n hn c)) :
    auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c 0 p = p :=
  totalDeck_zero x d S hS hAb anchor D26 _ (auxiliaryFiniteDeck_zero x d n hn c) p

theorem auxiliaryTotalDeck_add (c : AuxiliaryComponent) (k l : ZMod n)
    (p : NativeTotalSpace x d S hS hAb anchor (AuxiliaryCarrier x d n hn c)) :
    auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c (k+l) p =
      auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k
        (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c l p) :=
  totalDeck_add x d S hS hAb anchor D26 _ (auxiliaryFiniteDeck_add x d n hn c) k l p

theorem auxiliaryTotalDeck_base (c : AuxiliaryComponent) (k : ZMod n)
    (p : NativeTotalSpace x d S hS hAb anchor (AuxiliaryCarrier x d n hn c)) :
    (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k p).1 =
      auxiliaryFiniteDeck x d n hn c k p.1 := rfl

theorem auxiliaryTotalDeck_coefficient (c : AuxiliaryComponent) (k : ZMod n)
    (p : NativeTotalSpace x d S hS hAb anchor (AuxiliaryCarrier x d n hn c)) :
    (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k p).2 =
      signedTransport x d S hS hAb anchor D26 k p.2 := rfl

theorem auxiliaryTotalDeck_metric (c : AuxiliaryComponent) (k : ZMod n)
    (p : AuxiliaryCarrier x d n hn c) (v w : InitialFibre x d S hS hAb anchor) :
    inner ℝ (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k (p,v)).2
      (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k (p,w)).2 = inner ℝ v w :=
  signedTransport_metric x d S hS hAb anchor D26 k v w

theorem auxiliaryTotalDeck_bracket (c : AuxiliaryComponent) (k : ZMod n)
    (p : AuxiliaryCarrier x d n hn c) (v w : InitialFibre x d S hS hAb anchor) :
    (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k (p,originalFibreBracket v w)).2 =
      originalFibreBracket
        (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k (p,v)).2
        (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k (p,w)).2 :=
  signedTransport_bracket x d S hS hAb anchor D26 k v w

theorem auxiliaryTotalDeck_Cartan (c : AuxiliaryComponent) (k : ZMod n)
    (p : AuxiliaryCarrier x d n hn c) :
    (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k (p,Cartan S hS hAb anchor)).2 =
      Cartan S hS hAb anchor := signedTransport_Cartan x d S hS hAb anchor D26 k

theorem auxiliaryTotalDeck_LOWER (c : AuxiliaryComponent) (k : ZMod n)
    (p : AuxiliaryCarrier x d n hn c) (a : ℂ) :
    (auxiliaryTotalDeck x d n hn S hS hAb anchor D26 c k (p,lower S hS hAb anchor a)).2 =
      lower S hS hAb anchor ((lowerGeneratorCharacter x.omega)^k.val*a) :=
  signedTransport_LOWER x d S hS hAb anchor D26 k a

#print axioms auxiliaryTotalDeck
#print axioms auxiliaryTotalDeck_add
#print axioms auxiliaryTotalDeck_LOWER
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative

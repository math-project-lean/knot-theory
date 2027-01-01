import P053AuxiliaryGlobalDeck

/-! The original global deck fixes the actual physical projection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 50000
open Function
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG41Original P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary GG39bActualDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (anchor : Circle) (hn : 0 < n) (G : GG41OriginalSelection x d n S hn anchor)

theorem auxiliaryGlobalDeck_outgoingCap (k : ZMod n)
    (p : Carrier x d hn .outgoingCap) :
    auxiliaryGlobalDeck x d S hS anchor hn G .outgoingCap k p =
      nativeFiniteDeck (outgoingActualPositiveDeckHomeomorph x d n hn) k p := rfl

theorem auxiliaryGlobalDeck_incomingCap (k : ZMod n)
    (p : Carrier x d hn .incomingCap) :
    auxiliaryGlobalDeck x d S hS anchor hn G .incomingCap k p =
      P037IncomingGeometry.finiteDeck x d k p := rfl

theorem auxiliaryGlobalDeck_outgoingCylinder (k : ZMod n)
    (p : Carrier x d hn .outgoingCylinder) :
    auxiliaryGlobalDeck x d S hS anchor hn G .outgoingCylinder k p =
      nativeFiniteDeck (outgoingCylinderPositive x d n hn) k p := rfl

theorem auxiliaryGlobalDeck_incomingCylinder (k : ZMod n)
    (p : Carrier x d hn .incomingCylinder) :
    auxiliaryGlobalDeck x d S hS anchor hn G .incomingCylinder k p =
      nativeFiniteDeck (incomingCylinderPositive n) k p := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.auxiliaryGlobalDeck_outgoingCap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.auxiliaryGlobalDeck_incomingCap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.auxiliaryGlobalDeck_outgoingCylinder
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.auxiliaryGlobalDeck_incomingCylinder

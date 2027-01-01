import P043SourceIncomingPhysicalReadPrefix

/-! Original helper P043OriginalOutgoingPhysicalInverse; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The outgoing SOURCE inverse on the literal N01 physical-cylinder
receiver. The proved signed quotient equivalence lifts the input to its
unchanged full native core before the actual physical end descent. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalInverse
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative P037ActualProductDeck
open P039FlatSignedSource P043RotationNativeCoordinates
open P043OriginalOutgoingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "h0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ht" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B
local notation "channel" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26

p043_incoming_canonical_observe "physical_ends_018"
def cylinderEquivalence (delta mu : ℝ) :
    SignedCore x d S hS hAb anchor D26 J C cv F≃ₗ[ℝ](channel delta mu).SourceCore :=
  P043CoreCapCylinderPhysicalSource.Outgoing.cylinderEquivalence
    x d n hn S hS hAb anchor w.B D26 delta mu

p043_incoming_canonical_observe "physical_ends_019"
def liftCore (delta mu : ℝ) :
    (channel delta mu).SourceCore→ₗ[ℝ]OrderedCore x d S hS hAb anchor J C cv 1 :=
  (signedInclusion x d S hS hAb anchor D26 J C cv F).comp
    (cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm.toLinearMap

p043_incoming_canonical_observe "physical_ends_020"
def liftCore_signed (delta mu : ℝ) (s : (channel delta mu).SourceCore) :=
  signedInclusion_signed x d S hS hAb anchor D26 J C cv F
    ((cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm s)

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

p043_incoming_canonical_observe "physical_ends_021"
def sourceLinear (delta mu : ℝ) :
    (channel delta mu).SourceCore→ₗ[ℝ]OriginalCore S 1 R1 :=
  (P043OriginalOutgoingInverseCore.sourceLinear x d n S hS hAb hPositive anchor hn w D26 R1).comp
    (cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm.toLinearMap

p043_incoming_canonical_observe "physical_ends_022"
def sourceLinear_physical (delta mu : ℝ) (s : (channel delta mu).SourceCore) :=
  P043OriginalOutgoingInverseCore.sourceLinear_physical x d n S hS hAb hPositive anchor hn w D26 R1
    ((cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm s)

#print axioms sourceLinear
#print axioms sourceLinear_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalInverse

end
end SourceAssemblyPart3

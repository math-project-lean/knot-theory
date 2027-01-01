import P043SourceLocalInversePhysicalEndsTail
set_option linter.unusedSectionVars false

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart2
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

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
-- Reactivate the exact original dictionaries stored in the qualified prefix.
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalInverse.instT2SpaceOutgoingBoundary_p043InverseOutgoingPhysicalColumn
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalInverse.instChartedSpaceBoundaryCoordOutgoingBoundary_p043InverseOutgoingPhysicalColumn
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

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

p043_incoming_canonical_observe "physical_ends_024"
def sourceLinear_outside (delta mu : ℝ) (s : (channel delta mu).SourceCore)
    (q : Complement S.completion) (hq : q∉range (posting x d n S)) :=
  let hPhysical := sourceLinear_physical x d n S hS hAb hPositive anchor hn w D26 R1 delta mu s
  let hPoint := congrFun hPhysical q
  let hOutside := P043OriginalOutgoingInverseTensor.tensor_outside x d n S hS hAb anchor hn w.B
    (signedInclusion x d S hS hAb anchor D26 J C cv F
      ((cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm s)) q hq
  hPoint.trans hOutside

#print axioms sourceLinear
#print axioms sourceLinear_physical
#print axioms sourceLinear_deep
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalInverse

end
end SourceAssemblyPart3

end P043SourceLocalInverseAssemblyPart2

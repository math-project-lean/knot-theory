import P043OriginalIncomingPhysicalMaps
import P043FunctionTransportRead

/-! The actual incoming A-to-cylinder source column on the literal N01
physical quotient channel, with the unchanged signed original core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalForward
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "channel" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ)

abbrev source_lift_read (s : OriginalCore S 1 R1) :=
  P043FunctionTransportRead.read_comp
    (sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu)
    (cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu)
    (cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm
    (P043OriginalIncomingCylinderCore.signedLinear x d n S hS hAb anchor hR tau hn w pos D26 R1)
    (P043OriginalIncomingCylinderCore.signedCore x d n S hS hAb anchor hR tau hn w pos D26 R1)
    (sourceLinear_apply x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu)
    (P043OriginalIncomingCylinderCore.signedLinear_apply x d n S hS hAb anchor hR tau hn w pos D26 R1)
    (cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm_apply_apply
    (P039FlatSignedSource.signedInclusion x d S hS hAb anchor D26 J C cv F)
    (P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R1)
    (P043OriginalIncomingCylinderCore.signedCore_read x d n S hS hAb anchor hR tau hn w pos D26 R1) s

abbrev source_tangent_read (s : OriginalCore S 1 R1)
    (p : UnitS3×ℝ)
    (hp : p∈P043OriginalIncomingCylinderLocal.known x d n) (v : Fin 1→Model 3×ℝ) :=
  (congrArg (fun c => P043RotationNativeCoordinates.tangent x d S hS hAb anchor J C cv c p v)
    (source_lift_read x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s)).trans
      (P043OriginalIncomingCylinderCore.core_tangent_read x d n S hS hAb anchor hR tau hn w R1 s p hp v)

#print axioms sourceLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalForward

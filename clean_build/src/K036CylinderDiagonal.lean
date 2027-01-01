import P053KernelApplication
import P043SourceLocalInversePrefixAssembly02
import P043SourceIncomingPhysicalReadPrefix
import P043CanonicalOutgoingColumnRead
import P043InverseOutgoingPhysicalColumn
import P043SourceLocalInversePhysicalEndsAssembly
import P043SourceLocalInversePhysicalEndsTail
import P043SourceLocalInversePhysical024
import P043SourceLocalInversePhysical025_026
import P043SourceLocalInversePhysical027
import P043GlobalCapCylinderPhysicalReadback
import P043SourceLocalInversePhysical028
import P043SourceLocalInversePhysical029_032
import P043SourceLocalInversePhysical033_039
import P043SourceLocalInversePhysical040_045
import P043SourceLocalInversePhysical046_050
import P043SourceLocalInversePhysical051_053
import P043SourceLocalInversePhysical061_062
import P043SourceLocalInversePhysical054_060
import K036CylinderInverseForward
import K036CylinderForwardInverse
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section P043SourceWholeInverseAssemblyPart2



/-! Original helper P043RotationCylinderDiagonals; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The two actual full-native cylinder diagonal identities. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCylinderDiagonals
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Product Geometry.GG41Original
open P037OriginalFlat P037ActualNative P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P039FlatSignedSource
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (delta mu : ℝ)

private theorem weightedDiagonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y z w : V) {f g : ℝ} (h : f^2 + g^2 = 1)
    (hw : w = y + z) (hy : y = g^2 • x) (hz : z = f^2 • x) : w = x := by
  rw [hw,hy,hz,← add_smul,add_comm,h,one_smul]

namespace Incoming
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "GC" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "GZ" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "liftCore" => P043OriginalIncomingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu
local notation "E" => P043OriginalIncomingPhysicalInverse.cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n

theorem diagonal (s : (Q).SourceCore) : GZ (GC s)+TZ (TC s)=s := by
  apply (E).symm.injective
  apply P043CoreCapCylinderSignedTransport.signedInclusion_injective
    x d S hS hAb anchor D26 SphereTimeModel C cv G
  change liftCore (GZ (GC s)+TZ (TC s))=liftCore s
  refine ((liftCore).map_add _ _).trans ?_
  apply P043RotationPartialCopy.core_eq_of_tangent_eq x d S hS hAb anchor SphereTimeModel C cv
  intro p v
  let hAdd := DFunLike.congr_fun (P043RotationNativeSourceLinearity.tangent_add
    x d S hS hAb anchor SphereTimeModel C cv (liftCore (GZ (GC s))) (liftCore (TZ (TC s))) p) v
  let hG := DFunLike.congr_fun (P043OriginalIncomingSourceRoundtrip.forward_inverse_tangent x d n S hS hAb pos anchor hR tau hn w
      D26 R1 delta mu s p) v
  let hf := P043CoreCapCylinderRoundtrip.Incoming.cylinder_roundtrip_tangent
    x d n hn S hS hAb anchor w.B D26 delta mu delta mu s p v
  let read := fun b => tangent x d S hS hAb anchor SphereTimeModel C cv (liftCore b) p v
  p053_kernel_application (weightedDiagonal (read s) (read (GZ (GC s))) (read (TZ (TC s)))
    (tangent x d S hS hAb anchor SphereTimeModel C cv (liftCore (GZ (GC s)) + liftCore (TZ (TC s))) p v)
    (incoming_circle x d n S hn anchor w.B p)) [hAdd,hG,hf]
end Incoming

namespace Outgoing
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "Q" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "TC" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "GC" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "GZ" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "liftCore" => P043OriginalOutgoingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu
local notation "E" => P043OriginalOutgoingPhysicalInverse.cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn

theorem diagonal (s : (Q).SourceCore) : GZ (GC s)+TZ (TC s)=s := by
  apply (E).symm.injective
  apply P043CoreCapCylinderSignedTransport.signedInclusion_injective
    x d S hS hAb anchor D26 OutgoingNativeProductModel C cv G
  change liftCore (GZ (GC s)+TZ (TC s))=liftCore s
  refine ((liftCore).map_add _ _).trans ?_
  apply P043RotationPartialCopy.core_eq_of_tangent_eq x d S hS hAb anchor OutgoingNativeProductModel C cv
  intro p v
  let hAdd := DFunLike.congr_fun (P043RotationNativeSourceLinearity.tangent_add
    x d S hS hAb anchor OutgoingNativeProductModel C cv (liftCore (GZ (GC s))) (liftCore (TZ (TC s))) p) v
  let hG := DFunLike.congr_fun (P043OriginalOutgoingSourceRoundtrip.forward_inverse_tangent x d n S hS hAb pos anchor hn w
      D26 R1 delta mu s p) v
  let hf := P043CoreCapCylinderRoundtrip.Outgoing.cylinder_roundtrip_tangent
    x d n hn S hS hAb anchor w.B D26 delta mu delta mu s p v
  let read := fun b => tangent x d S hS hAb anchor OutgoingNativeProductModel C cv (liftCore b) p v
  p053_kernel_application (weightedDiagonal (read s) (read (GZ (GC s))) (read (TZ (TC s)))
    (tangent x d S hS hAb anchor OutgoingNativeProductModel C cv (liftCore (GZ (GC s)) + liftCore (TZ (TC s))) p v)
    (outgoing_circle x d n S hn anchor w.B p)) [hAdd,hG,hf]
end Outgoing

#print axioms Incoming.diagonal
#print axioms Outgoing.diagonal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCylinderDiagonals

end
end SourceAssemblyPart3

end P043SourceWholeInverseAssemblyPart2
end K036ReusedSlice0

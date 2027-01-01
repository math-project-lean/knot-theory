import P053KernelApplication
import P043SourceLocalInverseCompactReadbacksPrefixAssembly
import P043SourceLocalInverseIncomingLinearPrefixAssembly
import P043SourceLocalInverseCapsLinearPrefixAssembly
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
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section P043SourceWholeInverseAssemblyPart2



/-! Original helper P043RotationOriginalCrossEnds; exact post-import bytes follow. -/
section SourceAssemblyPart2

/-! The two opposite-end source compositions vanish on the actual full
native channels, including the axes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalCrossEnds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001
  (incomingNativeSphereMap_divisor_iff)
open Geometry.GG26CanonicalFibre Geometry.GG41Product Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationOriginalEndPartition
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (di mi do_ mo : ℝ)
local notation "QI" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 di mi
local notation "QO" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 do_ mo
local notation "GI" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi
local notation "GO" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 do_ mo
local notation "BI" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi
local notation "BO" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 do_ mo
local notation "PI" => P043OriginalIncomingInverseGeometry.posting n x d S
local notation "PO" => P043OriginalOutgoingInverseGeometry.posting x d n S

namespace Outgoing
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "E" => P043OriginalOutgoingPhysicalInverse.cylinderEquivalence x d n S hS hAb anchor hn w D26 do_ mo
local notation "liftCore" => P043OriginalOutgoingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 do_ mo

theorem known_zero (s : (QI).SourceCore) (p : Y×ℝ) (hp : p∈O) :
    tangent x d S hS hAb anchor J C cv (liftCore (GO (BI s))) p=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply ContinuousMultilinearMap.ext
  intro v
  let hSource := P043OriginalOutgoingPhysicalForward.source_tangent_read
    x d n S hS hAb pos anchor hn w D26 R1 do_ mo (BI s) p hp v
  refine hSource.trans ?_
  by_cases hlo : p.2≤2+w.B.gamma/3
  · rw [P043OriginalOutgoingCylinderTensor.tensor_low x d n S hS hAb anchor R1
      (BI s) hn w.B p hlo]
  · have ht2 : 2<p.2 := by linarith [show 0 < w.B.gamma from w.B.gamma_pos,lt_of_not_ge hlo]
    have hreg : p.1.val.2∉range d.representative := hp.resolve_left (not_lt_of_ge ht2.le)
    have hDeepTime : (1 : ℝ) < p.2 := lt_trans (by norm_num : (1 : ℝ) < 2) ht2
    let q : P043OriginalOutgoingInverseGeometry.deep x d n := ⟨p,hreg,hDeepTime⟩
    have houtside : PO q∉range PI := fun hi=>
      Set.disjoint_left.mp (ranges_disjoint x d n S) hi (mem_range_self q)
    have hz := P043OriginalIncomingPhysicalInverse.sourceLinear_outside x d n S hS hAb pos anchor
      hR tau hn w D26 R1 di mi s (PO q) houtside
    let active := P043OriginalOutgoingInverseGeometry.activePoint x d n q
    have hTensorZero : physicalTensor S R1 (BI s)
        (P043OriginalOutgoingCylinderTensor.point x d n S active) = 0 := hz
    let input : Fin 1 → Model 4 := fun k => mfderiv J (𝓡 4)
      (P043OriginalOutgoingCylinderTensor.point x d n S) active (v k)
    let hZero := (DFunLike.congr_fun hTensorZero input).trans
      (ContinuousMultilinearMap.zero_apply input)
    let hRegular := P043OriginalOutgoingCylinderTensor.regularTensor_apply x d n S hS hAb anchor R1 (BI s) active v
    let e := (P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor active).symm
    let hR0 := hRegular.trans ((congrArg e hZero).trans (map_zero e))
    let hT := DFunLike.congr_fun
      (P043OriginalOutgoingCylinderTensor.tensor_active x d n S hS hAb anchor R1 (BI s) hn w.B active) v
    let r := P043RotationPhysicalCutoff.gOutgoing x d n S hn anchor w.B p
    let hWeighted := congrArg (fun a => r • a) hR0
    p053_kernel_application (hT.trans (hWeighted.trans (smul_zero r))) []

theorem after_incoming (s : (QI).SourceCore) : GO (BI s)=0 := by
  apply (E).symm.injective
  apply P043CoreCapCylinderSignedTransport.signedInclusion_injective
    x d S hS hAb anchor D26 J C cv (outgoingCylinderFiniteDiffeomorph x d n hn)
  change liftCore (GO (BI s))=liftCore 0
  have hLiftZero := LinearMap.map_zero (liftCore)
  refine Eq.trans ?_ hLiftZero.symm
  apply P043NativeLocalTensorCore.core_ext_on_tangent x d S hS hAb anchor J C cv O
    (P043OriginalOutgoingCylinderCore.chart_dense x d n S hS anchor hn w)
  intro p hp
  refine (known_zero x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi do_ mo s p hp).trans ?_
  apply ContinuousMultilinearMap.ext
  intro v
  rfl
end Outgoing

#print axioms Outgoing.after_incoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalCrossEnds

end
end SourceAssemblyPart2

end P043SourceWholeInverseAssemblyPart2
end K036ReusedSlice0

import FastBound
import P043GlobalOriginalEnergySupport
import P043GlobalRegularEnergyAssembly
import P043CylinderCutoffCovariantBounds
import P043GlobalLocalEnergyTools
import P043OriginalIncomingPhysicalTarget
import P043OriginalIncomingPhysicalTargetValue
import P043OriginalOutgoingPhysicalSource
import P043OriginalOutgoingPhysicalForward
import P043GlobalOrderedChannelEnergy
import P043GlobalEndIntegrationAssembly
import P043GlobalCylinderEnergy
import P043GlobalIncomingCylinderReadbackPrefix
import P043GlobalOriginalCylinderIncomingReadbacks
import P043GlobalCapCylinderPhysicalReadback
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043OriginalOutgoingPhysicalTargetValueLiteralAudit
import P043OriginalOutgoingPhysicalDownTargetValue
import P043GlobalOriginalCylinderOutgoingTargetReadbacks
import P043IncomingOriginalBound
import P043OutgoingOriginalBound
import K036LocalPhysicalSquare
import K036CapSourceOriginalRead
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 300000
/-! Preserved helper: P043GlobalIncomingInverseOriginalSupport. -/
section P043GlobalOriginalInverseEnergyAssemblyPart2

/-! The actual incoming inverse output has its true compact support in
the physical original end at time at least two.  All finite jet energies
vanish outside that support, with no regular-only support substitution. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
set_option maxRecDepth 16384
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseOriginalSupport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043OriginalIncomingInverseSupport P043OriginalIncomingPhysicalInverse
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ)
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "backward" => sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "lift" => liftCore x d n S hS hAb anchor hn w D26 delta mu
variable (s : (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu).SourceCore)
include s
local notation "sourceSupportSet" => supportSet x d n S hS hAb anchor (r:=1)

theorem core_zero (j : OriginalNativeChart S) (z : Model 4)
    (hz : z∈(originalNativeAtlas S).domain j)
    (hp : originalNativeProjection S j z∉sourceSupportSet (lift s)) :
    (backward s).val j z=0 := by
  let T := P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn w.B (lift s)
  let H := P043OriginalIncomingInverseCoverage.localData x d n S hS hAb pos anchor hR tau hn w D26
    (lift s) (liftCore_signed x d n S hS hAb anchor hn w D26 delta mu s)
  k036_done (P043RotationOriginalLocalCore.family_support S T H (sourceSupportSet (lift s))
    (supportSet_compact x d n S hS hAb anchor (r:=1) (lift s))
    (tensor_zero x d n S hS hAb anchor hR tau hn w.B (lift s)) j z hz hp)

theorem support_end : sourceSupportSet (lift s) ⊆ P043GlobalPhysicalEndInverseIntegral.endRegion S false := by
  intro p hp
  obtain ⟨y, t, ht, he⟩ := supportSet_inside x d n S hS hAb anchor (r:=1) (lift s) p hp
  change p ∈ P043OriginalPhysicalEndEnergy.physicalEndPoint S false ''
    {pt : UnitS3 × Completion.PositiveTime | 1 < pt.2.val}
  exact ⟨(KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001.incomingNativeSphereMap n y, t),
    show 1 < t.val from lt_of_lt_of_le (by norm_num) ht, he.symm⟩

theorem support_time (p : UnitS3×Completion.PositiveTime) (hp : p.2.val<2) :
    P043OriginalPhysicalEndEnergy.physicalEndPoint S false p∉sourceSupportSet (lift s) := by
  intro hk
  obtain ⟨y, t, ht, he⟩ := supportSet_inside x d n S hS hAb anchor (r:=1) (lift s) _ hk
  change openEndMap (d:=d.disk) false p = openEndMap (d:=d.disk) false
    (KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001.incomingNativeSphereMap n y, t) at he
  have hi := S.completion.innerOpenEnd_openEmbedding.injective he
  have htime : p.2.val = t.val := congrArg (fun q : UnitS3 × Completion.PositiveTime => q.2.val) hi
  exact (not_lt_of_ge ht) (htime ▸ hp)

theorem energy_zero (m : ℕ) (p : Completion.Ambient d.disk) (hp : p∉sourceSupportSet (lift s)) :
    P043OriginalEnergyReadback.energy S hS R1 m (backward s) p=0 := by
  k036_done (P043GlobalOriginalEnergySupport.energy_zero S hS R1 (backward s) (sourceSupportSet (lift s))
    (supportSet_compact x d n S hS hAb anchor (r:=1) (lift s))
    (core_zero x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s) m p hp)

theorem energy_outside_end (m : ℕ) (p : Completion.Ambient d.disk)
    (hp : p∉P043GlobalPhysicalEndInverseIntegral.endRegion S false) :
    P043OriginalEnergyReadback.energy S hS R1 m (backward s) p=0 :=
  energy_zero x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s m p
    (fun h=>hp (support_end x d n S hS hAb anchor hn w D26 delta mu s h))

theorem energy_low (m : ℕ) (p : UnitS3×Completion.PositiveTime) (hp : p.2.val<2) :
    P043OriginalEnergyReadback.energy S hS R1 m (backward s)
      (P043OriginalPhysicalEndEnergy.physicalEndPoint S false p)=0 :=
  energy_zero x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s m _
    (support_time x d n S hS hAb anchor hn w D26 delta mu s p hp)

#print axioms core_zero
#print axioms energy_outside_end
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseOriginalSupport

end
end P043GlobalOriginalInverseEnergyAssemblyPart2


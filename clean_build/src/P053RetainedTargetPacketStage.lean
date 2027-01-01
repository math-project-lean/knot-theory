import P053RetainedTargetPackets
import GeometryTargetChartCore
/-! Actual retained full-axis packet construction. Original native compact
stages and genuine self-duality are retained, with all raw packet laws
constructed from the literal original geometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeCompactTestStages NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry
namespace P053.RetainedPacket
open P038NativePacket
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
/-- The scalar and genuine selfdual packet carrier, with the original
Hodge equation retained before reconstruction. -/
abbrev TargetPackets (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4)) :=
  (compactPackets (originalNativeAtlas S) (fun j => NativeOrdered 4 0 ((OriginalNativeColour S) j)) ((RetainedPacket.ordered S 0)).toNativeLinearTransport i K) ×
    (selfDualPackets S hS i K)

def targetPacketSynthesis (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) :
    TargetPackets S hS i K →ₗ[ℝ]
      P038.TargetChartCore.Stage (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K where
  toFun v := by
    let s0 := orderedPacketSynthesis S 0 i K hK hKU v.1
    let s2 := selfDualPacketSynthesis S hS i K hK hKU v.2
    refine ⟨(s0.val,s2),s0.property,?_,?_⟩
    · intro z hz
      change (s2.val.val i z).toContinuousMultilinearMap = 0
      have he := selfDualPacketSynthesis_readback S hS i K hK hKU v.2
      change s2.val.val i = v.2.val.val at he
      rw [he,v.2.val.property.2.1 z hz]
      rfl
    · intro j z hz hp
      change (s2.val.val j z).toContinuousMultilinearMap = 0
      rw [selfDualPacketSynthesis_support S hS i K hK hKU v.2 j z hz hp]
      rfl
  map_add' v w := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((orderedPacketSynthesis S 0 i K hK hKU).map_add v.1 w.1)
    · exact (selfDualPacketSynthesis S hS i K hK hKU).map_add v.2 w.2
  map_smul' c v := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((orderedPacketSynthesis S 0 i K hK hKU).map_smul c v.1)
    · exact (selfDualPacketSynthesis S hS i K hK hKU).map_smul c v.2

theorem targetPacketSynthesis_readback (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i)
    (v : TargetPackets S hS i K) (z : NativeE 4) :
    P038.TargetChartCore.nativeField (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K
      (targetPacketSynthesis S hS i K hK hKU v) z =
      (v.1.val z,v.2.val.val z) := by
  apply Prod.ext
  · exact congrFun (orderedPacketSynthesis_readback S 0 i K hK hKU v.1) z
  · exact congrFun (selfDualPacketSynthesis_readback S hS i K hK hKU v.2) z


#print axioms targetPacketSynthesis
#print axioms targetPacketSynthesis_readback
end P053.RetainedPacket

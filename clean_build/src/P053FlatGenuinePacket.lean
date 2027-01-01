import P053FlatNativePacket
import P053PositiveFlatHodge
import NativePacketSelfDual
import GeometryTargetChartCore

/-! The actual scalar plus genuine self-dual compact packet, with own-chart
readback and native support retained by the original packet synthesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatGenuinePacket
open P037NativeAtlas P037OriginalFlat P038NativePacket NativeCompactTestStages
open Geometry Geometry.GG26CanonicalFibre P053FlatNativePacket
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
local notation "A" => ofDiffeomorphicCover I C covers
local notation "F" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "Ra" => nativeAlternating x d S hS hAb anchor A 2
local notation "R0" => nativeOrdered x d S hS hAb anchor A 0
local notation "R2" => nativeOrdered x d S hS hAb anchor A 2
variable (g : NativeMetricData (ofDiffeomorphicCover I C covers)) (L : NativeAtlasLaws (ofDiffeomorphicCover I C covers))
include g
local notation "H" => P053PositiveFlatHodge.hodge x d S hS hAb anchor I C covers g

 def selfDualPackets (i : ι) (K : Set (NativeE 4)) :
    Submodule ℝ (compactPackets A (fun j => NativeAlternating 4 2 (F j))
      (Ra).toNativeLinearTransport i K) where
  carrier := {v | ∀ z, z ∈ (A).domain i → (H).star i z (v.val z) = v.val z}
  zero_mem' := by intro z hz; exact map_zero _
  add_mem' := by
    intro v w hv hw z hz
    change (H).star i z (v.val z + w.val z) = v.val z + w.val z
    rw [map_add,hv z hz,hw z hz]
  smul_mem' := by
    intro c v hv z hz
    change (H).star i z (c • v.val z) = c • v.val z
    rw [map_smul,hv z hz]

include L

 def selfDualSynthesis (i : ι) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    selfDualPackets x d S hS hAb anchor I C covers g i K →ₗ[ℝ]
      ActualNativeCores.SelfDual A F B Ra H :=
  (((nativeChartStage (Ra).toNativeLinearTransport i K).subtype.comp
    (twoSynthesis x d S hS hAb anchor I C covers L i K hK hKU)).comp
    (selfDualPackets x d S hS hAb anchor I C covers g i K).subtype).codRestrict
      (ActualNativeCores.selfDualSubmodule A F B Ra H) (by
        intro v
        apply stage_selfDual_of_own A L F B Ra H
          (P053PositiveFlatHodge.laws x d S hS hAb anchor I C covers g L) i K hKU
          (twoSynthesis x d S hS hAb anchor I C covers L i K hK hKU v.val)
        intro z hz
        rw [twoSynthesis_readback]
        exact v.property z hz)

 theorem selfDualSynthesis_readback (i : ι) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : selfDualPackets x d S hS hAb anchor I C covers g i K) :
    (selfDualSynthesis x d S hS hAb anchor I C covers g L i K hK hKU v).val.val i = v.val.val :=
  twoSynthesis_readback x d S hS hAb anchor I C covers L i K hK hKU v.val

 theorem selfDualSynthesis_support (i : ι) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : selfDualPackets x d S hS hAb anchor I C covers g i K) :
    ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
      (selfDualSynthesis x d S hS hAb anchor I C covers g L i K hK hKU v).val.val j z = 0 :=
  (twoSynthesis x d S hS hAb anchor I C covers L i K hK hKU v.val).property.2

omit L in
 abbrev TargetPackets (i : ι) (K : Set (NativeE 4)) :=
  (compactPackets A (fun j => NativeOrdered 4 0 (F j)) (R0).toNativeLinearTransport i K) ×
    selfDualPackets x d S hS hAb anchor I C covers g i K

 def targetSynthesis (i : ι) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    TargetPackets x d S hS hAb anchor I C covers g i K →ₗ[ℝ]
      P038.TargetChartCore.Stage R0 Ra R2 H i K where
  toFun v := by
    let s0 := orderedSynthesis x d S hS hAb anchor I C covers L 0 i K hK hKU v.1
    let s2 := selfDualSynthesis x d S hS hAb anchor I C covers g L i K hK hKU v.2
    refine ⟨(s0.val,s2),s0.property,?_,?_⟩
    · intro z hz
      change (s2.val.val i z).toContinuousMultilinearMap = 0
      have he := selfDualSynthesis_readback x d S hS hAb anchor I C covers g L i K hK hKU v.2
      change s2.val.val i = v.2.val.val at he
      rw [he,v.2.val.property.2.1 z hz]
      rfl
    · intro j z hz hp
      change (s2.val.val j z).toContinuousMultilinearMap = 0
      rw [selfDualSynthesis_support x d S hS hAb anchor I C covers g L i K hK hKU v.2 j z hz hp]
      rfl
  map_add' v w := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((orderedSynthesis x d S hS hAb anchor I C covers L 0 i K hK hKU).map_add v.1 w.1)
    · exact (selfDualSynthesis x d S hS hAb anchor I C covers g L i K hK hKU).map_add v.2 w.2
  map_smul' c v := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((orderedSynthesis x d S hS hAb anchor I C covers L 0 i K hK hKU).map_smul c v.1)
    · exact (selfDualSynthesis x d S hS hAb anchor I C covers g L i K hK hKU).map_smul c v.2

 theorem targetSynthesis_readback (i : ι) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : TargetPackets x d S hS hAb anchor I C covers g i K) (z : NativeE 4) :
    P038.TargetChartCore.nativeField R0 Ra R2 H i K
      (targetSynthesis x d S hS hAb anchor I C covers g L i K hK hKU v) z =
      (v.1.val z,v.2.val.val z) := by
  apply Prod.ext
  · exact congrFun (orderedSynthesis_readback x d S hS hAb anchor I C covers L 0 i K hK hKU v.1) z
  · exact congrFun (selfDualSynthesis_readback x d S hS hAb anchor I C covers g L i K hK hKU v.2) z
#print axioms selfDualSynthesis
#print axioms selfDualSynthesis_readback
#print axioms targetSynthesis
#print axioms targetSynthesis_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatGenuinePacket
end

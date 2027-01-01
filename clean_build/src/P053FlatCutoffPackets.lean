import P053RawAdjointAverage

import P053FlatGenuinePacket
import P053CutoffPacketAssembly
import P053SelfDualPacketAssembly
import GeometrySelfDualCutoffPacket

/-! Actual compact inverse-frame packets on a positive native chart cover.
Every smoothness, transport and global self-duality property is proved
before the original source/genuine-target Stage is returned. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 240000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatCutoffPackets
open P037NativeAtlas P037OriginalFlat P038NativePacket NativeCompactTestStages
open Geometry Geometry.GG26CanonicalFibre P053FlatNativePacket P053FlatGenuinePacket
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
variable (g : NativeMetricData (ofDiffeomorphicCover I C covers)) (L : NativeAtlasLaws (ofDiffeomorphicCover I C covers))
variable {i : ι} {K : Set (NativeE 4)} (c : P038.Cutoffs.NativeCutoff (ofDiffeomorphicCover I C covers) i K)
  {rank : ℕ}
  (sourceInverse : NativeE 4 → NativeE rank →L[ℝ] (fun j => NativeOrdered 4 1 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) i)
  (hs : ContDiffOn ℝ ∞ sourceInverse (((ofDiffeomorphicCover I C covers)).domain i))

include L hs in
 def sourceReconstruct :=
  (orderedSynthesis x d S hS hAb anchor I C covers L 1 i c.carrier c.compact_carrier c.carrier_subset).comp
    (P038CutoffDeckPacket.packet (ofDiffeomorphicCover I C covers) L (fun j => NativeOrdered 4 1 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) ((nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 1)).toNativeLinearTransport (GG29Construction.orderedLaws (ofDiffeomorphicCover I C covers) L (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficientLaws x d S hS hAb anchor (ofDiffeomorphicCover I C covers) L) 1)
      (ordered_overlap_smooth (ofDiffeomorphicCover I C covers) (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) 1) c sourceInverse hs)

include L hs in
 theorem source_readback (f : SchwartzMap (NativeE 4) (NativeE rank)) :
    (sourceReconstruct x d S hS hAb anchor I C covers L c sourceInverse hs f).val.val i =
      average (ofDiffeomorphicCover I C covers) (fun j => NativeOrdered 4 1 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) ((nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 1)).toNativeLinearTransport i (fun z => c.value z • sourceInverse z (f z)) :=
  orderedSynthesis_readback x d S hS hAb anchor I C covers L 1 i c.carrier c.compact_carrier c.carrier_subset _

variable (targetInverse : NativeE 4 → NativeE rank →L[ℝ] ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) i × (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) i))
  (ht : ContDiffOn ℝ ∞ targetInverse (((ofDiffeomorphicCover I C covers)).domain i))
  (hdual : ∀ z, z ∈ ((ofDiffeomorphicCover I C covers)).domain i → ∀ v, ((P053PositiveFlatHodge.hodge x d S hS hAb anchor I C covers g)).star i z (targetInverse z v).2 = (targetInverse z v).2)

 def packetInverse (z : NativeE 4) : NativeE rank →L[ℝ] (fun j => (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j × (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j) i :=
  _root_.P053.ScalarTwoPacketField.field targetInverse z

include ht in
 theorem packetInverse_smooth : ContDiffOn ℝ ∞
    (packetInverse x d S hS hAb anchor I C covers targetInverse) (((ofDiffeomorphicCover I C covers)).domain i) :=
  _root_.P053.ScalarTwoPacketField.field_smooth targetInverse _ ht

 theorem packetInverse_readback (z : NativeE 4) (v : NativeE rank) :
    ((packetInverse x d S hS hAb anchor I C covers targetInverse z v).1 Fin.elim0,
      (packetInverse x d S hS hAb anchor I C covers targetInverse z v).2) = targetInverse z v :=
  _root_.P053.ScalarTwoPacketField.field_readback targetInverse z v


include g L ht hdual in
 def targetPackets : SchwartzMap (NativeE 4) (NativeE rank) →ₗ[ℝ]
    TargetPackets x d S hS hAb anchor I C covers g i c.carrier :=
  _root_.P053.SelfDualPacketAssembly.pair (ofDiffeomorphicCover I C covers)
    (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j))
    ((nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0)).toNativeLinearTransport ((nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)).toNativeLinearTransport
    (selfDualPackets x d S hS hAb anchor I C covers g i c.carrier)
    (P038CutoffDeckPacket.packet (ofDiffeomorphicCover I C covers) L (fun j => (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j × (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j) (P038.NativeProductTransport.transport (ofDiffeomorphicCover I C covers) (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) ((nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0)).toNativeLinearTransport ((nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)).toNativeLinearTransport) (P038.NativeProductTransport.laws (ofDiffeomorphicCover I C covers) L (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) ((nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0)).toNativeLinearTransport ((nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)).toNativeLinearTransport (GG29Construction.orderedLaws (ofDiffeomorphicCover I C covers) L (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficientLaws x d S hS hAb anchor (ofDiffeomorphicCover I C covers) L) 0) (GG29Construction.alternatingLaws (ofDiffeomorphicCover I C covers) L (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficientLaws x d S hS hAb anchor (ofDiffeomorphicCover I C covers) L) 2)) (P038.NativeProductTransport.overlap_smooth (ofDiffeomorphicCover I C covers) (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) ((nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0)).toNativeLinearTransport ((nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)).toNativeLinearTransport (ordered_overlap_smooth (ofDiffeomorphicCover I C covers) (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) 0) (alternating_two_overlap_smooth (ofDiffeomorphicCover I C covers) (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers)))) c
      (packetInverse x d S hS hAb anchor I C covers targetInverse)
      (packetInverse_smooth x d S hS hAb anchor I C covers targetInverse ht))
    (fun f => P038.SelfDualCutoffPacket.field_selfDual (ofDiffeomorphicCover I C covers) (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) (nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0) (nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2) (P053PositiveFlatHodge.hodge x d S hS hAb anchor I C covers g)
          (P053PositiveFlatHodge.laws x d S hS hAb anchor I C covers g L) c
          (packetInverse x d S hS hAb anchor I C covers targetInverse)
          hdual f)


include g L ht hdual in
 def targetReconstruct : SchwartzMap (NativeE 4) (NativeE rank) →ₗ[ℝ]
    P038.TargetChartCore.Stage (nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0) (nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2) (nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2) (P053PositiveFlatHodge.hodge x d S hS hAb anchor I C covers g) i c.carrier :=
  (targetSynthesis x d S hS hAb anchor I C covers g L i c.carrier c.compact_carrier c.carrier_subset).comp
    (targetPackets x d S hS hAb anchor I C covers g L c targetInverse ht hdual)

include g L ht hdual in
 theorem target_readback (f : SchwartzMap (NativeE 4) (NativeE rank)) :
    (fun z => (((targetReconstruct x d S hS hAb anchor I C covers g L c targetInverse ht hdual f).val.1.val i z) Fin.elim0,
      (targetReconstruct x d S hS hAb anchor I C covers g L c targetInverse ht hdual f).val.2.val.val i z)) =
    fun z =>
      ((average (ofDiffeomorphicCover I C covers) (fun j => (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j × (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j) (P038.NativeProductTransport.transport (ofDiffeomorphicCover I C covers) (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) ((nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0)).toNativeLinearTransport ((nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)).toNativeLinearTransport) i (fun y => c.value y • packetInverse x d S hS hAb anchor I C covers targetInverse y (f y)) z).1 Fin.elim0,
        (average (ofDiffeomorphicCover I C covers) (fun j => (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j × (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j) (P038.NativeProductTransport.transport (ofDiffeomorphicCover I C covers) (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) ((nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0)).toNativeLinearTransport ((nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)).toNativeLinearTransport) i (fun y => c.value y • packetInverse x d S hS hAb anchor I C covers targetInverse y (f y)) z).2) := by
  funext z
  have he := targetSynthesis_readback x d S hS hAb anchor I C covers g L i
    c.carrier c.compact_carrier c.carrier_subset
    (targetPackets x d S hS hAb anchor I C covers g L c targetInverse ht hdual f) z
  exact congrArg (fun p : (fun j => (fun j => NativeOrdered 4 0 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j × (fun j => NativeAlternating 4 2 ((nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) j)) j) i => (p.1 Fin.elim0,p.2)) he

#print axioms source_readback
#print axioms packetInverse_readback
#print axioms targetReconstruct
#print axioms target_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatCutoffPackets
end

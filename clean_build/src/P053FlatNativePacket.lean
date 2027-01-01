import NativePacketStage
import NativePacketAlternating
import P037AuxiliaryTensorReadout
import P037OrientedGeometry

/-! Original compact packet synthesis for the actual constant flat coefficient
bundle on a diffeomorphic chart cover. The finite local deck is literally
order one; the separate physical global finite action is not used here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatNativePacket
open P037NativeAtlas P037OriginalFlat P038NativePacket NativeCompactTestStages
open Geometry Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]

 theorem colour_germ (A : NativeAtlasData M) :
    GermLocal A (nativeFibres x d S hS hAb anchor A)
      (colourTransport A (nativeFibres x d S hS hAb anchor A)
        (nativeCoefficients x d S hS hAb anchor A)) := by
  intro i j a b z ha hb he
  apply ContinuousLinearMap.ext
  intro v
  simp only [Arrow.hom_apply, nativeFibres_cast, colourTransport, nativeCoefficients,
    ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.coe_coe]

section Cover
variable {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {m : ℕ}
  (C : M → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
end Cover

section IndexedCover
variable {ι : Type v} {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {m : ℕ}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
local notation "A" => ofDiffeomorphicCover I C covers
local notation "F" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A

 theorem deck_local : DeckLocal A := by
  intro i j a b z ha hb
  have hval : a.val = b.val := Prod.ext (a.source.trans b.source.symm)
    (a.target.trans b.target.symm)
  refine ⟨0, ?_⟩
  filter_upwards [] with y
  change (A).arrow a.val y = (A).arrow b.val y
  rw [hval]


 def orderedSynthesis (L : NativeAtlasLaws (ofDiffeomorphicCover I C covers)) (q : ℕ) (i : (A).Chart) (K : Set (A).Model)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    compactPackets A (fun j => NativeOrdered m q (F j))
      (nativeOrdered x d S hS hAb anchor A q).toNativeLinearTransport i K →ₗ[ℝ]
      nativeChartStage (nativeOrdered x d S hS hAb anchor A q).toNativeLinearTransport i K :=
  packetSynthesis A L (fun j => NativeOrdered m q (F j))
    (nativeOrdered x d S hS hAb anchor A q).toNativeLinearTransport
    (GG29Construction.orderedLaws A L F B (nativeCoefficientLaws x d S hS hAb anchor A L) q)
    (ordered_germ_of_colour A F B (colour_germ x d S hS hAb anchor A) q)
    (deck_local I C covers) (ordered_overlap_smooth A F B q) i K hK hKU

 theorem orderedSynthesis_readback (L : NativeAtlasLaws (ofDiffeomorphicCover I C covers)) (q : ℕ) (i : (A).Chart) (K : Set (A).Model)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : compactPackets A (fun j => NativeOrdered m q (F j))
      (nativeOrdered x d S hS hAb anchor A q).toNativeLinearTransport i K) :
    (orderedSynthesis x d S hS hAb anchor I C covers L q i K hK hKU v).val.val i = v.val :=
  packetSynthesis_readback A L (fun j => NativeOrdered m q (F j))
    (nativeOrdered x d S hS hAb anchor A q).toNativeLinearTransport
    (GG29Construction.orderedLaws A L F B (nativeCoefficientLaws x d S hS hAb anchor A L) q)
    (ordered_germ_of_colour A F B (colour_germ x d S hS hAb anchor A) q)
    (deck_local I C covers) (ordered_overlap_smooth A F B q) i K hK hKU v

 def twoSynthesis (L : NativeAtlasLaws (ofDiffeomorphicCover I C covers)) (i : (A).Chart) (K : Set (A).Model)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    compactPackets A (fun j => NativeAlternating m 2 (F j))
      (nativeAlternating x d S hS hAb anchor A 2).toNativeLinearTransport i K →ₗ[ℝ]
      nativeChartStage (nativeAlternating x d S hS hAb anchor A 2).toNativeLinearTransport i K :=
  packetSynthesis A L (fun j => NativeAlternating m 2 (F j))
    (nativeAlternating x d S hS hAb anchor A 2).toNativeLinearTransport
    (GG29Construction.alternatingLaws A L F B (nativeCoefficientLaws x d S hS hAb anchor A L) 2)
    (alternating_germ_of_colour A F B (colour_germ x d S hS hAb anchor A) 2)
    (deck_local I C covers) (alternating_two_overlap_smooth A F B) i K hK hKU

 theorem twoSynthesis_readback (L : NativeAtlasLaws (ofDiffeomorphicCover I C covers)) (i : (A).Chart) (K : Set (A).Model)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : compactPackets A (fun j => NativeAlternating m 2 (F j))
      (nativeAlternating x d S hS hAb anchor A 2).toNativeLinearTransport i K) :
    (twoSynthesis x d S hS hAb anchor I C covers L i K hK hKU v).val.val i = v.val :=
  packetSynthesis_readback A L (fun j => NativeAlternating m 2 (F j))
    (nativeAlternating x d S hS hAb anchor A 2).toNativeLinearTransport
    (GG29Construction.alternatingLaws A L F B (nativeCoefficientLaws x d S hS hAb anchor A L) 2)
    (alternating_germ_of_colour A F B (colour_germ x d S hS hAb anchor A) 2)
    (deck_local I C covers) (alternating_two_overlap_smooth A F B) i K hK hKU v
#check orderedSynthesis
#print axioms orderedSynthesis
#check twoSynthesis
#print axioms twoSynthesis
end IndexedCover
#print axioms colour_germ
#print axioms deck_local
#print axioms orderedSynthesis_readback
#print axioms twoSynthesis_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatNativePacket
end

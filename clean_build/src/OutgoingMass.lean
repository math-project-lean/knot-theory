import K036TargetReadbacks
import OutgoingMassRead
import NeckPieces
import K036PhysicalMixed

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace Knot036.Neck.OutgoingMass
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037OutgoingOriginalCap P039FlatSignedSource
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P043GlobalOrderedChannelEnergy
open P043RotationNativeLocalField P043RotationNativeCoordinates P037NativeCapArrows

private theorem integrate_mass {I N X : Type*}
    [MeasurableSpace I] [MeasurableSpace N] [MeasurableSpace X]
    (left : I → N) (post : I → X) (hl : MeasurableEmbedding left) (hp : Measurable post)
    (κ : Measure I) (ν : Measure N) (μ : Measure X)
    (hν : ν.restrict (range left) = Measure.map left κ)
    (hμ : μ.restrict (range post) = Measure.map post κ)
    (a : N → ℝ) (b : X → ℝ) (hb : StronglyMeasurable b)
    (hz : ∀ p ∉ range left, a p = 0) (hpoint : ∀ p, a (left p) = b (post p)) :
    (∫ p, a p ∂ν) = ∫ p in range post, b p ∂μ := by
  calc
    (∫ p, a p ∂ν) = ∫ p in range left, a p ∂ν := by
      rw [← setIntegral_univ (f := a) (μ := ν)]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ _) (fun p hp => hz p hp.2)
    _ = ∫ p, a (left p) ∂κ := by
      rw [hν]
      exact hl.integral_map a
    _ = ∫ p, b (post p) ∂κ := integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∫ p in range post, b p ∂μ := by
      rw [hμ]
      exact (integral_map_of_stronglyMeasurable hp hb).symm

private theorem restrict_split {I T N : Type*}
    [MeasurableSpace I] [MeasurableSpace T] [MeasurableSpace N]
    (left : I → N) (tail : T → N) (c : ℝ≥0∞)
    (m : Measure I) (core : Measure N) (t : Measure T)
    (hl : Measurable left) (hs : MeasurableSet (range left)) (ht : Measurable tail)
    (hempty : tail ⁻¹' range left = ∅) (hc : Measure.map left m = core) :
    (c • (core + Measure.map tail t)).restrict (range left) =
      Measure.map left (c • m) := by
  have hfull : left ⁻¹' range left = univ := by
    ext p
    simp only [mem_preimage, mem_range_self, mem_univ]
  rw [Measure.restrict_smul, Measure.restrict_add, ← hc, Measure.restrict_map hl hs,
    hfull, Measure.restrict_univ, Measure.restrict_map ht hs, hempty,
    Measure.restrict_empty, Measure.map_zero, add_zero]
  exact (Measure.map_smul c hl.aemeasurable).symm

private theorem restrict_post {I Y X : Type*}
    [MeasurableSpace I] [MeasurableSpace Y] [MeasurableSpace X]
    (q : I → Y) (i : Y → X) (c : ℝ≥0∞) (m : Measure I) (ν : Measure Y) (μ : Measure X)
    (hi : Measurable i) (hq : Measurable q) (hr : range (i ∘ q) = range i)
    (hx : μ.restrict (range i) = Measure.map i ν) (hy : ν = c • Measure.map q m) :
    μ.restrict (range (i ∘ q)) = Measure.map (i ∘ q) (c • m) := by
  rw [hr, hx, hy, Measure.map_smul c hi.aemeasurable, Measure.map_map hi hq,
    Measure.map_smul c (hi.comp hq).aemeasurable]

open P036OriginalTargetDensity in
private theorem channel_mass {J T Y : Type*}
    [MeasurableSpace J] [MeasurableSpace T] [MeasurableSpace Y]
    (D : OriginalNativeAnalyticChannel.{_,_}) (E : OriginalNativeAnalyticChannel.{_,_})
    (s : D.SourceCore) (a : E.SourceCore)
    (left : J → E.Base) (tail : T → E.Base) (q : J → Y) (i : Y → D.Base)
    (c : ℝ≥0∞) (m : Measure J) (core : Measure E.Base) (t : Measure T) (ν : Measure Y)
    (g : E.Base → ℝ)
    (hl : MeasurableEmbedding left) (ht : Measurable tail)
    (hr : range tail = (range left)ᶜ) (hc : Measure.map left m = core)
    (hi : Measurable i) (hq : Measurable q) (hp : range (i ∘ q) = range i)
    (hx : D.measure.restrict (range i) = Measure.map i ν) (hy : ν = c • Measure.map q m)
    (hz : ∀ z ∉ range left, g z = 0)
    (hpoint : ∀ z, energy D 1 0 s (i (q z)) =
      (g (left z))^2 * energy E 1 0 a (left z)) :
    (∫ z, (g z)^2 * energy E 1 0 a z ∂(c • (core + Measure.map tail t))) ≤
      ‖D.sourceInsertion 0 s‖^2 := by
  have hempty : tail ⁻¹' range left = ∅ := by
    ext z
    have h : tail z ∈ (range left)ᶜ := hr ▸ (mem_range_self z : tail z ∈ range tail)
    exact ⟨fun hz => (h hz).elim, False.elim⟩
  have hleft := restrict_split left tail c m core t hl.measurable hl.measurableSet_range
    ht hempty hc
  have hpost := restrict_post q i c m ν D.measure hi hq hp hx hy
  have hzero (z : E.Base) (h : z ∉ range left) :
      (g z)^2 * energy E 1 0 a z = 0 := by
    rw [hz z h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
  have hmass := integrate_mass left (i ∘ q) hl (hi.comp hq) (c • m)
    (c • (core + Measure.map tail t)) D.measure hleft hpost
    (fun z => (g z)^2 * energy E 1 0 a z) (energy D 1 0 s)
    (energy_continuous D 1 0 s).stronglyMeasurable hzero (fun z => (hpoint z).symm)
  have hwhole : (∫ z in range (i ∘ q), energy D 1 0 s z ∂D.measure) ≤
      ∫ z, energy D 1 0 s z ∂D.measure :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (energy_nonneg D 1 0 s))
      (energy_integrable D 1 0 s)
  exact le_of_eq_of_le hmass (le_of_le_of_eq hwhole
    (P043ChannelMeasureTransport.source_norm_sq_integral D 0 s).symm)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "I" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace I := Subtype.instMeasurableSpace
local instance : BorelSpace I :=
  Subtype.borelSpace (fun p : CapFilledCarrier x d n => p ∈ I)
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩

local notation "rate" => KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B (rate true) (μ₀ true)
local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "gN" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "qphys" => outgoingNativeInteriorToPhysical x d n
local notation "postCap" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "nativeInteriorMeasure" => P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B
local notation "Tail" => OriginalOutgoingNativeClosedTail x d n
local instance : MeasurableSpace (Geometry.GG25Canonical.originalFullBoundary x d n) := borel _
local instance : BorelSpace (Geometry.GG25Canonical.originalFullBoundary x d n) := ⟨rfl⟩
local notation "closed" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26


theorem bound (nI : (Cap false).SourceCore) (nO : (Cap true).SourceCore) :
    (∫ p, (gN p)^2 * energy OCap 1 0 (old nO) p ∂(OCap).measure) ≤
      ‖(CC).sourceInsertion 0 (closed nI nO)‖^2 := by
  have hl : MeasurableEmbedding L :=
    (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).measurableEmbedding
  have ht : Measurable (actualOutgoingNativeClosedTailMap x d n hn) :=
    (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isEmbedding.continuous.measurable
  have hi := (P043GlobalCompactOutgoingEnergy.inclusion_embedding x d n S).continuous.measurable
  have hq := (outgoingNativeInteriorToPhysical_continuous x d n).measurable
  p053_kernel_application (channel_mass (J := I) (T := Tail) (Y := capAttachmentBall x d) CC OCap)
    [closed nI nO, old nO, L, actualOutgoingNativeClosedTailMap x d n hn, qphys, postCap,
      ((n : ℝ≥0∞)⁻¹), nativeInteriorMeasure,
      Measure.map (actualOutgoingNativeClosedCoreMap x d n hn) w.B.sigma,
      actualGG40TailNativeMeasure x d n hn S anchor w.B,
      outgoingAttachmentMeasure x d w.B.nu, gN,
      hl, ht, actualOutgoingNativeClosedTailMap_range x d n hn,
      P043OutgoingPhysicalMeasurePieces.native_core_component x d n hn S anchor w.B,
      hi, hq, P043GlobalCompactOutgoingEnergy.posting_range x d n S,
      P043CompactPhysicalMeasureReadback.outgoing x d n S hn anchor w,
      P043OutgoingPhysicalMeasurePieces.original_cap_measure x d n hn S anchor w.B,
      P043RotationCapCutoffZeros.outgoing_outside x d n S hn anchor w.B hS,
      exact_interior_energy x d n S hn anchor w hS hAb pos hR D26 hphi μ₀ nI nO]

#print axioms bound
end Knot036.Neck.OutgoingMass


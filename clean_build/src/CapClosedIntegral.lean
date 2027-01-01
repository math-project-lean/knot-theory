import K036ExplicitApplication
import PointGap
import CapMassProduct
import K036PhysicalReturn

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

namespace Knot036.Neck
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
  SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.P043OriginalWeight
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingMeasure
open P036OriginalTargetDensity P043GlobalOrderedChannelEnergy

open private integrable_cutoff_product from WeightedMass
open private incoming_native_restrict from IncomingMass
open private restrict_split restrict_post from OutgoingMass

private theorem integrate_closed_error {I N X : Type*}
    [MeasurableSpace I] [MeasurableSpace N] [MeasurableSpace X]
    (native : I → N) (post : I → X) (U : Set X)
    (hNative : MeasurableEmbedding native) (hPost : Measurable post)
    (κ : Measure I) (ν : Measure N) (μ : Measure X)
    (hν : ν.restrict (range native) = Measure.map native κ)
    (hμ : μ.restrict U = Measure.map post κ)
    (e : N → ℝ) (E : X → ℝ) (he : Integrable e ν) (he₀ : ∀ p, 0 ≤ e p)
    (hE : Integrable E μ) (hEm : StronglyMeasurable E)
    (C : ℝ) (hC : 0 ≤ C) (hPoint : ∀ q, E (post q) ≤ C * e (native q))
    (hZero : ∀ p ∉ U, E p = 0) :
    (∫ p, E p ∂μ) ≤ C * ∫ p, e p ∂ν := by
  have hNativeInt : Integrable e (Measure.map native κ) :=
    (congrArg (fun m : Measure N => Integrable e m) hν).mp (he.mono_measure Measure.restrict_le_self)
  have hPostInt : Integrable E (Measure.map post κ) :=
    (congrArg (fun m : Measure X => Integrable E m) hμ).mp (hE.mono_measure Measure.restrict_le_self)
  calc
    (∫ p, E p ∂μ) = ∫ p in U, E p ∂μ := by
      rw [← setIntegral_univ (f := E) (μ := μ)]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ _) (fun p hp => hZero p hp.2)
    _ = ∫ q, E (post q) ∂κ := by
      rw [hμ]
      exact integral_map_of_stronglyMeasurable hPost hEm
    _ ≤ ∫ q, C * e (native q) ∂κ :=
      integral_mono (hPostInt.comp_measurable hPost)
        ((hNativeInt.comp_measurable hNative.measurable).const_mul C) hPoint
    _ = C * ∫ q, e (native q) ∂κ := integral_const_mul C _
    _ = C * ∫ p in range native, e p ∂ν := by
      rw [hν]
      exact congrArg (fun z : ℝ => C * z) (hNative.integral_map e).symm
    _ ≤ C * ∫ p, e p ∂ν :=
      mul_le_mul_of_nonneg_left
        (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall he₀) he) hC

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (nativeAuxCapInterior x d n) := Subtype.instMeasurableSpace
local instance : BorelSpace (nativeAuxCapInterior x d n) :=
  Subtype.borelSpace (fun p : CapFilledCarrier x d n => p ∈ nativeAuxCapInterior x d n)

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "ICap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor w.B (rate false) (μ₀ false)
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B (rate true) (μ₀ true)
local notation "gI" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "gO" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S
local notation "Out" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "qphys" => outgoingNativeInteriorToPhysical x d n


theorem incoming_closed_integral (s : (Cap false).SourceCore) (t : (CC).TargetCore)
    (C : ℝ) (hC : 0 ≤ C)
    (hPoint : ∀ q : incomingCapBall,
      P043ChannelMeasureTransport.targetEnergy CC 0 t (Inc (incomingNativeBallMap n q)) ≤
        C * (gI (capPoint x d q) * energy ICap 1 0 (k036_call (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]) (capPoint x d q)))
    (hZero : ∀ p ∉ range Inc, P043ChannelMeasureTransport.targetEnergy CC 0 t p = 0) :
    ‖(CC).targetInsertion 0 t‖ ^ 2 ≤ C * incomingMass x d n hn S hS hAb anchor w D26 s := by
  letI := P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
  let post := Inc ∘ incomingNativeBallMap n
  let κ : Measure incomingCapBall := (n : ℝ≥0∞)⁻¹ • incomingActualMetricVolume x d S hn
  let coreArg := k036_call (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]
  let density := k036_call (energy ICap 1 0) [coreArg]
  have densityInt := k036_call (energy_integrable ICap 1 0) [coreArg]
  have densityNonneg := k036_call (energy_nonneg ICap 1 0) [coreArg]
  let e := fun p : ActualIncomingNativeCap x d => gI p * density p
  let E := P043ChannelMeasureTransport.targetEnergy CC 0 t
  have hg : Measurable gI :=
    (P043RotationIncomingCapCutoff.g_smooth x d n S hn anchor w.B).continuous.measurable
  have hr (p : ActualIncomingNativeCap x d) : gI p ∈ Icc (0 : ℝ) 1 :=
    (Knot036.Quadrant.left x d n S hn anchor w.B p).2
  have he : Integrable e (ICap).measure :=
    k036_call (integrable_cutoff_product (ICap).measure)
      [density, gI, densityInt, densityNonneg, hg, hr]
  have he₀ (p : ActualIncomingNativeCap x d) : 0 ≤ e p :=
    mul_nonneg (hr p).1 (densityNonneg p)
  have hE : Integrable E w.Q.mu := P043ChannelMeasureTransport.targetEnergy_integrable CC 0 t
  have hEm : StronglyMeasurable E :=
    (P043ChannelMeasureTransport.targetEnergy_continuous CC 0 t).stronglyMeasurable
  have hNative := (capPoint_isOpenEmbedding x d).measurableEmbedding
  have hInc := (P043GlobalCompactIncomingEnergy.inclusion_embedding x d n S).continuous.measurable
  have hBall : Measurable (incomingNativeBallMap n) := (incomingNativeBallMap n).continuous.measurable
  have hν : (ICap).measure.restrict (range (capPoint x d)) = Measure.map (capPoint x d) κ :=
    incoming_native_restrict x d n hn S hS hAb anchor w
  have hμ : w.Q.mu.restrict (range Inc) = Measure.map post κ := by
    have hClosed : w.Q.mu.restrict (range Inc) =
        Measure.map Inc (incomingActualPhysicalMeasure x d S hn) :=
      P043CompactPhysicalMeasureReadback.incoming x d n S hn anchor w
    have hScale : incomingActualPhysicalMeasure x d S hn =
        Measure.map (incomingNativeBallMap n) κ :=
      (Measure.map_smul _ hBall.aemeasurable).symm
    exact hClosed.trans ((congrArg (Measure.map Inc) hScale).trans (Measure.map_map hInc hBall))
  have hIntegral := k036_call (integrate_closed_error (capPoint x d) post (range Inc) hNative (hInc.comp hBall)
    κ (ICap).measure w.Q.mu) [hν, hμ, e, E, he, he₀, hE, hEm, C, hC, hPoint, hZero]
  have hNorm := P043ChannelMeasureTransport.target_norm_sq_integral CC 0 t
  k036_done le_of_eq_of_le hNorm hIntegral


open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001

local instance : MeasurableSpace (Geometry.GG25Canonical.originalFullBoundary x d n) := borel _
local instance : BorelSpace (Geometry.GG25Canonical.originalFullBoundary x d n) := ⟨rfl⟩

theorem outgoing_closed_integral (s : (Cap true).SourceCore) (t : (CC).TargetCore)
    (C : ℝ) (hC : 0 ≤ C)
    (hPoint : ∀ q : nativeAuxCapInterior x d n,
      P043ChannelMeasureTransport.targetEnergy CC 0 t (Out (qphys q)) ≤ C * (gO (L q) * energy OCap 1 0 (k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]) (L q)))
    (hZero : ∀ p ∉ range Out, P043ChannelMeasureTransport.targetEnergy CC 0 t p = 0) :
    ‖(CC).targetInsertion 0 t‖ ^ 2 ≤ C * outgoingMass x d n hn S hS hAb anchor w D26 s := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  let post := Out ∘ qphys
  let κ : Measure (nativeAuxCapInterior x d n) := (n : ℝ≥0∞)⁻¹ •
    P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B
  let coreArg := k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]
  let density := k036_call (energy OCap 1 0) [coreArg]
  have densityInt := k036_call (energy_integrable OCap 1 0) [coreArg]
  have densityNonneg := k036_call (energy_nonneg OCap 1 0) [coreArg]
  let e := fun p : ActualOutgoingAuxiliaryNativeCap x d n hn => gO p * density p
  let E := P043ChannelMeasureTransport.targetEnergy CC 0 t
  have hg : Measurable gO :=
    (P043RotationOutgoingCapCutoff.g_smooth x d n S hn anchor w.B hS).continuous.measurable
  have hr (p : ActualOutgoingAuxiliaryNativeCap x d n hn) : gO p ∈ Icc (0 : ℝ) 1 :=
    (Knot036.Quadrant.right x d n S hn anchor w.B hS p).2
  have he : Integrable e (OCap).measure :=
    k036_call (integrable_cutoff_product (OCap).measure)
      [density, gO, densityInt, densityNonneg, hg, hr]
  have he₀ (p : ActualOutgoingAuxiliaryNativeCap x d n hn) : 0 ≤ e p :=
    mul_nonneg (hr p).1 (densityNonneg p)
  have hE : Integrable E w.Q.mu := P043ChannelMeasureTransport.targetEnergy_integrable CC 0 t
  have hEm : StronglyMeasurable E :=
    (P043ChannelMeasureTransport.targetEnergy_continuous CC 0 t).stronglyMeasurable
  have hNative := (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).measurableEmbedding
  have hOut := (P043GlobalCompactOutgoingEnergy.inclusion_embedding x d n S).continuous.measurable
  have hPhys := (outgoingNativeInteriorToPhysical_continuous x d n).measurable
  have ht : Measurable (actualOutgoingNativeClosedTailMap x d n hn) :=
    (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isEmbedding.continuous.measurable
  have hempty : (actualOutgoingNativeClosedTailMap x d n hn) ⁻¹' range L = ∅ := by
    ext z
    have h : actualOutgoingNativeClosedTailMap x d n hn z ∈ (range L)ᶜ :=
      (actualOutgoingNativeClosedTailMap_range x d n hn) ▸
        (mem_range_self z : actualOutgoingNativeClosedTailMap x d n hn z ∈
          range (actualOutgoingNativeClosedTailMap x d n hn))
    exact ⟨fun hz => (h hz).elim, False.elim⟩
  have hν : (OCap).measure.restrict (range L) = Measure.map L κ := by
    k036_done k036_call (restrict_split L (actualOutgoingNativeClosedTailMap x d n hn) ((n : ℝ≥0∞)⁻¹))
      [P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B,
       Measure.map (actualOutgoingNativeClosedCoreMap x d n hn) w.B.sigma,
       actualGG40TailNativeMeasure x d n hn S anchor w.B,
       hNative.measurable, hNative.measurableSet_range, ht, hempty,
       P043OutgoingPhysicalMeasurePieces.native_core_component x d n hn S anchor w.B]
  have hμ : w.Q.mu.restrict (range Out) = Measure.map post κ := by
    have hp := P043GlobalCompactOutgoingEnergy.posting_range x d n S
    have hRange := congrArg
      (fun A : Set (ActualTwoCapAttachment x d S.completion) => w.Q.mu.restrict A) hp
    have hpost := k036_call (restrict_post qphys Out ((n : ℝ≥0∞)⁻¹))
      [P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B,
       outgoingAttachmentMeasure x d w.B.nu, w.Q.mu, hOut, hPhys, hp,
       P043CompactPhysicalMeasureReadback.outgoing x d n S hn anchor w,
       P043OutgoingPhysicalMeasurePieces.original_cap_measure x d n hn S anchor w.B]
    exact hRange.symm.trans hpost
  have hIntegral := k036_call (integrate_closed_error L post (range Out) hNative (hOut.comp hPhys)
    κ (OCap).measure w.Q.mu) [hν, hμ, e, E, he, he₀, hE, hEm, C, hC, hPoint, hZero]
  have hNorm := P043ChannelMeasureTransport.target_norm_sq_integral CC 0 t
  k036_done le_of_eq_of_le hNorm hIntegral

#print axioms incoming_closed_integral
#print axioms outgoing_closed_integral
end Knot036.Neck


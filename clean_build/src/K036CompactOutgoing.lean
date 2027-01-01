import P043GlobalCompactCapIndependentEnergyPrefix
import P043GlobalIncomingInverseColumnEnergyProof
set_option linter.unusedSectionVars false

set_option maxErrors 1 -- Diagnostic-only first cold check; errors still fail.

/-! Preserved helper: P043GlobalIncomingInverseColumnEnergy. -/
section P043GlobalCompactCapEnergyAssemblyPart2


/-! The reversed actual incoming g-column energy in the unchanged
physical quotient cap. The input is the same compact normalized family;
only the actual inverse zeroth field reading is required. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseColumnEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open SourceActualIncomingUnknotCollar001
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P037OriginalFlat P039FlatSignedSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (P026Connection.selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "Dq" => P043IncomingPhysicalAtlas.cover x d n
local notation "Aq" => P043IncomingPhysicalAtlas.atlas x d n
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor w.B hS
local notation "Bq" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 Dq
local notation "Rq" r => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 Dq r
local notation "Cq" => coefficients x d S hS hAb anchor Aq gq
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B

local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (P026Connection.selectedCoefficients x d S hS hAb anchor hn (D7 j))
variable (r : ℕ) (a : P043RotationQuotientAtlas.OrderedCore
    (P043IncomingPhysicalAtlas.cover x d n) (InitialFibre x d S hS hAb anchor)
    (P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 (P043IncomingPhysicalAtlas.cover x d n))
    (P043QuotientCoefficients.ordered x d S hS hAb anchor D26 (P043IncomingPhysicalAtlas.cover x d n) r))
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : ∀j : incomingCapBall,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).domain→
    ∀v : Fin r→E4,a.val () z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).projection z) •
        (initialFrame S hS hAb anchor) (s (.inr (.inl j)) z v))

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 1000000 in
include hread in
theorem at_incoming_chart (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (j : incomingCapBall) (y : E4) (hy : y∈(D7 (.inr (.inl j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hp : w.Q.D7.native.projection i z=(D7 (.inr (.inl j))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) :
    nativeJetEnergy Cq gq a m () y≤(multiplierBudget 4 r m B)^2*
      nativeJetEnergy C0 w.Q.D8.metric
        (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov) m i z := by
  exact P043GlobalIncomingInverseColumnEnergyChecked.at_incoming_chart
    x d n S hn anchor w hS hAb pos hR D26 r a s hsm hcov hread
    m B hB hb i z hz j y hy hp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseColumnEnergy

end
end P043GlobalCompactCapEnergyAssemblyPart2

/-! Preserved helper: P043GlobalCompactOutgoingEnergy. -/
section P043GlobalCompactCapEnergyAssemblyPart3


/-! The actual outgoing cap component of the same-Q compact energy is
controlled by the full original physical outgoing channel. The original
branched projection and its degree normalization are used exactly once. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactOutgoingEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001 SourceActualCapAttachment
open SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037OutgoingOriginalCap P039FlatSignedSource
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P043GlobalOrderedChannelEnergy
open P043RotationNativeLocalField P043RotationNativeCoordinates P037NativeCapArrows
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_compactSpace x d S.completion
local notation "I" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "X" => ActualOutgoingAuxiliaryPhysicalCap x d
local instance : MeasurableSpace I := borel _
local instance : BorelSpace I := ⟨rfl⟩
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space X := outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "Q" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26
  (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true) (mu true)
local notation "O" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B
  (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true) (mu true)
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "pi" => outgoingNativeToPhysical x d n hn
local notation "qphys" => outgoingNativeInteriorToPhysical x d n
local notation "kap" => (n:ℝ≥0∞)⁻¹ • P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B

def inclusion : capAttachmentBall x d→ActualTwoCapAttachment x d S.completion :=
  leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inl

theorem inclusion_embedding : Topology.IsOpenEmbedding (inclusion x d n S) :=
  (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).comp Topology.IsOpenEmbedding.inl

theorem posting_range : range (inclusion x d n S ∘ qphys)=range (inclusion x d n S) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨qphys q,rfl⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨z,hz⟩ := P043CompactWeight.outgoingCoarseProjection_surjective x d n q
    exact ⟨z,congrArg (inclusion x d n S) hz⟩

theorem centre_read (p : I) :
    letI := CS
    let q : actual962FullPiece x d n := p
    let y := normalizedCenter x d n hn S q
    y∈(D7 (.inl q)).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)) ∧
      (D7 (.inl q)).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y=inclusion x d n S (qphys p) ∧
      param q y=L p := by
  letI := CS
  let q : actual962FullPiece x d n := p
  let y := normalizedCenter x d n hn S q
  have hy := normalizedCenter_mem x d n hn S q
  have he : outgoingParameter x d n hn S q y=p :=
    (outgoingParameter_point x d n hn S q y hy).trans (normalizedPoint_at_center x d n hn S q)
  refine ⟨hy,?_,?_⟩
  · have H := P043RotationOutgoingInterior.parameter_projection x d n hn S q y hy
    rw [he] at H
    exact H
  · rw [P043RotationOutgoingCapParameter.parameter_value,he]

variable (r : ℕ)
  (a : P043GlobalOrderedChannelEnergy.Core.{0,u}
    (P043OutgoingPhysical.channel.{u} x d n hn S hS hAb anchor w.B D26
      (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true)
      (mu true)) r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 a
variable (hread : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    ∀q : actual962FullPiece x d n,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).domain→
    ∀v : Fin r→E4,s (.inl q) z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).projection z) •
        (initialFrame S hS hAb anchor).symm
          (localField x d S hS hAb anchor (𝓡 4)
            (P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS)
            (P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS)
            (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 a)
            (P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS q) z v))
local notation "T" => P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov

include a hread in
theorem point_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (p : I) :
    energy CC r m T (inclusion x d n S (qphys p))≤
      (multiplierBudget 4 r m B)^2*energy Q r m a (pi (L p)) := by
  letI := CS
  let q : actual962FullPiece x d n := p
  let y := normalizedCenter x d n hn S q
  have hCentreRead := centre_read x d n S hn anchor w hS p
  have hy := hCentreRead.1
  have hqc := hCentreRead.2.1
  have hqn := hCentreRead.2.2
  have hOriginalCover := cov (L p)
  let j := Classical.choose hOriginalCover
  have hj := Classical.choose_spec hOriginalCover
  have hparam : y∈(param q).source :=
    P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q y hy
  have hSourceAtParameter := Eq.mpr
    (congrArg (fun point => point∈(C j).source) hqn) hj
  have hcopy : y∈P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j :=
    ⟨hy,hparam,hSourceAtParameter⟩
  have hchange : P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j y=C j (L p) :=
    congrArg (C j) hqn
  have hReceivingCover := w.Q.D7.native.covers (inclusion x d n S (qphys p))
  let i := Classical.choose hReceivingCover
  have hReceivingPoint := Classical.choose_spec hReceivingCover
  let z := Classical.choose hReceivingPoint
  have hReceivingDomainAndPoint := Classical.choose_spec hReceivingPoint
  have hz := hReceivingDomainAndPoint.1
  have hp := hReceivingDomainAndPoint.2
  have H := P043GlobalOutgoingColumnEnergy.at_outgoing_chart x d n S hn anchor w hS hAb pos hR
    r old s hsm (@hcov) hread m B hB hb i z hz q j y hcopy (hp.trans hqc.symm)
  have hCompactAtProjection := energy_read CC r m T i z hz
  have hCompactPoint := congrArg (energy CC r m T) hp
  have hCompactNative := hCompactPoint.symm.trans hCompactAtProjection
  have hOriginalPhysical := P043GlobalOutgoingOrderedEnergy.physical_read x d n hn S hS hAb anchor w.B D26
    (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true) (mu true) r m a (L p)
  have hOldAtCoordinate := energy_read O r m old j (C j (L p)) ((C j).map_source hj)
  have hOldPoint := congrArg (energy O r m old) ((C j).left_inv hj)
  have hOldNative := hOldAtCoordinate.symm.trans hOldPoint
  have hNativePhysical := hOldNative.trans hOriginalPhysical.symm
  have hCoordinateEnergy :
      nativeJetEnergy (O).connection (O).metric old m j
        (P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j y) =
      nativeJetEnergy (O).connection (O).metric old m j (C j (L p)) :=
    congrArg (fun coordinate : E4 =>
      nativeJetEnergy (O).connection (O).metric old m j coordinate) hchange
  have hWeightedOriginal := congrArg
    (fun E : ℝ => (multiplierBudget 4 r m B)^2 * E)
    (hCoordinateEnergy.trans hNativePhysical)
  exact le_of_eq_of_le hCompactNative (le_of_le_of_eq H hWeightedOriginal)

include hread in
theorem restricted_integral_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B) :
    (∫p in range (inclusion x d n S),energy CC r m T p ∂w.Q.mu)≤
      (multiplierBudget 4 r m B)^2*(∫p,energy Q r m a p ∂(Q).measure) := by
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  letI : MeasurableSpace I := Subtype.instMeasurableSpace
  letI : BorelSpace I := Subtype.borelSpace (fun p : CapFilledCarrier x d n => p ∈ I)
  let f := pi ∘ L
  let posted := inclusion x d n S ∘ qphys
  have hpi := (outgoingNativeToPhysical_continuous x d n hn).measurable
  have hL := (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous.measurable
  have hi := (inclusion_embedding x d n S).continuous.measurable
  have hq := (outgoingNativeInteriorToPhysical_continuous x d n).measurable
  have hf : Measurable f := hpi.comp hL
  have hg : Measurable posted := hi.comp hq
  have hsource : Measure.map f kap≤(Q).measure := by
    have hMapScale := Measure.map_smul ((n:ℝ≥0∞)⁻¹)
      (μ := P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B)
      (f := f) hf.aemeasurable
    have hMapComposition := Measure.map_map
      (μ := P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B)
      hpi hL
    have hScaledComposition := congrArg
      (fun measure : Measure X => (n:ℝ≥0∞)⁻¹ • measure) hMapComposition
    have hWholeDomination := Measure.map_mono
      (P043OutgoingPhysicalMeasurePieces.native_cap_le_whole x d n hn S anchor w.B) hpi
    have hScaledDomination := smul_le_smul_left ((n:ℝ≥0∞)⁻¹) hWholeDomination
    exact le_of_eq_of_le hMapScale
      (le_of_eq_of_le hScaledComposition.symm hScaledDomination)
  have hmeasure : w.Q.mu.restrict (range posted)=Measure.map posted kap := by
    have hRangeRead := congrArg
      (fun carrierSet : Set (ActualTwoCapAttachment x d S.completion) =>
        w.Q.mu.restrict carrierSet) (posting_range x d n S)
    have H := P043CompactPhysicalMeasureReadback.outgoing x d n S hn anchor w
    change w.Q.mu.restrict (range (inclusion x d n S))=
      Measure.map (inclusion x d n S) (outgoingAttachmentMeasure x d w.B.nu) at H
    have hCapRead :=
      P043OutgoingPhysicalMeasurePieces.original_cap_measure x d n hn S anchor w.B
    have hMappedCapRead := congrArg
      (fun measure : Measure (capAttachmentBall x d) =>
        Measure.map (inclusion x d n S) measure) hCapRead
    have hMapScale := Measure.map_smul ((n:ℝ≥0∞)⁻¹)
      (μ := Measure.map qphys
        (P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B))
      (f := inclusion x d n S) hi.aemeasurable
    have hMapComposition := Measure.map_map
      (μ := P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B)
      hi hq
    have hScaledComposition := congrArg
      (fun measure : Measure (ActualTwoCapAttachment x d S.completion) =>
        (n:ℝ≥0∞)⁻¹ • measure) hMapComposition
    have hPostedScale := Measure.map_smul ((n:ℝ≥0∞)⁻¹)
      (μ := P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B)
      (f := posted) hg.aemeasurable
    exact hRangeRead.trans (H.trans (hMappedCapRead.trans
      (hMapScale.trans (hScaledComposition.trans hPostedScale.symm))))
  have hIntegralBound :=
    P043GlobalDominatedEnergyIntegration.restricted_integral_bound f posted hf hg
      (Q).measure w.Q.mu kap hsource hmeasure
      (energy Q r m a) (energy CC r m T)
      (energy_continuous Q r m a).stronglyMeasurable (energy_continuous CC r m T).stronglyMeasurable
      (energy_integrable Q r m a) (energy_integrable CC r m T) (energy_nonneg Q r m a)
      (multiplierBudget 4 r m B)
      (point_bound x d n S hn anchor w hS hAb pos hR D26 hphi mu r a s hsm hcov hread m B hB hb)
  have hIntegralRangeRead := congrArg
    (fun carrierSet : Set (ActualTwoCapAttachment x d S.completion) =>
      ∫p in carrierSet, energy CC r m T p ∂w.Q.mu)
    (posting_range x d n S)
  exact le_of_eq_of_le hIntegralRangeRead.symm hIntegralBound

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactOutgoingEnergy

end
end P043GlobalCompactCapEnergyAssemblyPart3

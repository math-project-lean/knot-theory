import K036CompactOutgoing
set_option linter.unusedSectionVars false

private theorem k036BoundFromEnergyReads
    {actualLeft actualRight localLeft localRight factor : ℝ}
    (hLeft : actualLeft = localLeft) (hRight : actualRight = localRight)
    (hBound : localLeft ≤ factor ^ 2 * localRight) :
    actualLeft ≤ factor ^ 2 * actualRight :=
  le_of_eq_of_le hLeft
    (le_of_le_of_eq hBound (congrArg (fun e : ℝ => factor ^ 2 * e) hRight.symm))

/-! Preserved helper: P043GlobalCompactIncomingEnergy. -/
section P043GlobalCompactCapEnergyAssemblyPart4


/-! The actual incoming cap component of the same-Q compact energy is
bounded by the whole physical incoming energy. The exact original cap
restriction is used, and the full incoming measure dominates its cap
summand. This works for every tensor rank and every finite jet order. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactIncomingEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001 SourceActualIncomingPhysicalMeasure001
open SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037IncomingAuxiliary P037IncomingGeometry P037OriginalFlat P039FlatSignedSource
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P043GlobalOrderedChannelEnergy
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
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "Q" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26
  (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) false) (mu false)
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B

def inclusion : incomingCapBall→ActualTwoCapAttachment x d S.completion :=
  leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inr

theorem inclusion_embedding : Topology.IsOpenEmbedding (inclusion x d n S) :=
  (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).comp Topology.IsOpenEmbedding.inr

private theorem incomingOriginalChart_center (q : incomingCapBall) :
    _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge.incomingOriginalChart
      q q.val = q := by
  have hChart := Incoming809.incoming949_chart_exact q
  have hSource := Eq.mpr (congrArg (fun domain : Set E4 => q.val ∈ domain) hChart.1)
    q.property
  exact Subtype.ext (hChart.2.2 q.val hSource)

private theorem incomingNativeCenter_mem (q : incomingCapBall) :
    q.val∈(D7 (.inr (.inl q))).native.domain
      (0 : Fin (w.Q.D7.charts.finite.size + 1)) := by
  exact (Geometry.GG02.incoming863_chart_geometry q).2.2.1

private theorem incomingNativeCenter_projection (q : incomingCapBall) :
    (D7 (.inr (.inl q))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) q.val =
      inclusion x d n S (incomingNativeBallMap n q) := by
  have hCenter := incomingOriginalChart_center q
  have hProjection := congrArg
    (fun a : incomingCapBall => inclusion x d n S (incomingNativeBallMap n a)) hCenter
  exact hProjection

private theorem incomingPhysicalCenter_projection (q : incomingCapBall) :
    (P043IncomingPhysicalAtlas.atlas x d n).projection () q.val =
      capPoint x d (incomingNativeBallMap n q) := by
  have hRadial : radialHomeomorph x d (capPoint x d q) = q.val := by
    exact radialHomeomorph_cap ..
  have hProjection := congrArg ((P043IncomingPhysicalAtlas.atlas x d n).projection ()) hRadial
  exact hProjection.symm.trans
    ((P043IncomingPhysicalAtlas.projection_original x d n (capPoint x d q)).trans
      (physicalProjection_cap x d n q))

private theorem incomingCoverOfCenterReads
    {X : Type*} {Y : Type*}
    (ballMap : incomingCapBall → incomingCapBall) (onto : Function.Surjective ballMap)
    (inDomain : incomingCapBall → Prop) (nativePoint nativePost : incomingCapBall → X)
    (physicalPoint physicalPost : incomingCapBall → Y)
    (hDomain : ∀ q, inDomain q)
    (hNative : ∀ q, nativePoint q = nativePost (ballMap q))
    (hPhysical : ∀ q, physicalPoint q = physicalPost (ballMap q))
    (p : incomingCapBall) :
    ∃ q, inDomain q ∧ nativePoint q = nativePost p ∧ physicalPoint q = physicalPost p := by
  obtain ⟨q, hq⟩ := onto p
  exact ⟨q, hDomain q, (hNative q).trans (congrArg nativePost hq),
    (hPhysical q).trans (congrArg physicalPost hq)⟩

theorem incoming_cover (p : incomingCapBall) :
    ∃q : incomingCapBall,q.val∈(D7 (.inr (.inl q))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)) ∧
      (D7 (.inr (.inl q))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) q.val=inclusion x d n S p ∧
      (P043IncomingPhysicalAtlas.atlas x d n).projection () q.val=capPoint x d p := by
  exact incomingCoverOfCenterReads
    (incomingNativeBallMap n) (incomingNativeBallMap_surjective n hn)
    (fun q => q.val∈(D7 (.inr (.inl q))).native.domain
      (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (fun q => (D7 (.inr (.inl q))).native.projection
      (0 : Fin (w.Q.D7.charts.finite.size + 1)) q.val)
    (inclusion x d n S)
    (fun q => (P043IncomingPhysicalAtlas.atlas x d n).projection () q.val)
    (capPoint x d)
    (incomingNativeCenter_mem x d n S hn anchor w)
    (incomingNativeCenter_projection x d n S hn anchor w)
    (incomingPhysicalCenter_projection x d n)
    p

local notation "T" => P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR




theorem point_bound
  (r : ℕ) (a : P043GlobalOrderedChannelEnergy.Core.{0,u} Q r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : ∀j : incomingCapBall,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).domain→
    ∀v : Fin r→E4,s (.inr (.inl j)) z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).projection z) •
        (initialFrame S hS hAb anchor).symm (a.val () z v))
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (p : incomingCapBall) :
    energy CC r m (T r s hsm hcov) (inclusion x d n S p)≤
      (multiplierBudget 4 r m B)^2*energy Q r m a (capPoint x d p) := by
  refine Exists.elim (incoming_cover x d n S hn anchor w p) ?_
  intro q hIncomingCoverRead
  refine Exists.elim (w.Q.D7.native.covers (inclusion x d n S p)) ?_
  intro i hReceivingAtChart
  refine Exists.elim hReceivingAtChart ?_
  intro z hReceivingAtPoint
  have hq := hIncomingCoverRead.1
  have hqc := hIncomingCoverRead.2.1
  have hqp := hIncomingCoverRead.2.2
  have hz := hReceivingAtPoint.1
  have hp := hReceivingAtPoint.2
  have hSamePoint := hp.trans hqc.symm
  have hColumn := P043GlobalIncomingColumnEnergy.at_incoming_chart
    x d n S hn anchor w hS hAb pos hR D26
    r a s hsm (@hcov) hread m B hB hb i z hz q q.val hq hSamePoint
  have hCompactAtProjection := energy_read CC r m (T r s hsm hcov) i z hz
  have hCompactAtPoint := congrArg (energy CC r m (T r s hsm hcov)) hp
  have hCompactNative := hCompactAtPoint.symm.trans hCompactAtProjection
  have hIncomingAtProjection := energy_read Q r m a () q.val (mem_univ _)
  have hIncomingAtPoint := congrArg (energy Q r m a) hqp
  have hIncomingNative := hIncomingAtPoint.symm.trans hIncomingAtProjection
  exact k036BoundFromEnergyReads hCompactNative hIncomingNative hColumn


theorem restricted_integral_bound
  (r : ℕ) (a : P043GlobalOrderedChannelEnergy.Core.{0,u} Q r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : ∀j : incomingCapBall,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).domain→
    ∀v : Fin r→E4,s (.inr (.inl j)) z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).projection z) •
        (initialFrame S hS hAb anchor).symm (a.val () z v))
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B) :
    (∫p in range (inclusion x d n S),energy CC r m (T r s hsm hcov) p ∂w.Q.mu)≤
      (multiplierBudget 4 r m B)^2*(∫p,energy Q r m a p ∂(Q).measure) := by
  have hmeasure : w.Q.mu.restrict (range (inclusion x d n S))=
      Measure.map (inclusion x d n S) (incomingActualPhysicalMeasure x d S hn) :=
    P043CompactPhysicalMeasureReadback.incoming x d n S hn anchor w
  have hPoint := point_bound x d n S hn anchor w hS hAb pos hR D26 hphi mu r a s hsm hcov hread m B hB hb
  exact P043GlobalDominatedEnergyIntegration.restricted_integral_bound
    (capPoint x d) (inclusion x d n S)
    (capPoint_isOpenEmbedding x d).continuous.measurable
    (inclusion_embedding x d n S).continuous.measurable (Q).measure w.Q.mu
    (incomingActualPhysicalMeasure x d S hn)
    (P043IncomingPhysicalMeasurePieces.cap_le_whole x d n hn S hS) hmeasure
    (energy Q r m a) (energy CC r m (T r s hsm hcov))
    (energy_continuous Q r m a).stronglyMeasurable (energy_continuous CC r m (T r s hsm hcov)).stronglyMeasurable
    (energy_integrable Q r m a) (energy_integrable CC r m (T r s hsm hcov)) (energy_nonneg Q r m a)
    (multiplierBudget 4 r m B)
    hPoint


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactIncomingEnergy

end
end P043GlobalCompactCapEnergyAssemblyPart4

/-! Preserved helper: P043GlobalCompactOutgoingInverseEnergy. -/
section P043GlobalCompactCapEnergyAssemblyPart5


/-! Whole outgoing physical inverse energy of the actual compact
column. The original branched cap volume has its exact degree factor;
the actual receiving field vanishes on the entire outward tail. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactOutgoingInverseEnergy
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

local notation "Inc" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "Lp" => leftInclusion (outgoingAuxiliaryOverlap x d)

lemma physical_posting_range : range (pi ∘ L)=range Lp := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨qphys q,(outgoingNativeToPhysical_on_left x d n hn q).symm⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨z,hz⟩ := P043CompactWeight.outgoingCoarseProjection_surjective x d n q
    exact ⟨z,(outgoingNativeToPhysical_on_left x d n hn z).trans (congrArg Lp hz)⟩

local notation "Old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "T" => P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR

theorem point_bound
  (r : ℕ) (a : P043GlobalOrderedChannelEnergy.Core.{0,u} Q r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    ∀q : actual962FullPiece x d n,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).domain→
    ∀v : Fin r→E4,
      localField x d S hS hAb anchor (𝓡 4)
            (P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS)
            (P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS)
            (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 a)
            (P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS q) z v=
        (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).projection z) •
          (initialFrame S hS hAb anchor) (s (.inl q) z v))
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (p : I) :
    energy Q r m a (pi (L p))≤
      (multiplierBudget 4 r m B)^2*energy CC r m (T r s hsm hcov) (Inc (qphys p)) := by
  letI := CS
  let q : actual962FullPiece x d n := p
  let y := normalizedCenter x d n hn S q
  have hCentreRead := P043GlobalCompactOutgoingEnergy.centre_read x d n S hn anchor w hS p
  have hy := hCentreRead.1
  have hqc := hCentreRead.2.1
  have hqn := hCentreRead.2.2
  refine Exists.elim (cov (L p)) ?_
  intro j hj
  have hparam : y∈(param q).source :=
    P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q y hy
  have hSourceAtParameter := Eq.mpr
    (congrArg (fun point => point∈(C j).source) hqn) hj
  have hcopy : y∈P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j :=
    ⟨hy,hparam,hSourceAtParameter⟩
  have hchange : P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j y=C j (L p) :=
    congrArg (C j) hqn
  refine Exists.elim (w.Q.D7.native.covers (Inc (qphys p))) ?_
  intro i hReceivingAtChart
  refine Exists.elim hReceivingAtChart ?_
  intro z hReceivingAtPoint
  have hz := hReceivingAtPoint.1
  have hp := hReceivingAtPoint.2
  have hSamePoint := hp.trans hqc.symm
  have hColumn := P043GlobalOutgoingInverseColumnEnergy.at_outgoing_chart
    x d n S hn anchor w hS hAb pos hR
    r (Old a) s hsm (@hcov) hread m B hB hb i z hz q j y hcopy hSamePoint
  have hCompactAtProjection := energy_read CC r m (T r s hsm hcov) i z hz
  have hCompactAtPoint := congrArg (energy CC r m (T r s hsm hcov)) hp
  have hCompactNative := hCompactAtPoint.symm.trans hCompactAtProjection
  have hOriginalPhysical := P043GlobalOutgoingOrderedEnergy.physical_read x d n hn S hS hAb anchor w.B D26
    (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true) (mu true)
    r m a (L p)
  have hOldAtCoordinate := energy_read O r m (Old a) j (C j (L p)) ((C j).map_source hj)
  have hOldPoint := congrArg (energy O r m (Old a)) ((C j).left_inv hj)
  have hCoordinateEnergy :=
    congrArg (fun coordinate : E4 =>
      nativeJetEnergy (O).connection (O).metric (Old a) m j coordinate) hchange
  have hOutgoingNative :=
    hOriginalPhysical.trans (hOldPoint.symm.trans (hOldAtCoordinate.trans hCoordinateEnergy.symm))
  exact k036BoundFromEnergyReads hOutgoingNative hCompactNative hColumn



private theorem k036MapScaledComposition {Parameter : Type*} {Intermediate : Type*} {Carrier : Type*}
    [MeasurableSpace Parameter] [MeasurableSpace Intermediate] [MeasurableSpace Carrier]
    (innerMap : Parameter → Intermediate) (outerMap : Intermediate → Carrier)
    (hInner : Measurable innerMap) (hOuter : Measurable outerMap)
    (measure : Measure Parameter) (scale : ℝ≥0∞) :
    Measure.map outerMap (scale • Measure.map innerMap measure) =
      Measure.map (outerMap ∘ innerMap) (scale • measure) :=
  (Measure.map_smul scale (μ := Measure.map innerMap measure)
    (f := outerMap) hOuter.aemeasurable).trans
    ((congrArg (fun mapped : Measure Carrier => scale • mapped)
      (Measure.map_map (μ := measure) hOuter hInner)).trans
      (Measure.map_smul scale (μ := measure) (f := outerMap ∘ innerMap)
        (hOuter.comp hInner).aemeasurable).symm)


theorem integral_bound
  (r : ℕ) (a : P043GlobalOrderedChannelEnergy.Core.{0,u} Q r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    ∀q : actual962FullPiece x d n,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).domain→
    ∀v : Fin r→E4,
      localField x d S hS hAb anchor (𝓡 4)
            (P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS)
            (P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS)
            (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 a)
            (P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS q) z v=
        (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).projection z) •
          (initialFrame S hS hAb anchor) (s (.inl q) z v))
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (hzero : ∀p,p∉range Lp→energy Q r m a p=0) :
    (∫p,energy Q r m a p ∂(Q).measure)≤
      (multiplierBudget 4 r m B)^2*(∫p,energy CC r m (T r s hsm hcov) p ∂w.Q.mu) := by
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  letI : MeasurableSpace I := Subtype.instMeasurableSpace
  letI : BorelSpace I := Subtype.borelSpace (fun p : CapFilledCarrier x d n => p ∈ I)
  let f := Inc ∘ qphys
  let posted := pi ∘ L
  let nativeMeasure := P043OutgoingPhysicalMeasurePieces.native_interior_measure x d n hn S anchor w.B
  let scale := (n:ℝ≥0∞)⁻¹
  have hpi := (outgoingNativeToPhysical_continuous x d n hn).measurable
  have hL := (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous.measurable
  have hLp := (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).continuous.measurable
  have hi := (P043GlobalCompactOutgoingEnergy.inclusion_embedding x d n S).continuous.measurable
  have hq := (outgoingNativeInteriorToPhysical_continuous x d n).measurable
  have hf : Measurable f := hi.comp hq
  have hg : Measurable posted := hpi.comp hL
  have hPostingMap : Lp ∘ qphys=posted :=
    funext (fun p => (outgoingNativeToPhysical_on_left x d n hn p).symm)
  have hPostingRange : range posted = range Lp := physical_posting_range x d n hn
  have hCapRead := P043OutgoingPhysicalMeasurePieces.original_cap_measure x d n hn S anchor w.B
  have hsource : Measure.map f kap≤w.Q.mu := by
    have hCompactRestriction : w.Q.mu.restrict (range Inc) =
        Measure.map Inc (outgoingAttachmentMeasure x d w.B.nu) :=
      P043CompactPhysicalMeasureReadback.outgoing x d n S hn anchor w
    have hMappedCap := congrArg (fun measure : Measure (capAttachmentBall x d) =>
      Measure.map Inc measure) hCapRead
    have hMap := k036MapScaledComposition qphys Inc hq hi nativeMeasure scale
    have hRestriction := hCompactRestriction.trans (hMappedCap.trans hMap)
    exact le_of_eq_of_le hRestriction.symm Measure.restrict_le_self
  have hmeasure : (Q).measure.restrict (range posted)=Measure.map posted kap := by
    have hRangeRead := congrArg (fun carrierSet : Set X => (Q).measure.restrict carrierSet)
      hPostingRange
    have hPhysicalRestriction : (Q).measure.restrict (range Lp) =
        Measure.map Lp (outgoingAttachmentMeasure x d w.B.nu) :=
      P043OutgoingPhysicalCapRestriction.restrict_cap x d n hn S anchor w.B
    have hMappedCap := congrArg (fun measure : Measure (capAttachmentBall x d) =>
      Measure.map Lp measure) hCapRead
    have hMap := k036MapScaledComposition qphys Lp hq hLp nativeMeasure scale
    have hPosted := congrArg (fun pointMap : I → X => Measure.map pointMap kap) hPostingMap
    exact hRangeRead.trans (hPhysicalRestriction.trans (hMappedCap.trans (hMap.trans hPosted)))
  have hZeroPosted : ∀ p, p∉range posted → energy Q r m a p=0 :=
    fun p hp => hzero p (Eq.mp (congrArg (fun carrierSet : Set X => p∉carrierSet) hPostingRange) hp)
  have hPoint := point_bound x d n S hn anchor w hS hAb pos hR D26 hphi mu r a s hsm hcov hread m B hB hb
  exact P043GlobalDominatedEnergyIntegration.integral_bound f posted hf hg
    w.Q.mu (Q).measure kap hsource hmeasure
    (energy CC r m (T r s hsm hcov)) (energy Q r m a)
    (energy_continuous CC r m (T r s hsm hcov)).stronglyMeasurable (energy_continuous Q r m a).stronglyMeasurable
    (energy_integrable CC r m (T r s hsm hcov)) (energy_integrable Q r m a) (energy_nonneg CC r m (T r s hsm hcov))
    hZeroPosted
    (multiplierBudget 4 r m B)
    hPoint


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactOutgoingInverseEnergy

end
end P043GlobalCompactCapEnergyAssemblyPart5

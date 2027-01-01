import K036CompactInverse
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalCompactIncomingInverseEnergy. -/
section P043GlobalCompactCapEnergyAssemblyPart6


/-! Whole physical incoming inverse energy of the actual compact g-column.
The original cap restriction is exact; only the actual receiving core's
vanishing off the cap is used to discard its entire outward tail. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactIncomingInverseEnergy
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

local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S
local notation "T" => P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR

theorem point_bound
    (r : ℕ) (a : P043GlobalOrderedChannelEnergy.Core.{0,u} Q r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : ∀j : incomingCapBall,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).domain→
    ∀v : Fin r→E4,a.val () z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).projection z) •
        (initialFrame S hS hAb anchor) (s (.inr (.inl j)) z v))
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (p : incomingCapBall) :
    energy Q r m a (capPoint x d p)≤
      (multiplierBudget 4 r m B)^2*energy CC r m (T r s hsm hcov) (Inc p) := by
  refine Exists.elim (P043GlobalCompactIncomingEnergy.incoming_cover x d n S hn anchor w p) ?_
  intro q hIncomingCoverRead
  refine Exists.elim (w.Q.D7.native.covers (Inc p)) ?_
  intro i hReceivingAtChart
  refine Exists.elim hReceivingAtChart ?_
  intro z hReceivingAtPoint
  have hq := hIncomingCoverRead.1
  have hqc := hIncomingCoverRead.2.1
  have hqp := hIncomingCoverRead.2.2
  have hz := hReceivingAtPoint.1
  have hp := hReceivingAtPoint.2
  have hSamePoint := hp.trans hqc.symm
  have hColumn := P043GlobalIncomingInverseColumnEnergy.at_incoming_chart
    x d n S hn anchor w hS hAb pos hR D26
    r a s hsm (@hcov) hread m B hB hb i z hz q q.val hq hSamePoint
  have hCompactAtProjection := energy_read CC r m (T r s hsm hcov) i z hz
  have hCompactAtPoint := congrArg (energy CC r m (T r s hsm hcov)) hp
  have hCompactNative := hCompactAtPoint.symm.trans hCompactAtProjection
  have hIncomingAtProjection := energy_read Q r m a () q.val (mem_univ _)
  have hIncomingAtPoint := congrArg (energy Q r m a) hqp
  have hIncomingNative := hIncomingAtPoint.symm.trans hIncomingAtProjection
  have hWeightedCompact := congrArg
    (fun e : ℝ => (multiplierBudget 4 r m B)^2 * e) hCompactNative.symm
  exact le_of_eq_of_le hIncomingNative (le_of_le_of_eq hColumn hWeightedCompact)

theorem integral_bound
    (r : ℕ) (a : P043GlobalOrderedChannelEnergy.Core.{0,u} Q r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : ∀j : incomingCapBall,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).domain→
    ∀v : Fin r→E4,a.val () z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).projection z) •
        (initialFrame S hS hAb anchor) (s (.inr (.inl j)) z v))
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (hzero : ∀p,p∉range (capPoint x d)→energy Q r m a p=0) :
    (∫p,energy Q r m a p ∂(Q).measure)≤
      (multiplierBudget 4 r m B)^2*(∫p,energy CC r m (T r s hsm hcov) p ∂w.Q.mu) := by
  have hCompactRestriction : w.Q.mu.restrict (range Inc) =
      Measure.map Inc (incomingActualPhysicalMeasure x d S hn) :=
    P043CompactPhysicalMeasureReadback.incoming x d n S hn anchor w
  have hsource : Measure.map Inc (incomingActualPhysicalMeasure x d S hn)≤w.Q.mu :=
    le_of_eq_of_le hCompactRestriction.symm Measure.restrict_le_self
  have hmeasure : (Q).measure.restrict (range (capPoint x d))=
      Measure.map (capPoint x d) (incomingActualPhysicalMeasure x d S hn) :=
    P043IncomingPhysicalCapRestriction.restrict_cap x d n hn S hS
  exact P043GlobalDominatedEnergyIntegration.integral_bound
    Inc (capPoint x d)
    (P043GlobalCompactIncomingEnergy.inclusion_embedding x d n S).continuous.measurable
    (capPoint_isOpenEmbedding x d).continuous.measurable w.Q.mu (Q).measure
    (incomingActualPhysicalMeasure x d S hn) hsource hmeasure
    (energy CC r m (T r s hsm hcov)) (energy Q r m a)
    (energy_continuous CC r m (T r s hsm hcov)).stronglyMeasurable (energy_continuous Q r m a).stronglyMeasurable
    (energy_integrable CC r m (T r s hsm hcov)) (energy_integrable Q r m a) (energy_nonneg CC r m (T r s hsm hcov))
    hzero (multiplierBudget 4 r m B)
    (point_bound x d n S hn anchor w hS hAb pos hR D26 hphi mu r a s hsm hcov hread m B hB hb)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactIncomingInverseEnergy

end
end P043GlobalCompactCapEnergyAssemblyPart6

/-! Preserved helper: P043GlobalCompactCapEnergy. -/
section P043GlobalCompactCapEnergyAssemblyPart7


/-! The two actual cap columns have a single finite global bound in the
unchanged compact physical measure. Their genuine all-rank energies are
controlled by the two original whole auxiliary physical measures. -/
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
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactCapEnergy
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
local notation "Qi" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26
  (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) false) (mu false)
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B


open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P043RotationNativeLocalField P043RotationNativeCoordinates
local notation "Qo" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26
  (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true) (mu true)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S
local notation "Out" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "T" => P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR

theorem energy_zero
    (r : ℕ)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hzero : ∀i z,z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain→
    g ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)=0→s i z=0)
    (m : ℕ) (p : ActualTwoCapAttachment x d S.completion) (hp : p∉tsupport g) :
    energy CC r m (T r s hsm hcov) p=0 := by
  have hCoreZero : ∀ i z, z∈(CC).atlas.domain i →
      (CC).atlas.projection i z∉tsupport g → (T r s hsm hcov).val i z=0 := by
    intro i z hz hnot
    apply ContinuousMultilinearMap.ext
    intro v
    have hs0 := hzero (w.Q.D7.charts.finite.index i) z hz (image_eq_zero_of_notMem_tsupport hnot)
    have hCoordinateRead := P043RotationSelectedTensorCore.family_read x d n S hS hAb anchor hn
      w.Q.D7 r s i z hz v
    have hCoordinateZero := hCoordinateRead.trans
      (congrArg (fun a : NativeOrdered 4 r AdjointModel=>a v) hs0)
    have hMappedZero := map_zero (selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i)
    exact (selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i).injective
      (hCoordinateZero.trans hMappedZero.symm)
  have hSupportCompact : IsCompact (tsupport g) := (isClosed_tsupport g).isCompact
  exact P043GlobalOrderedChannelEnergy.energy_zero CC r m (T r s hsm hcov) (tsupport g)
    hSupportCompact hCoreZero p hp

theorem integral_bound
    (r : ℕ) (ai : P043GlobalOrderedChannelEnergy.Core.{0,u} Qi r)
  (ao : P043GlobalOrderedChannelEnergy.Core.{0,u} Qo r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hzero : ∀i z,z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain→
    g ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)=0→s i z=0)
  (hreadi : ∀j : incomingCapBall,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).domain→
    ∀v : Fin r→E4,s (.inr (.inl j)) z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).projection z) •
        (initialFrame S hS hAb anchor).symm (ai.val () z v))
  (hreado : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    ∀q : Geometry.GG02.Outgoing809.actual962FullPiece x d n,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).domain→
    ∀v : Fin r→E4,s (.inl q) z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).projection z) •
        (initialFrame S hS hAb anchor).symm
          (localField x d S hS hAb anchor (𝓡 4)
            (P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS)
            (P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS)
            (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 ao)
            (P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS q) z v))
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B) :
    (∫p,energy CC r m (T r s hsm hcov) p ∂w.Q.mu)≤(multiplierBudget 4 r m B)^2*
      ((∫p,energy Qi r m ai p ∂(Qi).measure)+(∫p,energy Qo r m ao p ∂(Qo).measure)) := by
  have hi := P043GlobalCompactIncomingEnergy.restricted_integral_bound
    x d n S hn anchor w hS hAb pos hR D26 hphi mu r ai s hsm hcov hreadi m B hB hb
  have ho := P043GlobalCompactOutgoingEnergy.restricted_integral_bound
    x d n S hn anchor w hS hAb pos hR D26 hphi mu r ao s hsm hcov hreado m B hB hb
  have hOffCaps (p : ActualTwoCapAttachment x d S.completion)
      (hp : p∉range Inc ∪ range Out) : energy CC r m (T r s hsm hcov) p=0 := by
    have hOutside : p∉tsupport g := by
      intro hg
      obtain ⟨q,hq⟩ := P043RotationPhysicalCutoff.g_support_in_cap x d n S hn anchor w.B p hg
      apply hp
      cases q with
      | inl q => exact Or.inr ⟨q,hq⟩
      | inr q => exact Or.inl ⟨q,hq⟩
    exact energy_zero x d n S hn anchor w hS hAb pos hR hphi mu r s hsm hcov hzero m p hOutside
  have hcover := P043GlobalDominatedEnergyIntegration.integral_cover_two w.Q.mu
    (range Inc) (range Out) (energy CC r m (T r s hsm hcov))
    (energy_integrable CC r m (T r s hsm hcov))
    (energy_nonneg CC r m (T r s hsm hcov)) hOffCaps
  calc
    _≤_ := hcover
    _≤(multiplierBudget 4 r m B)^2*(∫p,energy Qi r m ai p ∂(Qi).measure)+
        (multiplierBudget 4 r m B)^2*(∫p,energy Qo r m ao p ∂(Qo).measure) := add_le_add hi ho
    _=_ := (mul_add _ _ _).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactCapEnergy

end
end P043GlobalCompactCapEnergyAssemblyPart7

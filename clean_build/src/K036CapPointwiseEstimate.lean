import K036CapActualIntegral
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalCompactCapsSourceBound. -/
section P043GlobalCompactCapEnergyAssemblyPart9


/-! Actual incoming/outgoing physical source cores have a uniform finite
bound under the same-Q compact g-column. Every hypothesis of the all-rank
energy estimate is supplied by the actual canonical gluing. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192
open Set Function Filter MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactCapsSourceBound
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
local instance capEstimate1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance capEstimate2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance capEstimate3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance capEstimate4 : T2Space (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_t2Space x d S.completion
local instance capEstimate5 : CompactSpace (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_compactSpace x d S.completion
local instance capEstimate6 : MeasurableSpace incomingCapBall := borel _
local instance capEstimate7 : BorelSpace incomingCapBall := ⟨rfl⟩
local instance capEstimate8 : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance capEstimate9 : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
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

local notation "one" => P043RotationCompactCaps.one x d n S hS hAb anchor hn w pos hR D26
local notation "src" => P043RotationCompactCaps.source x d n S hS hAb anchor hn w pos hR D26
local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "F" => family x d n S hn anchor w hS hAb pos hR D26 hphi mu

private theorem channelPairNorm
    (whole : P036OriginalTargetDensity.OriginalNativeAnalyticChannel)
    (lhsChan : P036OriginalTargetDensity.OriginalNativeAnalyticChannel)
    (rhsChan : P036OriginalTargetDensity.OriginalNativeAnalyticChannel)
    (m : ℕ) (ai : lhsChan.SourceCore) (ao : rhsChan.SourceCore)
    (cap : whole.SourceCore) (K : ℝ) (hK : 0 ≤ K) (alt : whole.SourceCore) (he : alt = cap)
    (hint : (∫p, P043ChannelMeasureTransport.sourceEnergy whole m alt p ∂whole.measure) ≤ K^2 *
      ((∫p, P043ChannelMeasureTransport.sourceEnergy lhsChan m ai p ∂lhsChan.measure) +
       (∫p, P043ChannelMeasureTransport.sourceEnergy rhsChan m ao p ∂rhsChan.measure))) :
    ‖whole.sourceInsertion m cap‖ ≤ K * (‖lhsChan.sourceInsertion m ai‖ + ‖rhsChan.sourceInsertion m ao‖) := by
  subst alt
  exact Knot036.CompactNormEstimates.norm_by_cap_pair
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hK
    (P043ChannelMeasureTransport.source_norm_sq_integral whole m cap)
    (P043ChannelMeasureTransport.source_norm_sq_integral lhsChan m ai)
    (P043ChannelMeasureTransport.source_norm_sq_integral rhsChan m ao) hint

theorem cap_estimate (m : ℕ) (ai : (Qi).SourceCore) (ao : (Qo).SourceCore) :
    let B := (P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m).choose
    ‖(CC).sourceInsertion m (P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 ai ao)‖ ≤
      multiplierBudget 4 1 m B * (‖(Qi).sourceInsertion m ai‖ + ‖(Qo).sourceInsertion m ao‖) := by
  let hBounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m
  let B := hBounds.choose
  let hB := hBounds.choose_spec.1
  let K := multiplierBudget 4 1 m B
  have hK : 0≤K := multiplierBudget_nonneg 4 1 m hB
  let familyData := family x d n S hn anchor w hS hAb pos hR D26 hphi mu ai ao
  have he := core_eq x d n S hn anchor w hS hAb pos hR D26 hphi mu ai ao
  let cap := P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 ai ao
  p053_kernel_application (channelPairNorm CC Qi Qo m ai ao cap K hK)
    [P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 1
       familyData.value familyData.smooth (fun A z hz v=>familyData.covariant A z hz v), he,
     actual_cap_integral x d n S hn anchor w hS hAb pos hR D26 hphi mu m ai ao]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactCapsSourceBound

end
end P043GlobalCompactCapEnergyAssemblyPart9

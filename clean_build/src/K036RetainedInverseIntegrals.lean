import P053KernelApplication
import K036RetainedIntegral
import K036InverseRetainedAtChart
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalOriginalInverseEnergy. -/
section P043GlobalRetainedEnergyAssemblyPart7


/-! Global C→A retained-column estimate on the exact full original space.
The output is supported in the actual original cutoff compact set.  The
same retained measure identity is used in the reverse direction, with no
reciprocal global weight estimate. -/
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
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalInverseEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
  (retainedOriginalAmbientPoint retainedOriginalAmbientPoint_isOpenEmbedding)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P036OriginalTargetDensity
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace KnotHolonomy.P002I02.originalAmbientBorelSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "J0" => P026NoncapBundle.Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
variable (r : ℕ) (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
local notation "T" => P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov
local notation "e" => (fun m : ℕ => P043GlobalOrderedChannelEnergy.energy CC r m T)
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (a : OriginalCore S r R)
  (hread : ∀j : P026NoncapBundle.Index x d n S,∀z,z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain→
    P043RotationNoncap.ordered x d n S R a j z=
      (P043RotationPhysicalCutoff.fC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) • s (.inr (.inr j)) z)
  (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K)
  (hzero : ∀i z,z∈(originalNativeAtlas S).domain i→ originalNativeProjection S i z∉K→a.val i z=0)
  (hretained : K⊆range (retainedOriginalAmbientPoint x d S.completion w.B.gamma))
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j

include hK hzero in
theorem original_energy_zero (m : ℕ) (p : Completion.Ambient d.disk) (hp : p∉K) :
    P043OriginalEnergyReadback.energy S hS R m a p=0 := by
  letI := S.completion.ambientT2
  obtain ⟨i,z,hz,rfl⟩ := (originalNativeAtlas S).covers p
  rw [(P043OriginalEnergyReadback.energy_spec S hS R m a).2.2.2 i z hz]
  exact P043GlobalCoreEnergySupport.energy_zero (originalNativeConnection S hS)
    (originalNativeMetric S hS) (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS) a K hK hzero m i z hz hp

theorem compact_energy_nonneg (m : ℕ) (p : ActualTwoCapAttachment x d S.completion) : 0≤e m p := by
  exact P043GlobalOrderedChannelEnergy.energy_nonneg CC r m T p

include hread in
theorem retained_point_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric f k i z)≤B)
    (p : retainedOriginalOpen x d S.completion w.B.gamma) :
    P043OriginalEnergyReadback.energy S hS R m a (retainedOriginalAmbientPoint x d S.completion w.B.gamma p)≤
      (multiplierBudget 4 r m B)^2 * e m (retainedOriginalInclusion x d S.completion w.B.gamma p) := by
  let q := retainedOriginalInclusion x d S.completion w.B.gamma p
  let hRetainedCover := P043GlobalRetainedColumnGeometry.retained_cover x d n S hn anchor w p
  let j : J0 := Classical.choose hRetainedCover
  let hAtIndex := Classical.choose_spec hRetainedCover
  let y : E4 := Classical.choose hAtIndex
  let hAtPoint := Classical.choose_spec hAtIndex
  let hy := hAtPoint.1
  let hp := hAtPoint.2
  let hReceivingCover := w.Q.D7.native.covers q
  let i : w.Q.D7.native.Chart := Classical.choose hReceivingCover
  let hAtChart := Classical.choose_spec hReceivingCover
  let z : E4 := Classical.choose hAtChart
  let hReceivingPoint := Classical.choose_spec hAtChart
  let hz := hReceivingPoint.1
  let hiz : (CC).atlas.projection i z = q := hReceivingPoint.2
  let hChartBound := P043GlobalInverseRetainedColumnEnergy.at_retained_chart
    x d n S hn anchor w hS hAb pos hR r R a s hsm hcov hread m B hB hb
    i z hz j y hy (hiz.trans hp.symm)
  let hOriginalPoint := P043GlobalRetainedColumnGeometry.original_point_read
    x d n S hn w.Q.D7.charts.beta j y hy p.val hp
  let hOriginalEnergy := congrArg (P043OriginalEnergyReadback.energy S hS R m a) hOriginalPoint
  let hReceivingEnergy := P043GlobalCompactRetainedEnergy.energy_read
    x d n S hn anchor w hS hAb pos hR hphi mu r s hsm hcov m i z hz
  let hCompactEnergy := hReceivingEnergy.symm.trans (congrArg (e m) hiz)
  let hWeightedRead := congrArg (fun E : ℝ => (multiplierBudget 4 r m B)^2 * E) hCompactEnergy
  p053_kernel_application (le_of_eq_of_le hOriginalEnergy.symm (le_of_le_of_eq hChartBound hWeightedRead)) []

include hread hK hzero hretained in
theorem integral_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric f k i z)≤B) :
    (∫p,P043OriginalEnergyReadback.energy S hS R m a p ∂originalFullMeasure S)≤
      (multiplierBudget 4 r m B)^2 * ∫p,e m p ∂w.Q.mu := by
  letI := S.completion.ambientT2
  letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
  letI : BorelSpace (retainedOriginalOpen x d S.completion w.B.gamma) := ⟨rfl⟩
  have heContinuous := P043GlobalOrderedChannelEnergy.energy_continuous CC r m T
  have heIntegrable := P043GlobalOrderedChannelEnergy.energy_integrable CC r m T
  have hE := P043OriginalEnergyReadback.energy_spec S hS R m a
  exact P043GlobalRestrictedEnergyIntegration.integral_bound
    (retainedOriginalInclusion x d S.completion w.B.gamma)
    (retainedOriginalAmbientPoint x d S.completion w.B.gamma)
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
    w.Q.mu (originalFullMeasure S) (P043GlobalRetainedMeasure.original_restriction x d n S hS hn anchor w)
    (e m) (P043OriginalEnergyReadback.energy S hS R m a)
    heContinuous.stronglyMeasurable hE.1.stronglyMeasurable heIntegrable hE.2.2.1
    (compact_energy_nonneg x d n S hn anchor w hS hAb pos hR hphi mu r s hsm hcov m)
    (fun p hp => original_energy_zero x d n S hS r R a K hK hzero m p (fun h => hp (hretained h)))
    (multiplierBudget 4 r m B)
    (retained_point_bound x d n S hn anchor w hS hAb pos hR hphi mu r s hsm hcov R a hread m B hB hb)

#print axioms integral_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalInverseEnergy

end
end P043GlobalRetainedEnergyAssemblyPart7


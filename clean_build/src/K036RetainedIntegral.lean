import K036RetainedPhysical

set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalCompactRetainedEnergy. -/
section P043GlobalRetainedEnergyAssemblyPart5


/-! Global actual finite-energy estimate for the retained f-column of
same-Q compact gluing. The proof uses the literal retained restriction
of Q.mu, the true full original physical norm, and exact zero energy
outside the fixed f-support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 16384
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactRetainedEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001 (retainedOriginalAmbientPoint retainedOriginalAmbientPoint_isOpenEmbedding)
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

def energy (m : ℕ) : ActualTwoCapAttachment x d S.completion→ℝ :=
  (P043GlobalOrderedChannelEnergy.energy (CC) r m T)

def energy_read (m : ℕ) (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i) :=
  P043GlobalOrderedChannelEnergy.energy_read CC r m T i z hz


def energy_zero
    (hzero : ∀ (i : Normalized809Index x d n S) (z : E4),
      z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain →
      P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
        ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) = (0 : ℝ) →
      s i z = (0 : NativeOrdered 4 r AdjointModel))
    (m : ℕ) (p : ActualTwoCapAttachment x d S.completion)
    (hp : p∉tsupport f) :=
  let hCoreZero : ∀ (i : w.Q.D7.native.Chart) (z : E4), z∈w.Q.D7.native.domain i→
      w.Q.D7.native.projection i z∉tsupport f→(T).val i z=0 := by
    intro i z hz hnot
    apply ContinuousMultilinearMap.ext
    intro v
    have hCutoffZero : f (w.Q.D7.native.projection i z) = 0 :=
      image_eq_zero_of_notMem_tsupport hnot
    have hs0 := hzero (w.Q.D7.charts.finite.index i) z hz hCutoffZero
    let coord := selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i
    have hCoreRead := P043GlobalAddedChartEnergy.baseCore_value
      x d n S hn anchor w hS hAb pos hR r s hsm hcov i z
    have hCoreReadAt := DFunLike.congr_fun hCoreRead v
    have hFamilyRead := P043RotationSelectedTensorCore.family_read
      x d n S hS hAb anchor hn w.Q.D7 r s i z hz v
    have hCoordinateRead := (congrArg (fun value => coord value) hCoreReadAt).trans hFamilyRead
    have hCoordinateZero := hCoordinateRead.trans
      (congrArg (fun a : NativeOrdered 4 r AdjointModel => a v) hs0)
    exact coord.injective (hCoordinateZero.trans (map_zero coord).symm)
  let hSupportCompact : IsCompact (tsupport f) := (isClosed_tsupport f).isCompact
  let hZero := P043GlobalOrderedChannelEnergy.energy_zero CC r m T (tsupport f)
    hSupportCompact hCoreZero p hp
  hZero

local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j

def retained_point_bound
    (hzero : ∀ (i : Normalized809Index x d n S) (z : E4),
      z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain →
      P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
        ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) = (0 : ℝ) →
      s i z = (0 : NativeOrdered 4 r AdjointModel))
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (a : OriginalCore S r R)
    (hread : ∀ (j : P026NoncapBundle.Index x d n S) (z : E4),
      z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain →
      s (.inr (.inr j)) z =
        P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
          ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
          P043RotationNoncap.ordered x d n S R a j z)
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric f k i z)≤B)
    (p : retainedOriginalOpen x d S.completion w.B.gamma) :=
  let q := retainedOriginalInclusion x d S.completion w.B.gamma p
  let e := P043OriginalEnergyReadback.energy S hS R m a
  let M := (multiplierBudget 4 r m B)^2
  let hRetainedCover := P043GlobalRetainedColumnGeometry.retained_cover x d n S hn anchor w p
  let j : P026NoncapBundle.Index x d n S := Classical.choose hRetainedCover
  let hAtIndex := Classical.choose_spec hRetainedCover
  let y : E4 := Classical.choose hAtIndex
  let hAtPoint := Classical.choose_spec hAtIndex
  let hy := hAtPoint.1
  let hp' := hAtPoint.2
  let hReceivingCover := w.Q.D7.native.covers q
  let i : w.Q.D7.native.Chart := Classical.choose hReceivingCover
  let hAtChart := Classical.choose_spec hReceivingCover
  let z : E4 := Classical.choose hAtChart
  let hReceivingPoint := Classical.choose_spec hAtChart
  let hz := hReceivingPoint.1
  let hiz : (CC).atlas.projection i z = q := hReceivingPoint.2
  let hEnergyAtPoint := congrArg (P043GlobalOrderedChannelEnergy.energy CC r m T) hiz
  let hNativeEnergyRead := energy_read x d n S hn anchor w hS hAb pos hR hphi mu
    r s hsm hcov m i z hz
  let hChartBound := P043GlobalRetainedColumnEnergy.at_retained_chart
    x d n S hn anchor w hS hAb pos hR r R a s hsm hcov hread m B hB hb
    i z hz j y hy (hiz.trans hp'.symm)
  let hOriginalPointRead := P043GlobalRetainedColumnGeometry.original_point_read
    x d n S hn w.Q.D7.charts.beta j y hy p.val hp'
  let hWeightedRead := congrArg (fun q' : Completion.Ambient d.disk => M * e q')
    hOriginalPointRead
  le_of_eq_of_le (hEnergyAtPoint.symm.trans hNativeEnergyRead)
    (le_of_le_of_eq hChartBound hWeightedRead)

def integral_bound
    (hzero : ∀ (i : Normalized809Index x d n S) (z : E4),
      z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain →
      P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
        ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) = (0 : ℝ) →
      s i z = (0 : NativeOrdered 4 r AdjointModel))
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (a : OriginalCore S r R)
    (hread : ∀ (j : P026NoncapBundle.Index x d n S) (z : E4),
      z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain →
      s (.inr (.inr j)) z =
        P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
          ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
          P043RotationNoncap.ordered x d n S R a j z)
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric f k i z)≤B) :=
  letI := S.completion.ambientT2
  letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
  letI : BorelSpace (retainedOriginalOpen x d S.completion w.B.gamma) := ⟨rfl⟩
  let hEContinuous := P043GlobalOrderedChannelEnergy.energy_continuous CC r m T
  let hEIntegrable := P043GlobalOrderedChannelEnergy.energy_integrable CC r m T
  let he := P043OriginalEnergyReadback.energy_spec S hS R m a
  P043GlobalRestrictedEnergyIntegration.integral_bound
    (retainedOriginalAmbientPoint x d S.completion w.B.gamma)
    (retainedOriginalInclusion x d S.completion w.B.gamma)
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
    (originalFullMeasure S) w.Q.mu (P043GlobalRetainedMeasure.retained x d n S hS hn anchor w)
    (P043OriginalEnergyReadback.energy S hS R m a)
    (P043GlobalOrderedChannelEnergy.energy CC r m T)
    he.1.stronglyMeasurable hEContinuous.stronglyMeasurable he.2.2.1 hEIntegrable
    (P043OriginalEnergyReadback.energy_nonneg S hS R m a)
    (fun p hp => energy_zero x d n S hn anchor w hS hAb pos hR hphi mu r s hsm hcov hzero m p
      (fun h => hp (P043GlobalRetainedColumnGeometry.support_retained x d n S hn anchor w h)))
    (multiplierBudget 4 r m B)
    (retained_point_bound x d n S hn anchor w hS hAb pos hR hphi mu
      r s hsm hcov hzero R a hread m B hB hb)

#print axioms energy_zero
#print axioms integral_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactRetainedEnergy

end
end P043GlobalRetainedEnergyAssemblyPart5


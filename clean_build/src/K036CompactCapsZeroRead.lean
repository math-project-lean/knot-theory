import K036CompactCapsOutgoingReads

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
attribute [local instance] capsRead1
attribute [local instance] capsRead2
attribute [local instance] capsRead3
attribute [local instance] capsRead4
attribute [local instance] capsRead5
attribute [local instance] capsRead6
attribute [local instance] capsRead7
attribute [local instance] capsRead8
attribute [local instance] capsRead9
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

private theorem zeroCurry (r : ℝ) (T : E4 →L[ℝ] AdjointModel) (h : r = 0) :
    (continuousMultilinearCurryFin1 ℝ E4 AdjointModel).symm (r • T) = 0 := by
  let e := (continuousMultilinearCurryFin1 ℝ E4 AdjointModel).symm
  let hzero := (congrArg (fun a : ℝ => a • T) h).trans (_root_.zero_smul ℝ T)
  exact (congrArg e hzero).trans (map_zero e)

theorem family_zero (ai : (Qi).SourceCore) (ao : (Qo).SourceCore) (i : J) (z : E4)
    (hg : g ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)=0) :
    (F ai ao).value i z=0 := by
  let read := P037OriginalSourceSections.canonicalOne (src ai ao) i z
  p053_kernel_application (zeroCurry _ read hg) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactCapsSourceBound

end
end P043GlobalCompactCapEnergyAssemblyPart9

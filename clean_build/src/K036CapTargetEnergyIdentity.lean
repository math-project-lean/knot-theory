import P053KernelApplication
import P043N04OriginalTargetSmulAssembly
import P043TargetLiteralTwoLinearity
import P043GlobalTargetReadbacksPrefix
import P043GlobalTargetReadbacksTail
import P043SourceLocalInverseOutgoingColumnFinalAssembly
import P043GlobalCompactCapIndependentEnergyTail
import P043OutgoingColumnLinearMap
import P043SourceLocalInversePrefixAssembly02
import P043SourceLocalInverseOriginalColumnAssembly
import P043SourceIncomingPhysicalReadPrefix
import P043CanonicalOutgoingColumnRead
import P043InverseOutgoingPhysicalColumn
import P043SourceLocalInversePhysicalEndsAssembly
import P043SourceLocalInversePhysicalEndsTail
import P043SourceLocalInversePhysical024
import P043SourceLocalInversePhysical025_026
import P043SourceLocalInversePhysical027
import P043GlobalCapCylinderPhysicalReadback
import P043SourceLocalInversePhysical028
import P043SourceLocalInversePhysical029_032
import P043SourceLocalInversePhysical033_039
import P043SourceLocalInversePhysical040_045
import P043SourceLocalInversePhysical046_050
import P043SourceLocalInversePhysical051_053
import P043SourceLocalInversePhysical061_062
import P043SourceLocalInversePhysical054_060
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalCompactCapsTargetBound. -/
section P043GlobalCompactCapEnergyAssemblyPart10


/-! The actual scalar plus genuine self-dual two-form cap target
column is globally bounded. The unchanged physical norm and its one-half
exterior normalization are retained on both source caps and the compact side. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactCapsTargetBound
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
local instance targetEnergyId1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance targetEnergyId2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance targetEnergyId3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance targetEnergyId4 : T2Space (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_t2Space x d S.completion
local instance targetEnergyId5 : CompactSpace (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_compactSpace x d S.completion
local instance targetEnergyId6 : MeasurableSpace incomingCapBall := borel _
local instance targetEnergyId7 : BorelSpace incomingCapBall := ⟨rfl⟩
local instance targetEnergyId8 : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance targetEnergyId9 : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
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

open P043RotationCompactCapsTarget NativeTargetJets NativeExteriorJets
local notation "di" => KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) false
local notation "mi" => mu false
local notation "dout" => KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true
local notation "mout" => mu true
local notation "fullSrc[" ai "," ao "]" =>
  full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao
local notation "F0[" ai "," ao "]" => P043RotationFullOrderedSection.scalar fullSrc[ai,ao]
  (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)
local notation "F2[" ai "," ao "]" => P043RotationFullOrderedSection.two fullSrc[ai,ao]
  (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)
local notation "T0[" ai "," ao "]" =>
  P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 0
    (F0[ai,ao]).value (F0[ai,ao]).smooth (fun A z hz v => (F0[ai,ao]).covariant A z hz v)
local notation "T2[" ai "," ao "]" =>
  P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 2
    (F2[ai,ao]).value (F2[ai,ao]).smooth (fun A z hz v => (F2[ai,ao]).covariant A z hz v)
local notation "output[" ai "," ao "]" =>
  core x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao

theorem target_norm_sq_split (ai : (Qi).TargetCore) (ao : (Qo).TargetCore) (m : ℕ) :
    ‖(CC).targetInsertion m output[ai,ao]‖^2=
      (∫p,energy CC 0 m T0[ai,ao] p ∂w.Q.mu)+(1/2:ℝ)*(∫p,energy CC 2 m T2[ai,ao] p ∂w.Q.mu) := by
  let target : (CC).TargetCore := output[ai,ao]
  have hTwo := P043RotationSelectedTarget.core_two_inclusion x d n S hS hAb anchor hn w pos hR
    fullSrc[ai,ao] (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)
    (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)
    (two_selfDual x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)
  have hNorm := P043GlobalOrderedChannelEnergy.target_norm_sq_split CC m target
  let twoIntegral (b : P043GlobalOrderedChannelEnergy.Core CC 2) : ℝ :=
    ∫ p, energy CC 2 m b p ∂(CC).measure
  have hTwoIntegral := congrArg twoIntegral hTwo
  exact hNorm.trans (congrArg (fun j : ℝ =>
    (∫ p, energy CC 0 m target.1 p ∂(CC).measure) + (1/2:ℝ)*j) hTwoIntegral)

#print axioms target_norm_sq_split
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactCapsTargetBound

end
end P043GlobalCompactCapEnergyAssemblyPart10

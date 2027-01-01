import K036CapNormPair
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

private theorem combine_cap_energies {A0 A2 I0 I2 O0 O2 budgetSq : ℝ}
    (h0 : A0≤budgetSq*(I0+O0)) (h2 : A2≤budgetSq*(I2+O2)) :
    A0+(1/2:ℝ)*A2≤budgetSq*((I0+(1/2:ℝ)*I2)+(O0+(1/2:ℝ)*O2)) := by
  have hhalf : 0≤(1/2:ℝ) := by norm_num
  calc
    _ ≤ budgetSq*(I0+O0)+(1/2:ℝ)*(budgetSq*(I2+O2)) :=
      add_le_add h0 (mul_le_mul_of_nonneg_left h2 hhalf)
    _ = _ := by ring

theorem finite_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀ai : (Qi).TargetCore,∀ao : (Qo).TargetCore,
      ‖(CC).targetInsertion m (core x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)‖≤
        C0*(‖(Qi).targetInsertion m ai‖+‖(Qo).targetInsertion m ao‖) := by
  let hBounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m
  let B := hBounds.choose
  let hB := hBounds.choose_spec.1
  let hb := hBounds.choose_spec.2
  let C0 := multiplierBudget 4 0 m B
  let C2 := multiplierBudget 4 2 m B
  have hC0 : 0≤C0 := multiplierBudget_nonneg 4 0 m hB
  have hC2 : 0≤C2 := multiplierBudget_nonneg 4 2 m hB
  let Csum := C0+C2
  have hCsum : 0≤Csum := add_nonneg hC0 hC2
  refine ⟨Csum,hCsum,?_⟩
  intro ai ao
  letI := CS
  let scalarData := P043RotationFullOrderedSection.scalar
    (full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)
    (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)
  let twoData := P043RotationFullOrderedSection.two
    (full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)
    (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao)
  have H0 := P043GlobalCompactCapEnergy.integral_bound x d n S hn anchor w hS hAb pos hR D26 hphi mu
    0 ai.1 ao.1 scalarData.value scalarData.smooth (fun A z hz v=>scalarData.covariant A z hz v)
    (fun i z _ hg=>full_scalar_zero x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao i z hg)
    (fun j z hz v=>congrArg (fun t : NativeOrdered 4 0 AdjointModel=>t v)
      (full_scalar_incoming x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao j z hz))
    (fun j z hz v=>congrArg (fun t : NativeOrdered 4 0 AdjointModel=>t v)
      (full_scalar_outgoing x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao j z hz))
    m B hB (fun j k hk i z hz=>(hb j k hk i z hz).2)
  have H2 := P043GlobalCompactCapEnergy.integral_bound x d n S hn anchor w hS hAb pos hR D26 hphi mu
    2 (P043NativeEnergyIntegration.targetTwo Qi ai.2) (P043NativeEnergyIntegration.targetTwo Qo ao.2)
    twoData.value twoData.smooth (fun A z hz v=>twoData.covariant A z hz v)
    (fun i z _ hg=>full_two_zero x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao i z hg)
    (fun j z hz v=>congrArg (fun t : NativeOrdered 4 2 AdjointModel=>t v)
      (full_two_incoming x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao j z hz))
    (fun j z hz v=>congrArg (fun t : NativeOrdered 4 2 AdjointModel=>t v)
      (full_two_outgoing x d n S hS hAb anchor hn w pos hR D26 di mi dout mout ai ao j z hz))
    m B hB (fun j k hk i z hz=>(hb j k hk i z hz).2)
  have hI0 : 0≤∫p,energy Qi 0 m ai.1 p ∂(Qi).measure := integral_nonneg (energy_nonneg Qi 0 m ai.1)
  have hO0 : 0≤∫p,energy Qo 0 m ao.1 p ∂(Qo).measure := integral_nonneg (energy_nonneg Qo 0 m ao.1)
  have hI2 : 0≤∫p,energy Qi 2 m (P043NativeEnergyIntegration.targetTwo Qi ai.2) p ∂(Qi).measure :=
    integral_nonneg (energy_nonneg Qi 2 m (P043NativeEnergyIntegration.targetTwo Qi ai.2))
  have hO2 : 0≤∫p,energy Qo 2 m (P043NativeEnergyIntegration.targetTwo Qo ao.2) p ∂(Qo).measure :=
    integral_nonneg (energy_nonneg Qo 2 m (P043NativeEnergyIntegration.targetTwo Qo ao.2))
  have hc0 : C0^2≤Csum^2 :=
    (sq_le_sq₀ hC0 hCsum).mpr (le_add_of_nonneg_right hC2)
  have hc2 : C2^2≤Csum^2 :=
    (sq_le_sq₀ hC2 hCsum).mpr (le_add_of_nonneg_left hC0)
  have HH0 := H0.trans (mul_le_mul_of_nonneg_right hc0 (add_nonneg hI0 hO0))
  have HH2 := H2.trans (mul_le_mul_of_nonneg_right hc2 (add_nonneg hI2 hO2))
  have hCombined := combine_cap_energies HH0 HH2
  have hCompact := target_norm_sq_split
    x d n S hn anchor w hS hAb pos hR D26 hphi mu ai ao m
  have hIncoming := P043GlobalOrderedChannelEnergy.target_norm_sq_split Qi m ai
  have hOutgoing := P043GlobalOrderedChannelEnergy.target_norm_sq_split Qo m ao
  p053_kernel_application (Knot036.CompactNormEstimates.norm_by_cap_pair (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hCsum hCompact hIncoming hOutgoing) [hCombined]

#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactCapsTargetBound

end
end P043GlobalCompactCapEnergyAssemblyPart10

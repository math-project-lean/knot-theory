import K036IncomingInverseReads
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalIncomingInverseBound. -/
section P043GlobalCompactCapEnergyAssemblyPart11


/-! The actual unchanged compact source to incoming physical cap map is
bounded in the original physical norm. Its genuine compact support in the
unit radial ball removes all outward-tail energy. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseBound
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

local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "Krad" => P043RotationIncomingInverseSupport.supportSet x d n S hn anchor w.B
local notation "Aq" => P043IncomingPhysicalAtlas.atlas x d n
local notation "Kphys" => (Aq).projection () '' Krad
local notation "out" s:arg a:arg => P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26 s a
local notation "F" s => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR s

private theorem norm_by_transport {a b M p q q' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 0 ≤ M) (h : a^2=p) (k : b^2=q) (et : q'=q)
    (bound : p ≤ M^2*q') : a ≤ M*b := by
  apply (sq_le_sq₀ ha (mul_nonneg hM hb)).mp
  rw [mul_pow,h,k,← et]
  exact bound

theorem finite_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : (CC).SourceCore,∀a : incomingCapBall,
      ‖(Q).sourceInsertion m (out s a)‖≤C0*‖(CC).sourceInsertion m s‖ := by
  let hBounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m
  let B := hBounds.choose
  let hB := hBounds.choose_spec.1
  let hb := hBounds.choose_spec.2
  let K := multiplierBudget 4 1 m B
  have hK : 0≤K := multiplierBudget_nonneg 4 1 m hB
  refine ⟨K,hK,?_⟩
  intro s a
  let familyData := P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR s
  let H := P043GlobalCompactIncomingInverseEnergy.integral_bound
    x d n S hn anchor w hS hAb pos hR D26 hphi mu 1 (out s a)
    familyData.value familyData.smooth (fun A z hz v=>familyData.covariant A z hz v)
    (field_read x d n S hn anchor w hS hAb pos hR D26 hphi mu s a)
    m B hB (fun j k hk i z hz=>(hb j k hk i z hz).2)
    (energy_zero x d n S hn anchor w hS hAb pos hR D26 hphi mu m s a)
  have he := P043GlobalSelectedSourceEnergy.full_baseCore_eq x d n S hn anchor w hS hAb pos hR s
  let hCap := P043ChannelMeasureTransport.source_norm_sq_integral Q m (out s a)
  let hNorm := P043ChannelMeasureTransport.source_norm_sq_integral CC m s
  let hCost := congrArg (fun v : (CC).SourceCore =>
    ∫p,P043ChannelMeasureTransport.sourceEnergy CC m v p ∂(CC).measure) he
  p053_kernel_application (norm_by_transport (norm_nonneg _) (norm_nonneg _)
    hK hCap hNorm hCost) [H]

#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseBound

end
end P043GlobalCompactCapEnergyAssemblyPart11

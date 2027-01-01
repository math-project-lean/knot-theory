import K036OutgoingInverseZero
import K036OutgoingInverseField

set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalOutgoingInverseBound. -/
section P043GlobalCompactCapEnergyAssemblyPart8


/-! The actual same-Q compact source to outgoing physical cap map is
bounded on the entire original auxiliary channel. Its true native compact
support lies in the cap posting, so the whole outward tail has zero energy. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseBound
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
local instance jointOutgoing1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance jointOutgoing2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance jointOutgoing3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance jointOutgoing4 : T2Space (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_t2Space x d S.completion
local instance jointOutgoing5 : CompactSpace (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_compactSpace x d S.completion
local notation "I" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "X" => ActualOutgoingAuxiliaryPhysicalCap x d
local instance jointOutgoing6 : MeasurableSpace I := borel _
local instance jointOutgoing7 : BorelSpace I := ⟨rfl⟩
local instance jointOutgoing8 : MeasurableSpace N := borel _
local instance jointOutgoing9 : BorelSpace N := ⟨rfl⟩
local instance jointOutgoing10 : MeasurableSpace X := borel _
local instance jointOutgoing11 : BorelSpace X := ⟨rfl⟩
local instance jointOutgoing12 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance jointOutgoing13 : T2Space X := outgoingAuxiliary_hausdorff x d
local instance jointOutgoing14 : MeasurableSpace (capAttachmentBall x d) := borel _
local instance jointOutgoing15 : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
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

local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "Lp" => leftInclusion (outgoingAuxiliaryOverlap x d)
local notation "Kold" => P043RotationOutgoingInverse.oldSupport x d n hn S anchor w.B
local notation "out" s => P043RotationCompactToOutgoing.core x d n S hS hAb anchor hn w pos hR D26 s
local notation "F" s => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR s
local notation "capLaw" => (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z)
local notation "old" s => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (out s)
local notation "built" s => P043RotationOutgoingInverse.oldCore x d n hn S hS hAb anchor w.B
  w.Q.D7.charts.beta QF (F s) capLaw

private theorem norm_by_transport {a b M p q q' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 0 ≤ M) (h : a^2=p) (k : b^2=q) (et : q'=q)
    (bound : p ≤ M^2*q') : a ≤ M*b := by
  apply (sq_le_sq₀ ha (mul_nonneg hM hb)).mp
  rw [mul_pow,h,k,← et]
  exact bound

theorem finite_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : (CC).SourceCore,
      ‖(Q).sourceInsertion m (out s)‖≤C0*‖(CC).sourceInsertion m s‖ := by
  let hBounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m
  let B := hBounds.choose
  let hB := hBounds.choose_spec.1
  let hb := hBounds.choose_spec.2
  let K := multiplierBudget 4 1 m B
  have hK : 0≤K := multiplierBudget_nonneg 4 1 m hB
  refine ⟨K,hK,?_⟩
  intro s
  let familyData := P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR s
  let H := P043GlobalCompactOutgoingInverseEnergy.integral_bound
    x d n S hn anchor w hS hAb pos hR D26 hphi mu 1 (out s)
    familyData.value familyData.smooth (fun A z hz v=>familyData.covariant A z hz v)
    (field_read x d n S hn anchor w hS hAb pos hR D26 hphi mu s)
    m B hB (fun j k hk i z hz=>(hb j k hk i z hz).2)
    (energy_zero x d n S hn anchor w hS hAb pos hR D26 hphi mu m s)
  have he := P043GlobalSelectedSourceEnergy.full_baseCore_eq x d n S hn anchor w hS hAb pos hR s
  let hOut := P043ChannelMeasureTransport.source_norm_sq_integral Q m (out s)
  let hInput := P043ChannelMeasureTransport.source_norm_sq_integral CC m s
  let ht := congrArg (fun v : (CC).SourceCore =>
    ∫p,P043ChannelMeasureTransport.sourceEnergy CC m v p ∂(CC).measure) he
  p053_kernel_application (norm_by_transport (norm_nonneg _) (norm_nonneg _)
    hK hOut hInput ht) [H]

#print axioms energy_zero
#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseBound

end
end P043GlobalCompactCapEnergyAssemblyPart8

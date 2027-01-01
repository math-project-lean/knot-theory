import K036OutgoingInverseRead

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
local instance zeroOutgoing1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance zeroOutgoing2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance zeroOutgoing3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance zeroOutgoing4 : T2Space (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_t2Space x d S.completion
local instance zeroOutgoing5 : CompactSpace (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_compactSpace x d S.completion
local notation "I" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "X" => ActualOutgoingAuxiliaryPhysicalCap x d
local instance zeroOutgoing6 : MeasurableSpace I := borel _
local instance zeroOutgoing7 : BorelSpace I := ⟨rfl⟩
local instance zeroOutgoing8 : MeasurableSpace N := borel _
local instance zeroOutgoing9 : BorelSpace N := ⟨rfl⟩
local instance zeroOutgoing10 : MeasurableSpace X := borel _
local instance zeroOutgoing11 : BorelSpace X := ⟨rfl⟩
local instance zeroOutgoing12 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance zeroOutgoing13 : T2Space X := outgoingAuxiliary_hausdorff x d
local instance zeroOutgoing14 : MeasurableSpace (capAttachmentBall x d) := borel _
local instance zeroOutgoing15 : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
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

theorem energy_zero (m : ℕ) (s : (CC).SourceCore) (p : (Q).Base) (hp : p∉range Lp) :
    energy Q 1 m (out s) p=0 := by
  letI := CS
  obtain ⟨q,rfl⟩ := outgoingNativeToPhysical_surjective x d n hn p
  have hq : q∉range L := by
    rintro ⟨a,rfl⟩
    apply hp
    exact ⟨qphys a,(outgoingNativeToPhysical_on_left x d n hn a).symm⟩
  let hPhysical := P043GlobalOutgoingOrderedEnergy.physical_read x d n hn S hS hAb anchor w.B D26
    (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true)
    (mu true) 1 m (out s) q
  let hOld := old_read x d n S hn anchor w hS hAb pos hR D26 hphi mu s
  have hEnergy := congrArg (fun core : (O).SourceCore => energy O 1 m core q) hOld
  refine hPhysical.trans (hEnergy.trans ?_)
  apply P043GlobalOrderedChannelEnergy.energy_zero O 1 m (built s) Kold
    (P043RotationOutgoingInverse.oldSupport_compact x d n hn S hS anchor w.B)
  · intro i z hz hnot
    exact P043RotationOutgoingInverse.oldCore_field_zero x d n hn S hS hAb anchor w.B
      w.Q.D7.charts.beta QF (F s) capLaw i z hnot
  · rintro ⟨a,ha,he⟩
    exact hq ⟨a,he⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseBound

end
end P043GlobalCompactCapEnergyAssemblyPart8

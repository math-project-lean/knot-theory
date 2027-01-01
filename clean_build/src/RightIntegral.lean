import K036OutgoingMixed
import DualOnCover
import NativePack
import CylinderHodgeInverse
import RightCapRead
import ReverseMatched
import CylinderRanks
import AllRanks
import RegularDetection
import SelectedFull
import CapSupport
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
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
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
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_compactSpace x d S.completion
local notation "I" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "X" => ActualOutgoingAuxiliaryPhysicalCap x d
local instance : MeasurableSpace I := borel _
local instance : BorelSpace I := ⟨rfl⟩
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space X := outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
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
local notation "qphys" => outgoingNativeInteriorToPhysical x d n

local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "Kold" => P043RotationOutgoingInverse.oldSupport x d n hn S anchor w.B

local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "built" => capOld x d n S hS hAb anchor hn w pos hR
local notation "bcore" => P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR
local notation "Qord" => P043GlobalOrderedChannelEnergy.Core Q
local notation "Oldord" => P043GlobalOrderedChannelEnergy.Core O
local notation "incData" => P043RotationFullOrderedSection.Data (QF)
local notation "rate" => KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true

theorem right_integral (r : ℕ) (a : (Qord) r) (t : (incData) r)
    (hr : (old) a = (built) t)
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀ j k, k ≤ m → ∀ i z, z ∈ ((D7 j).native).domain i →
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric (g) k i z) ≤ B) :
    (∫ p, energy Q r m a p ∂(Q).measure) ≤
      (multiplierBudget 4 r m B)^2 *
        (∫ p, energy CC r m ((bcore) r t.value t.smooth (fun A z hz v => t.covariant A z hz v)) p ∂w.Q.mu) := by
  refine P043GlobalCompactOutgoingInverseEnergy.integral_bound
    x d n S hn anchor w hS hAb pos hR D26 hphi mu r a
    t.value t.smooth (fun A z hz v => t.covariant A z hz v) ?localRead m B hB hb ?zero
  case zero =>
    intro p hp
    letI := CS
    obtain ⟨q,rfl⟩ := outgoingNativeToPhysical_surjective x d n hn p
    have hq : q ∉ range L := by
      rintro ⟨b,rfl⟩
      exact hp ⟨qphys b,(outgoingNativeToPhysical_on_left x d n hn b).symm⟩
    have hPhysical := P043GlobalOutgoingOrderedEnergy.physical_read x d n hn S hS hAb anchor w.B
      D26 (rate) (mu true) r m a q
    have hEnergy := congrArg (fun core : (Oldord) r => energy O r m core q) hr
    refine hPhysical.trans (hEnergy.trans ?_)
    apply P043GlobalOrderedChannelEnergy.energy_zero O r m ((built) t) Kold
      (P043RotationOutgoingInverse.oldSupport_compact x d n hn S hS anchor w.B)
    · intro i z hz hnot
      k036_done P043RotationOutgoingInverse.oldCore_field_zero x d n hn S hS hAb anchor w.B
        w.Q.D7.charts.beta QF t (fun A z => (D).D29.ordinary.caps_prescribed.2 A z) i z hnot
    · rintro ⟨b,_,he⟩
      exact hq ⟨b,he⟩
  case localRead =>
    letI := CS
    intro q z hz v
    have hField := congrArg (fun core : (Oldord) r =>
      localField x d S hS hAb anchor (𝓡 4) C cov core (param q) z v) hr
    k036_done hField.trans (capOld_read x d n S hS hAb anchor hn w pos hR t q z hz v)

#print axioms right_integral
end Knot036.SelectedOutput
end
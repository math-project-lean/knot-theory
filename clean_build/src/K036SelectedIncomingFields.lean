import K036ExplicitApplication
import SevenErrors
import TwoEndTests
import OutgoingMassRead
import PointGap
import RightIntegral
import PhysicalSlots
import RetainedMassProduct
import RetainedLift
import CapVanishing
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import CapTangentSquare

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 12288

open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Neck
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
  Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre Geometry.GG41Original GG28Construction
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P036OriginalTargetDensity P043NativeChannelCores P037SameWitness
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingOriginalCap P037Postings
open P037OriginalFlat P043RotationNativeCoordinates P043RotationNativeLocalField NativeFiniteJets
open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential Knot036.Atlas
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809 (incoming949Chart)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "G₀" => P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR
  D26 (rate false) (-rate false) (rate true) (-rate true)
local notation "Gtarget" => P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR
  D26 (rate false) (-rate false) (rate true) (-rate true)
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S
local notation "Out" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "enc" i => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i
local notation "g" => gC x d n S hn anchor w.B
local notation "frame" => initialFrame S hS hAb anchor
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "family" => P043GlobalCompactCapsSourceBound.family x d n S hn anchor w hS hAb pos hR D26 hphi μ₀
local notation "Obs" => Knot036.SelectedOutput.observation x d n S hS hAb anchor hn w pos hR


private theorem incoming_index_range (q : incomingCapBall) (z : E4) :
    (ch (.inr (.inl q))).projection z ∈ range Inc :=
  ⟨incomingNativeBallMap n (P030ExactHodge.incomingOriginalChart q z), rfl⟩

private theorem read_zero_of_eq {α β : Type*} [Zero α] [Zero β] {a : α}
    (ha : a = 0) (f : α → β) (hf : f 0 = 0) : f a = 0 :=
  (congrArg f ha).trans hf

local notation "CapIn" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26
  (rate false) (-rate false)
local notation "CapOut" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26
  (rate true) (-rate true)

theorem selected_incoming_fields (si : (CapIn).SourceCore) (so : (CapOut).SourceCore)
    (ti : (CapIn).TargetCore) (tO : (CapOut).TargetCore)
    (q : incomingCapBall) (y : E4)
    (hy : y ∈ (ch (P043RotationCapSources.index x d n S (Sum.inr q))).domain)
    (hI : (ch (P043RotationCapSources.index x d n S (Sum.inr q))).projection y ∈ range Inc → si = 0 ∧ ti = 0)
    (hO : (ch (P043RotationCapSources.index x d n S (Sum.inr q))).projection y ∈ range Out → so = 0 ∧ tO = 0) :
    (k036_call (family) [si, so]).value (P043RotationCapSources.index x d n S (Sum.inr q)) y = 0 ∧
      ∀ v, Obs (k036_call (Gtarget) [ti, tO]) (P043RotationCapSources.index x d n S (Sum.inr q)) y v = 0 := by
  letI := CS
  have hp := incoming_index_range x d n hn S anchor w q y
  have hZero := hI hp
  have hs := hZero.1
  have ht := hZero.2
  constructor
  · apply ContinuousMultilinearMap.ext
    intro v
    have hRead := k036_call (P043GlobalCompactCapsSourceBound.family_incoming
      x d n S hn anchor w hS hAb pos hR D26 hphi μ₀) [si, so, q, y, hy, v]
    have hVal : si.val () y v = 0 :=
      congrArg (fun a : (CapIn).SourceCore => a.val () y v) hs
    have hFrame := (congrArg (frame).symm hVal).trans (map_zero (frame).symm)
    have hw := congrArg (fun a : AdjointModel => g ((ch (.inr (.inl q))).projection y) • a) hFrame
    k036_done hRead.trans (hw.trans (smul_zero _))
  · intro v
    have hRead := k036_call (Knot036.SelectedOutput.caps_sampleI x d n S hS hAb anchor hn w pos hR D26
      (rate false) (-rate false) (rate true) (-rate true)) [ti, tO, q, y, hy, v]
    let Q := P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26
      (rate false) (-rate false)
    have h0 : ti.1.val () y Fin.elim0 = 0 :=
      congrArg (fun a : Q.TargetCore => a.1.val () y Fin.elim0) ht
    have ht2 : P043NativeEnergyIntegration.targetTwo Q ti.2 = 0 :=
      (congrArg (fun a : Q.TargetCore => P043NativeEnergyIntegration.targetTwo Q a.2) ht).trans
        (map_zero (P043NativeEnergyIntegration.targetTwo Q))
    have h2 : (P043NativeEnergyIntegration.targetTwo Q ti.2).val () y v = 0 :=
      read_zero_of_eq ht2 (fun a => a.val () y v) rfl
    have hPair : k036_call (Knot036.SelectedOutput.sampleI x d n S hS hAb anchor hn w D26
        (rate false) (-rate false)) [ti, y, v] = (0 : AdjointModel × AdjointModel) := by
      exact Prod.ext ((congrArg (frame).symm h0).trans (map_zero (frame).symm))
        ((congrArg (frame).symm h2).trans (map_zero (frame).symm))
    have hw := congrArg
      (fun a : AdjointModel × AdjointModel => g ((ch (.inr (.inl q))).projection y) • a) hPair
    k036_done hRead.trans (hw.trans (smul_zero _))

end Knot036.Neck
end

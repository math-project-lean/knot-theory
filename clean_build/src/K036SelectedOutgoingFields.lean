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
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "frame" => initialFrame S hS hAb anchor
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "family" => P043GlobalCompactCapsSourceBound.family x d n S hn anchor w hS hAb pos hR D26 hphi μ₀
local notation "Obs" => Knot036.SelectedOutput.observation x d n S hS hAb anchor hn w pos hR


private theorem old_zero_local (r : ℕ) (q : actual962FullPiece x d n) (z : E4) (v : Fin r → E4) :
    letI := CS
    (k036_call (localField x d S hS hAb anchor (𝓡 4) C cov (q := r))
          [k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := r)) [(0 : P043RotationOutgoingRefinementEnergy.QuotientCore x d n hn S hS hAb anchor w.B D26 r)],
           param q, z]) v = 0 := by
  letI := CS
  let p := param q z
  let i := (cov p).choose
  have hi : p ∈ (C i).source := (cov p).choose_spec
  let y := C i p
  have hy : y ∈ (C i).target := (C i).map_source hi
  let j := P043RotationRestrictedCore.pointIndex (𝓡 4) C i y hy
  let act := P037ActualNative.outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
  have h0 := P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
  have hAdd := P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
  have hType := P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS
  have hj := P043RotationRestrictedCore.pointIndex_target (𝓡 4) C act h0 hAdd hType i y hy
  let s : P043RotationOutgoingRefinementEnergy.QuotientCore x d n hn S hS hAb anchor w.B D26 r := 0
  have hSlot := k036_call (P043RotationRefinementEnergy.oldCore_read (q := r) x d S hS hAb anchor D26
    (𝓡 4) C cov act h0 hAdd hType (P043OutgoingPhysical.coverData x d n hn S anchor w.B hS))
    [s, j, y, hj]
  let v' := fun a : Fin r => mfderiv (𝓡 4) (𝓡 4) (param q) z (v a)
  let dirs := fun a : Fin r => mfderiv (𝓡 4) (𝓡 4) (C i) p (v' a)
  have ht := k036_call (tangent_at_chart x d S hS hAb anchor (𝓡 4) C cov (q := r))
    [k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := r)) [s], i, p, hi, v']
  have hVal := congrArg (fun f : NativeOrdered 4 r V => f dirs) hSlot
  have hZero : s.val j y dirs = 0 := rfl
  k036_done ht.trans (hVal.trans hZero)

private theorem outgoing_index_range (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (ch (.inl q)).domain) : (ch (.inl q)).projection z ∈ range Out :=
  ⟨outgoingNativeInteriorToPhysical x d n (P037NativeCapArrows.outgoingParameter x d n hn S q z),
    (P043RotationOutgoingInterior.parameter_projection x d n hn S q z hz).symm⟩


local notation "CapIn" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26
  (rate false) (-rate false)
local notation "CapOut" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26
  (rate true) (-rate true)

theorem selected_outgoing_fields (si : (CapIn).SourceCore) (so : (CapOut).SourceCore)
    (ti : (CapIn).TargetCore) (tO : (CapOut).TargetCore)
    (q : actual962FullPiece x d n) (y : E4)
    (hy : y ∈ (ch (P043RotationCapSources.index x d n S (Sum.inl q))).domain)
    (hI : (ch (P043RotationCapSources.index x d n S (Sum.inl q))).projection y ∈ range Inc → si = 0 ∧ ti = 0)
    (hO : (ch (P043RotationCapSources.index x d n S (Sum.inl q))).projection y ∈ range Out → so = 0 ∧ tO = 0) :
    (k036_call (family) [si, so]).value (P043RotationCapSources.index x d n S (Sum.inl q)) y = 0 ∧
      ∀ v, Obs (k036_call (Gtarget) [ti, tO]) (P043RotationCapSources.index x d n S (Sum.inl q)) y v = 0 := by
  letI := CS
  have hp := outgoing_index_range x d n hn S anchor w q y hy
  have hZero := hO hp
  have hs := hZero.1
  have ht := hZero.2
  constructor
  · apply ContinuousMultilinearMap.ext
    intro v
    have hRead := k036_call (P043GlobalCompactCapsSourceBound.family_outgoing
      x d n S hn anchor w hS hAb pos hR D26 hphi μ₀) [si, so, q, y, hy, v]
    let read1 (a : P043RotationOutgoingRefinementEnergy.QuotientCore
        x d n hn S hS hAb anchor w.B D26 1) : V :=
      (k036_call (localField x d S hS hAb anchor (𝓡 4) C cov (q := 1))
        [k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [a],
         param q, y]) v
    have hOld := (congrArg read1 hs).trans
      (old_zero_local x d n hn S hS hAb anchor w D26 1 q y v)
    have hFrame := (congrArg (frame).symm hOld).trans (map_zero (frame).symm)
    have hw := congrArg (fun a : AdjointModel => g ((ch (.inl q)).projection y) • a) hFrame
    k036_done hRead.trans (hw.trans (smul_zero _))
  · intro v
    have hRead := k036_call (Knot036.SelectedOutput.caps_sampleO x d n S hS hAb anchor hn w pos hR D26
      (rate false) (-rate false) (rate true) (-rate true)) [ti, tO, q, y, hy, v]
    refine hRead.trans ?_
    let Q := P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26
      (rate true) (-rate true)
    let read0 (a : P043RotationOutgoingRefinementEnergy.QuotientCore
        x d n hn S hS hAb anchor w.B D26 0) : V :=
      (k036_call (localField x d S hS hAb anchor (𝓡 4) C cov (q := 0))
        [k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 0)) [a],
         param q, y]) Fin.elim0
    let read2 (a : P043RotationOutgoingRefinementEnergy.QuotientCore
        x d n hn S hS hAb anchor w.B D26 2) : V :=
      (k036_call (localField x d S hS hAb anchor (𝓡 4) C cov (q := 2))
        [k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 2)) [a],
         param q, y]) v
    have ht0 : tO.1 = 0 :=
      congrArg (fun t : Q.TargetCore => t.1) ht
    have ht2 : P043NativeEnergyIntegration.targetTwo Q tO.2 = 0 :=
      (congrArg (fun t : Q.TargetCore => P043NativeEnergyIntegration.targetTwo Q t.2) ht).trans
        (map_zero (P043NativeEnergyIntegration.targetTwo Q))
    have h0 := (congrArg read0 ht0).trans
      (old_zero_local x d n hn S hS hAb anchor w D26 0 q y Fin.elim0)
    have h2 := (congrArg read2 ht2).trans
      (old_zero_local x d n hn S hS hAb anchor w D26 2 q y v)
    have hPair :
        ((frame).symm (read0 tO.1), (frame).symm (read2 (P043NativeEnergyIntegration.targetTwo Q tO.2))) =
          (0 : AdjointModel × AdjointModel) :=
      Prod.ext ((congrArg (frame).symm h0).trans (map_zero (frame).symm))
        ((congrArg (frame).symm h2).trans (map_zero (frame).symm))
    have hWeighted := congrArg
      (fun a : AdjointModel × AdjointModel => g ((ch (.inl q)).projection y) • a) hPair
    k036_done hWeighted.trans (smul_zero _)

end Knot036.Neck
end

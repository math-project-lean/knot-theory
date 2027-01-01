import K036ExplicitApplication
import CapCoefficients
import CapGMatch
import IncomingCentre
import OriginalProjection
import AddedCapsRead
import CapCylinderIntegral
import K036IncomingRetainedRegular
import K036IncomingRetainedTensor
import K036HomComponents
import IncomingReadPair
import OriginalDiagonal
import K036CylinderIncoming
import K036GapIncoming
import K036GapOutgoing
import AddedFlat
import TargetBackBound
import CapClosedOutside
import PhysicalMixed
import IncomingClosedSymbol

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 13300
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace Knot036.Neck
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
  SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.P043OriginalWeight
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingMeasure
open P036OriginalTargetDensity P043GlobalOrderedChannelEnergy


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (nativeAuxCapInterior x d n) := Subtype.instMeasurableSpace
local instance : BorelSpace (nativeAuxCapInterior x d n) :=
  Subtype.borelSpace (fun p : CapFilledCarrier x d n => p ∈ nativeAuxCapInterior x d n)

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "ICap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor w.B (rate false) (μ₀ false)
local notation "gI" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S


open Knot036.Atlas Knot036.Added Knot036.Cutoff
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport P043RotationPhysicalCutoff
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.NormalizedFamily809 P043NativeChannelCores Excision Excision.Piece
local notation "G" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "G₀" => P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR D26
  (rate false) (-rate false) (rate true) (-rate true)
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) μ₀
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "B" => NativeGraph.piece CC closedBL
local notation "Caps" => (fun s : Bool => NativeGraph.piece (Cap s) (capBL s))
local notation "g" => gC x d n S hn anchor w.B
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta

private theorem incoming_compare {x y u t v w c : ℝ} (h : x ≤ c * (u * v))
    (hxy : x = y) (hut : u = t) (hvw : v = w) : y ≤ c * (t * w) := by
  rw [← hxy,← hut,← hvw]; exact h

theorem incoming_closed_gap :
    GapBound ((Caps) false) (B) (fun a => runLinear G (a,0))
      (fun a => runLinear G₀ (a,0)) (incomingMass x d n hn S hS hAb anchor w D26) := by
  refine Exists.elim (closed_controls x d n S hS hAb pos anchor hn w hR hphi).2 ?_
  intro c hcontrol
  have hc := hcontrol.1
  have hp := hcontrol.2
  refine ⟨c,hc,?_⟩
  intro s
  let u : (Cap false).TargetCore := nativeCore (Cap false) (capBL false) s
  let s₀ := (0 : (Cap true).SourceCore)
  let t₀ := (0 : (Cap true).TargetCore)
  let t : (CC).TargetCore :=
    nativeCore (CC) (closedBL) (k036_call (runLinear G) [(s,s₀)]) -
      (show (CC).TargetCore from k036_call (runLinear G₀) [(u,t₀)])
  let oldS := k036_call (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]
  let E := targetEnergy (CC) 0 t
  have hzero := k036_call (incoming_closed_outside x d n hn S hS hAb pos anchor w hR D26 hphi)
    [s,u]

  have hbound : ∀ q : incomingCapBall,
      E (Inc (incomingNativeBallMap n q)) ≤
        c * (gI (capPoint x d q) * energy ICap 1 0 oldS (capPoint x d q)) := by
    intro q
    have hcentre := k036_call (incoming_centre x d n hn S hS hAb anchor w D26) [q,s]
    refine Exists.elim hcentre ?_
    intro z hpair
    have hz := hpair.1
    have hx := hpair.2.1
    have he := hpair.2.2
    let y := (ch (.inr (.inl q))).projection z
    let val := sourceEnergy (Cap false) 0 s ((Cap false).atlas.projection () z)
    have hs := k036_call (incoming_closed_symbol x d n hn S hS hAb pos anchor w hR D26 hphi)
      [s,q,z,hz]
    have h : E y ≤ c * (g y * val) := by
      k036_bind (hp) from_slots [t,y,val,hs]
    have ht := (congrArg (g) hx).trans (incoming_gc_match x d n hn S anchor w q)
    k036_bind (@incoming_compare) from_slots
      [E y,E (Inc (incomingNativeBallMap n q)),g y,gI (capPoint x d q),val,
       energy ICap 1 0 oldS (capPoint x d q),c,h,congrArg E hx,ht,he]

  k036_bind (incoming_closed_integral x d n hn S hS hAb pos anchor w hR D26 hphi)
    from_slots [s,t,c,hc,hbound,hzero]

#print axioms incoming_closed_gap
end Knot036.Neck
end

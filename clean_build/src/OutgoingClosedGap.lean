import K036ExplicitApplication
import OutgoingWindow
import CapCoefficients
import CapGMatch
import OriginalProjection
import CapCylinderIntegral
import K036IncomingRetainedRegular
import K036IncomingRetainedTensor
import OutgoingZone
import OutgoingCentre
import K036HomComponents
import OriginalDiagonal
import K036CylinderIncoming
import OutgoingReadPair
import K036GapIncoming
import K036GapOutgoing
import AddedFlat
import TargetBackBound
import CapClosedOutside
import PhysicalMixed
import OutgoingClosedSymbol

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
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B (rate true) (μ₀ true)
local notation "gO" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "Out" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "qphys" => outgoingNativeInteriorToPhysical x d n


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

private theorem outgoing_compare {x y u t v w c : ℝ} (h : x ≤ c * (u * v))
    (hxy : x = y) (hut : u = t) (hvw : v = w) : y ≤ c * (t * w) := by
  rw [← hxy,← hut,← hvw]; exact h

theorem outgoing_closed_gap :
    GapBound ((Caps) true) (B) (fun a => runLinear G (0,a))
      (fun a => runLinear G₀ (0,a)) (outgoingMass x d n hn S hS hAb anchor w D26) := by
  refine Exists.elim (closed_controls x d n S hS hAb pos anchor hn w hR hphi).2 ?_
  intro c hcontrol
  have hc := hcontrol.1
  have hp := hcontrol.2
  refine ⟨c,hc,?_⟩
  intro s
  let u : (Cap true).TargetCore := nativeCore (Cap true) (capBL true) s
  let s₀ := (0 : (Cap false).SourceCore)
  let t₀ := (0 : (Cap false).TargetCore)
  let t : (CC).TargetCore :=
    nativeCore (CC) (closedBL) (k036_call (runLinear G) [(s₀,s)]) -
      (show (CC).TargetCore from k036_call (runLinear G₀) [(t₀,u)])
  let oldS := k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]
  let E := targetEnergy (CC) 0 t
  have hzero := k036_call (outgoing_closed_outside x d n hn S hS hAb pos anchor w hR D26 hphi)
    [s,u]

  have hbound : ∀ p : nativeAuxCapInterior x d n,
      E (Out (qphys p)) ≤ c * (gO (L p) * energy OCap 1 0 oldS (L p)) := by
    intro p
    let q : actual962FullPiece x d n := p
    let z := P037OutgoingOriginalCap.normalizedCenter x d n hn S q
    have hwindow := k036_call (outgoing_window x d n hn S hS anchor w) [p]
    refine Exists.elim hwindow ?_
    intro i hi'
    refine Exists.elim hi' ?_
    intro T hT
    have hz := hT.1
    have hi := hT.2.1
    have hpos := hT.2.2.1
    have hder := hT.2.2.2
    have hcentre := k036_call (outgoing_centre x d n hn S hS hAb anchor w D26) [p,s,i,hz,hi]
    have hx := hcentre.1
    have he := hcentre.2
    let y := (ch (.inl q)).projection z
    let a := P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q i.1 z
    let val := sourceEnergy (Cap true) 0 s ((Cap true).atlas.projection i a)
    have hs := k036_call (outgoing_closed_symbol x d n hn S hS hAb pos anchor w hR D26 hphi)
      [s,q,i,z,hz,hi,T,hpos,hder]
    have h : E y ≤ c * (g y * val) := by
      k036_bind (hp) from_slots [t,y,val,hs]
    have ht := (congrArg (g) hx).trans (outgoing_gc_match x d n hn S hS anchor w p)
    k036_bind (@outgoing_compare) from_slots
      [E y,E (Out (qphys p)),g y,gO (L p),val,
       energy OCap 1 0 oldS (L p),c,h,congrArg E hx,ht,he]

  k036_bind (outgoing_closed_integral x d n hn S hS hAb pos anchor w hR D26 hphi)
    from_slots [s,t,c,hc,hbound,hzero]

#print axioms outgoing_closed_gap
end Knot036.Neck
end

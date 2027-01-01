import K036ExplicitApplication
import SevenErrors
import PhysicalCapEnergy
import CapGMatch
import RetainedMassProduct
import CapGapOutside
import CapClosedIntegral
import CapCylinderIntegral
import IncomingPoint
import PhysicalEscapes
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 270000
set_option linter.unusedSectionVars false

open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal

namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapBranchedCarrier SourceCapFilledHausdorff SourceCapFilledChartedSpace
open KnotHolonomy.P043OriginalWeight
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry
open P036OriginalTargetDensity P043GlobalOrderedChannelEnergy P043ChannelMeasureTransport

open P053N12OriginalChannelDifferential P043RotationPhysicalCutoff
open Knot036.Excision Knot036.Atlas Knot036.Cutoff

private theorem incoming_cut_change {e k m a b c : ℝ}
    (h : e ≤ c * (k * m)) (hk : k = a) (hm : m = b) : e ≤ c * (a * b) := by
  rw [← hk,← hm]; exact h

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)

local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩


section Incoming

local notation "ICap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor w.B
  (rate false) (μ₀ false)
local notation "ID" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26
  (rate false) (μ₀ false)
local notation "iπ" => P043PhysicalCylinderProjection.Incoming.projection n
local notation "iF" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "ig" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "iold" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "iCS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le

local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=μ₀)
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) μ₀
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi μ₀
local notation "Caps" => (fun s : Bool => NativeGraph.piece (Cap s) (capBL s))
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))
local notation "K₀" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 (rate false) (-rate false) (rate false) (-rate false)
local notation "Ki" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 (rate false) (-rate false) (rate false) (-rate false)
local notation "mi" => incomingMass x d n hn S hS hAb anchor w D26

theorem incoming_cap_gap :
    GapBound ((Caps) false) ((Cyl) false) (runLinear (Ki)) (runLinear (K₀)) (mi) := by
  letI := iCS
  have bound := (incoming_controls x d n S hS hAb anchor hn w D26 hphi).1
  refine Exists.elim bound ?_
  intro c hb
  have hc := hb.1
  have h := hb.2
  refine ⟨c,hc,?_⟩
  intro s
  let u := k036_call (runLinear (nativeCore (Cap false) (capBL false))) [s]
  let r := k036_call (runLinear (Ki)) [s]
  let t : (ID).TargetCore :=
    (k036_call (runLinear (nativeCore (ID) (cylBL false))) [r]) -
      (k036_call (runLinear (K₀)) [u])
  have hzero := k036_call (Knot036.Back.Incoming.cap_gap_outside
    x d n hn S hS hAb anchor w.B D26 (rate false)) [cylBL false,s,u]
  have hh := k036_call (Knot036.Back.Incoming.incoming_posting_symbol
    x d n hn S hS hAb anchor w D26 hphi) [cylBL false,capBL false,s]
  have hp : ∀ p ∈ (iF).source, targetEnergy ID 0 t (iπ p) ≤
      c * (ig (iF p) * energy ICap 1 0 (iold s) (iF p)) := by
    intro p hp
    let m := k036_call (sourceEnergy (Cap false) 0) [s,physicalProjection x d n (iF p)]
    have hgap := k036_call (h) [t,iπ p,m,k036_call (hh) [p,hp]]
    have hmatch := k036_call (incoming_g_match x d n hn S anchor w) [p,hp]
    have henergy := k036_call (incoming_physical_cap_energy
      x d n hn S hS hAb anchor w D26) [s,iF p]
    k036_done incoming_cut_change hgap hmatch henergy
  k036_bind (incoming_cap_integral x d n hn S hS hAb anchor w D26) from_slots [s,t,c,hc,hzero,hp]

#print axioms incoming_cap_gap
end Incoming
end Knot036.Neck
end

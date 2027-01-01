import K036ExplicitApplication
import SevenErrors
import CapGMatch
import PhysicalCapEnergy
import RetainedMassProduct
import CapGapOutside
import CapClosedIntegral
import CapCylinderIntegral
import OutgoingPoint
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

private theorem outgoing_cut_change {e k m a b c : ℝ}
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


section Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩

local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B
  (rate true) (μ₀ true)
local notation "OD" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26
  (rate true) (μ₀ true)
local notation "oπ" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "oF" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor w.B hS
local notation "og" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "oold" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "oCS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B

local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=μ₀)
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) μ₀
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi μ₀
local notation "Caps" => (fun s : Bool => NativeGraph.piece (Cap s) (capBL s))
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))
local notation "K₁" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 (rate true) (-rate true) (rate true) (-rate true)
local notation "Ko" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 (rate true) (-rate true) (rate true) (-rate true)
local notation "mo" => outgoingMass x d n hn S hS hAb anchor w D26

theorem outgoing_cap_gap :
    GapBound ((Caps) true) ((Cyl) true) (runLinear (Ko)) (runLinear (K₁)) (mo) := by
  letI := oCS
  have bound := (outgoing_controls x d n S hS hAb anchor hn w D26 hphi).1
  refine Exists.elim bound ?_
  intro c hb
  have hc := hb.1
  have h := hb.2
  refine ⟨c,hc,?_⟩
  intro s
  let u := k036_call (runLinear (nativeCore (Cap true) (capBL true))) [s]
  let r := k036_call (runLinear (Ko)) [s]
  let t : (OD).TargetCore :=
    (k036_call (runLinear (nativeCore (OD) (cylBL true))) [r]) -
      (k036_call (runLinear (K₁)) [u])
  have hzero := k036_call (Knot036.Back.Outgoing.cap_gap_outside
    x d n hn S hS hAb anchor w.B D26 (rate true)) [cylBL true,s,u]
  have hh := k036_call (Knot036.Back.Outgoing.outgoing_posting_symbol
    x d n hn S hS hAb anchor w D26 hphi) [cylBL true,capBL true,s]
  have hp : ∀ p ∈ (oF).source, targetEnergy OD 0 t (oπ p) ≤
      c * (og (oF p) * energy OCap 1 0 (oold s) (oF p)) := by
    intro p hp
    let m := k036_call (sourceEnergy (Cap true) 0) [s,outgoingNativeToPhysical x d n hn (oF p)]
    have hgap := k036_call (h) [t,oπ p,m,k036_call (hh) [p,hp]]
    have hmatch := k036_call (outgoing_g_match x d n hn S hS anchor w) [p,hp]
    have henergy := k036_call (outgoing_physical_cap_energy
      x d n hn S hS hAb anchor w D26) [s,oF p]
    k036_done outgoing_cut_change hgap hmatch henergy
  k036_bind (outgoing_cap_integral x d n hn S hS hAb anchor w D26) from_slots [s,t,c,hc,hzero,hp]

#print axioms outgoing_cap_gap
end Outgoing
end Knot036.Neck
end

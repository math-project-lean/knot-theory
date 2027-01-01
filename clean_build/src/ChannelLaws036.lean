import IncomingGerms036
import PostLaw036
import OutgoingVolume036
import IncomingVolume036
import CapRows036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P053 SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort P037Postings Geometry.GG26CanonicalFibre P036OriginalTargetDensity
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness Knot036.Neck
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B

local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩


local notation "A₂" => P043OutgoingPhysical.atlas x d n hn S anchor B hS
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "oc" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "nc" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "D₂" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "a0" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "a1" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "ad" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS


variable (hAb : EndpointIndexContracts.AbelianBoundary S)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Cin" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 0 (-0)
local notation "Cout" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 0 (-0)

theorem incoming_laws : capLaws (Cin) := by
  refine ⟨incoming_positive x d n hn S hS anchor B hAb D26,
    incoming_volume x d n hn S hS anchor B hAb D26, in_local x d n, ?_, fun _ => rfl,rfl,rfl⟩
  intro i j a b z _ _ he
  k036_done in_action_injective x d n a.val b.val z he

theorem outgoing_local :
    letI := c₂
    P038NativePacket.DeckLocal (A₂) := by
  letI := c₂
  apply local_shift_deck 𝓘(ℝ,Plane) (nc) (F) (D₂)
  intro p k q hq hq'
  have he : ((nc) p).source =
      (P043QuotientAtlasAllRefinement.window 𝓘(ℝ,Plane) (oc) (F) (a0) (a1) (ad) p).domain :=
    P043QuotientAtlasAllRefinement.charts_source 𝓘(ℝ,Plane) (oc) (F) (a0) (a1) (ad) p
  rw [he] at hq hq'
  k036_done window_shift (fun k => ((F) k).toHomeomorph) (a0) (a1)
    (out_free x d n hn S hS anchor B) p.2.val ((ad) p.2.val)
    ((oc) p.1).source ((oc) p.1).open_source p.2.property k q hq hq'

theorem outgoing_unique :
    letI := c₂
    arrowUnique (A₂) := by
  letI := c₂
  intro i j a b z ha hb he
  exact local_shift_germ 𝓘(ℝ,Plane) (nc) (F) (D₂) (out_free x d n hn S hS anchor B) a b z ha hb he

theorem outgoing_laws : capLaws (Cout) := by
  exact ⟨outgoing_positive x d n hn S hS anchor B hAb D26,
    outgoing_volume x d n hn S hS anchor B hAb D26, outgoing_local x d n hn S hS anchor B,
    outgoing_unique x d n hn S hS anchor B, fun _ => rfl,rfl,rfl⟩

#print axioms incoming_laws
#print axioms outgoing_local
#print axioms outgoing_unique
#print axioms outgoing_laws
end Knot036.Tail
end

import FrameTransfer
import WeightedMass
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 280000

open MeasureTheory Manifold
open scoped Topology Manifold

namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.P043OriginalWeight
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry
open P036OriginalTargetDensity P043GlobalOrderedChannelEnergy P043ChannelMeasureTransport

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)

section Incoming

local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "ICap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor w.B
  (rate false) (μ₀ false)
local notation "iold" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26


theorem incoming_physical_cap_energy (s : (Cap false).SourceCore)
    (p : ActualIncomingNativeCap x d) :
    sourceEnergy (Cap false) 0 s (physicalProjection x d n p) =
      energy ICap 1 0 (iold s) p := by
  letI := P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
  have hPhysical := P043GlobalIncomingEnergy.source_energy_read x d n hn S hS hAb anchor w.B
    D26 (rate false) (μ₀ false) 0 s p
  have hOrdered := congrFun (P043GlobalOrderedChannelEnergy.source_read ICap 0 (iold s)) p
  k036_done hPhysical.trans hOrdered.symm

end Incoming

section Outgoing

local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩

local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B
  (rate true) (μ₀ true)
local notation "oold" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26


theorem outgoing_physical_cap_energy (s : (Cap true).SourceCore)
    (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    sourceEnergy (Cap true) 0 s (outgoingNativeToPhysical x d n hn p) =
      energy OCap 1 0 (oold s) p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  have hPhysical := P043GlobalOutgoingEnergy.source_energy_read x d n hn S hS hAb anchor w.B
    D26 (rate true) (μ₀ true) 0 s p
  have hOrdered := congrFun (P043GlobalOrderedChannelEnergy.source_read OCap 0 (oold s)) p
  k036_done hPhysical.trans hOrdered.symm

end Outgoing

#print axioms incoming_physical_cap_energy
#print axioms outgoing_physical_cap_energy

end Knot036.Neck
end

import K036CapSquareReads
import PhysicalCapEnergy
import RetainRead
import RetainedMass
import CylinderReturnSD
import CapsFromCylinder
import OutgoingField

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 10500
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000

open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
  SourceOpenCollarGluing SourceCapFilledHausdorff SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809 Geometry.GG26CanonicalFibre
  Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P036OriginalTargetDensity P037SameWitness P037OutgoingOriginalCap
open P043ChannelMeasureTransport P043GlobalOrderedChannelEnergy

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (w : Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B
  (rate true) (μ₀ true)
local notation "oldO" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "Out" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "qphys" => outgoingNativeInteriorToPhysical x d n
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "Ix" => P043OutgoingPhysical.ChartIndex x d n hn S anchor w.B hS
local notation "NChart" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "changeAt" => P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS
local notation "domainAt" => P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS


theorem outgoing_centre (p : nativeAuxCapInterior x d n) (s : (Cap true).SourceCore) :
    let q : actual962FullPiece x d n := p
    let z := normalizedCenter x d n hn S q
    ∀ i : Ix, z ∈ domainAt q i.1 → changeAt q i.1 z ∈ (NChart i).target →
      (ch (.inl q)).projection z = Out (qphys p) ∧
      sourceEnergy (Cap true) 0 s ((Cap true).atlas.projection i (changeAt q i.1 z)) =
        energy OCap 1 0 (oldO s) (L p) := by
  letI := CS
  let q : actual962FullPiece x d n := p
  let z := normalizedCenter x d n hn S q
  intro _ _ i hz hi
  have hCentre := P043GlobalCompactOutgoingEnergy.centre_read x d n S hn anchor w hS p
  constructor
  · k036_done hCentre.2.1
  · have hProjection := outgoing_projection x d n hn S hS anchor w q i z hz hi
    have hPhysicalCentre := congrArg (outgoingNativeToPhysical x d n hn) hCentre.2.2
    let E := sourceEnergy (Cap true) 0 s
    have hMoved := congrArg E (hProjection.trans hPhysicalCentre)
    have hEnergy := Knot036.Neck.outgoing_physical_cap_energy x d n hn S hS hAb anchor w D26 s (L p)
    k036_done hMoved.trans hEnergy

#print axioms outgoing_centre

end Knot036.Added
end

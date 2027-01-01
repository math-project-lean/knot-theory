import WeightedMass
import SevenErrors
import TwoEndTests
import OutgoingMassRead
import RetainedMassRead
import NeckPieces
import AddedStar
import LeftCapRead
import PhysicalSlots
import RightIntegral
import OutputRoundtrip
import SelectedKeys
import OrdinaryReverse
import CylinderToNativeCap
import CapVanishing
import GlobalTargetBack
import OutgoingScatter
import PostedDualRead
import CutBySlots
import RawProjection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 9800

open Set Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalWeight809 Geometry.GG02.Outgoing809
  Geometry.GG26CanonicalFibre Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P036OriginalTargetDensity P037SameWitness P037OriginalFlat NativeFiniteJets
open P043RotationNativeCoordinates P043RotationNativeLocalField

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
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

local notation "Col" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Qo" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀) true
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "newC" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "I" => P043OutgoingPhysical.ChartIndex x d n hn S anchor w.B hS
local notation "A" => P043OutgoingPhysical.atlas x d n hn S anchor w.B hS
local notation "φ[" q "," j "]" => P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j
local notation "U[" q "," j "]" => P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j


theorem outgoing_field (q : actual962FullPiece x d n) (i : I) (z : E4)
    (hz : z ∈ U[q,i.1]) (hi : φ[q,i.1] z ∈ (newC i).target)
    (r : ℕ) (s : P043RotationOutgoingRefinementEnergy.QuotientCore x d n hn S hS hAb anchor w.B D26 r)
    (v : Fin r → E4) :
    letI := CS
    localField x d S hS hAb anchor (𝓡 4) C cov (old s) (param q) z v =
      s.val i (φ[q,i.1] z) (fun k => fderiv ℝ φ[q,i.1] z (v k)) := by
  letI := CS
  let u := fun k : Fin r => fderiv ℝ φ[q,i.1] z (v k)
  have hLocal := P043RotationNativeLocalField.localField_chart x d S hS hAb anchor
    (𝓡 4) C cov (old s) (param q) i.1 z hz.2 v
  let act := P037ActualNative.outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
  have hZero := P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
  have hAdd := P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
  have hType := P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS
  have hOld := P043RotationRefinementEnergy.oldCore_read x d S hS hAb anchor D26
    (𝓡 4) C cov act hZero hAdd hType (P043OutgoingPhysical.coverData x d n hn S anchor w.B hS)
    s i (φ[q,i.1] z) hi
  have hSlot := congrArg (fun a : NativeOrdered 4 r Col => a u) hOld
  k036_done hLocal.trans hSlot


theorem outgoing_projection (q : actual962FullPiece x d n) (i : I) (z : E4)
    (hz : z ∈ U[q,i.1]) (hi : φ[q,i.1] z ∈ (newC i).target) :
    letI := CS
    (A).projection i (φ[q,i.1] z) = outgoingNativeToPhysical x d n hn (param q z) := by
  letI := CS
  have hPoint : (C i.1).symm (φ[q,i.1] z) = param q z :=
    (C i.1).left_inv hz.2.2
  k036_done congrArg (outgoingNativeToPhysical x d n hn) hPoint


theorem outgoing_compact_weight (q : actual962FullPiece x d n) (i : I) (z : E4)
    (hz : z ∈ U[q,i.1]) (hi : φ[q,i.1] z ∈ (newC i).target)
    (hg : g ((ch (.inl q)).projection z) ≠ 0) :
    (CC).weight.val ((ch (.inl q)).projection z) =
      (Qo).weight.val ((Qo).atlas.projection i (φ[q,i.1] z)) := by
  letI := CS
  have hWeight := P043WeightedCompactCapGeometry.outgoing_chart_weight x d n S hn anchor w
    hS hphi μ₀ hAb D26 q z hz.1 hg
  have hProjection : (Qo).atlas.projection i (φ[q,i.1] z) =
      outgoingNativeToPhysical x d n hn (param q z) := by
    k036_done outgoing_projection x d n hn S hS anchor w q i z hz hi
  have hPhysical := congrArg ((Qo).weight.val) hProjection.symm
  k036_done hWeight.trans hPhysical

#print axioms outgoing_field
#print axioms outgoing_projection
#print axioms outgoing_compact_weight
end Knot036.Added


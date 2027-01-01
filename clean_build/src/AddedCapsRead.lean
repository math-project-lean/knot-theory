import K036ExplicitApplication
import WeightedMass
import SevenErrors
import TwoEndTests
import NaturalLine
import K036OutgoingMixed
import NativeGradient
import PhysicalQuadrant
import FullEndStar
import DualOnCover
import PhysicalTrace
import RightCapRead
import PhysicalEnergyLaw
import SelectedFull
import CapSupport
import AddedStar
import LeftCapRead
import PostedReturn
import PullOne

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10000

open Set Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809 Geometry.GG26CanonicalFibre
  Geometry.GG41Original GG28Construction
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P036OriginalTargetDensity P043NativeChannelCores P037SameWitness
open P037OriginalFlat P043RotationNativeCoordinates P043RotationNativeLocalField NativeFiniteJets
open Knot036.Atlas

universe u
section
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance transportAttachmentTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

private theorem transport_cap_values (D7 : GG07Data x d n S hn)
    (metric : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn metric D7.charts.beta)
    (D : Family x d n S hn D7.charts.beta)
    (F H : P043RotationFullOrderedSection.Data D 1)
    (he : ∀ (i : D7.native.Chart) (y : E4), y ∈ D7.native.domain i →
      ∀ u : Fin 1 → E4, F.value (D7.charts.finite.index i) y u =
        H.value (D7.charts.finite.index i) y u)
    (j : Normalized809Index x d n S) (z : E4)
    (hz : z ∈ (normalized809Family x d n S hn D7.charts.beta j).domain)
    (v : Fin 1 → E4) : F.value j z v = H.value j z v := by
  have hDomain := P043RotationSelectedSource.sourceDomain_all x d n S hn D7 metric D5 j z hz
  let i := hDomain.choose
  let A := hDomain.choose_spec.choose
  have hA : z ∈ A.base.source := hDomain.choose_spec.choose_spec
  have hy : A.base z ∈ D7.native.domain i := A.target (A.base.map_source hA)
  have h := he i (A.base z) hy (fun k => fderiv ℝ A.base z (v k))
  exact (D.E A z).injective ((F.covariant A z hA v).symm.trans
    (h.trans (H.covariant A z hA v)))
end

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

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "G" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "idx" => w.Q.D7.charts.finite.index
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "frame" => initialFrame S hS hAb anchor
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "family" => P043GlobalCompactCapsSourceBound.family x d n S hn anchor w hS hAb pos hR D26 hphi μ₀
local notation "full" => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR


private theorem join_selected_reads {V : Type*} {a b c e : V}
    (h₁ : b = a) (h₂ : b = c) (h₃ : e = c) : a = e :=
  h₁.symm.trans (h₂.trans h₃.symm)

local notation "readOne" => P043RotationFullOrderedSection.Data.value (D := QF) (r := 1)

private theorem matched_cap_reads (si : (Cap false).SourceCore) (so : (Cap true).SourceCore)
    (i : w.Q.D7.native.Chart) (y : E4) (hy : y ∈ w.Q.D7.native.domain i) (u : Fin 1 → E4) :
    (k036_call (readOne) [k036_call (full) [k036_call (runLinear G) [(si,so)]], idx i, y]) u =
      (k036_call (readOne) [k036_call (family) [si,so], idx i, y]) u := by
  let s := k036_call (runLinear G) [(si,so)]
  let a := (k036_call (readOne) [k036_call (full) [s], idx i, y]) u
  let b := selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i (s.val i y u)
  let L := k036_call (P043RotationCompactCaps.one x d n S hS hAb anchor hn w pos hR D26)
    [si, so, idx i, y]
  let e := (k036_call (readOne) [k036_call (family) [si,so], idx i, y]) u
  let hFull := k036_call (P043GlobalSelectedSourceEnergy.full_source_readback
    x d n S hn anchor w hS hAb pos hR) [s, i, y, hy, u]
  let hCore := k036_call (P043RotationCompactCaps.core_read x d n S hS hAb anchor hn w pos hR D26)
    [(si,so), i, y, hy, u]
  p053_kernel_application (@join_selected_reads AdjointModel)
    [a, b, L (u 0), e, hFull, hCore, continuousMultilinearCurryFin1_symm_apply L u]

private theorem full_family_values (si : (Cap false).SourceCore) (so : (Cap true).SourceCore)
    (j : Normalized809Index x d n S) (z : E4) (hz : z ∈ (ch j).domain)
    (v : Fin 1 → E4) :
    (k036_call (readOne) [k036_call (full) [k036_call (runLinear G) [(si,so)]], j, z]) v =
      (k036_call (readOne) [k036_call (family) [si,so], j, z]) v := by
  p053_kernel_application (transport_cap_values x d n hn S)
    [w.Q.D7, w.Q.g, w.Q.D5, QF, k036_call (full) [k036_call (runLinear G) [(si,so)]], k036_call (family) [si,so],
     k036_call (matched_cap_reads x d n hn S hS hAb pos anchor w hR D26 hphi) [si, so],
     j, z, hz, v]


include hphi in
theorem full_caps_incoming (si : (Cap false).SourceCore) (so : (Cap true).SourceCore)
    (a : incomingCapBall) (z : E4) (hz : z ∈ (ch (.inr (.inl a))).domain) (v : Fin 1 → E4) :
    (k036_call (readOne) [k036_call (full) [k036_call (runLinear G) [(si,so)]], ((.inr (.inl a)) : Normalized809Index x d n S), z]) v =
      g ((ch (.inr (.inl a))).projection z) • (frame).symm (si.val () z v) := by
  let j : Normalized809Index x d n S := (.inr (.inl a))
  let lhsRead := (k036_call (readOne) [k036_call (full) [k036_call (runLinear G) [(si,so)]], j, z]) v
  let midRead := (k036_call (readOne) [k036_call (family) [si,so], j, z]) v
  let rhsRead := g ((ch (.inr (.inl a))).projection z) • (frame).symm (si.val () z v)
  p053_kernel_application (@Eq.trans AdjointModel)
    [lhsRead, midRead, rhsRead,
     k036_call (full_family_values x d n hn S hS hAb pos anchor w hR D26 hphi)
       [si, so, j, z, hz, v],
     k036_call (P043GlobalCompactCapsSourceBound.family_incoming x d n S hn anchor w hS hAb
       pos hR D26 hphi μ₀) [si, so, a, z, hz, v]]


include hphi in
theorem full_caps_outgoing (si : (Cap false).SourceCore) (so : (Cap true).SourceCore)
    (q : actual962FullPiece x d n) (z : E4) (hz : z ∈ (ch (.inl q)).domain) (v : Fin 1 → E4) :
    letI := CS
    (k036_call (readOne) [k036_call (full) [k036_call (runLinear G) [(si,so)]], ((.inl q) : Normalized809Index x d n S), z]) v =
      g ((ch (.inl q)).projection z) •
        (frame).symm ((k036_call (localField x d S hS hAb anchor (𝓡 4) C cov (q := 1))
          [k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [so], param q, z]) v) := by
  letI := CS
  let j : Normalized809Index x d n S := (.inl q)
  let lhsRead := (k036_call (readOne) [k036_call (full) [k036_call (runLinear G) [(si,so)]], j, z]) v
  let midRead := (k036_call (readOne) [k036_call (family) [si,so], j, z]) v
  let rhsRead := g ((ch (.inl q)).projection z) •
        (frame).symm ((k036_call (localField x d S hS hAb anchor (𝓡 4) C cov (q := 1))
          [k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [so], param q, z]) v)
  p053_kernel_application (@Eq.trans AdjointModel)
    [lhsRead, midRead, rhsRead,
     k036_call (full_family_values x d n hn S hS hAb pos anchor w hR D26 hphi)
       [si, so, j, z, hz, v],
     k036_call (P043GlobalCompactCapsSourceBound.family_outgoing x d n S hn anchor w hS hAb
       pos hR D26 hphi μ₀) [si, so, q, z, hz, v]]


#print axioms full_caps_incoming
#print axioms full_caps_outgoing
end Knot036.Added


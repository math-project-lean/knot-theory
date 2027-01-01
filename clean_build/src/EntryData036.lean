import EntryPull036
import ExitPull036
import ExitPost036
import ExitFlatPatch036
import EntryFlatPatch036
import LocalSheet036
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
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "g₁" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "A₁" => P043IncomingPhysicalAtlas.atlas x d n
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "ic" => fun _ : Unit => (L).toPartialDiffeomorph
local notation "Iρ" => fun (i : Unit) (z : Plane) => density4 ((g₁).tensor i z)

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor

local notation "Cin" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)

local notation "R₁" => fun (i : Unit) => onFrame ((A₁).domain i) ((g₁).tensor i)
  ((g₁).symmetric i) ((g₁).positive i)
local notation "Γ₁" => P026LC.nativeLC (A₁) (g₁)

local notation "B₁" => P043IncomingPhysicalChannel.coefficientLaws x d n hn S hS hAb anchor B (deck₀) 0 (-0)

theorem entry_data (s : OneRaw (Cin)) (hs : matchesOne (Cin) s)
    (t : Unit → Plane → NativeAlternating 4 2 VV)
    (ht : ∀ i z, z ∈ (A₁).domain i →
       outputAt (Cin) i (s i) z = (0,plus_phys (Cin) i z (t i z))) :
    letI := c₁
    primal_data (ic) (Iρ) (R₁) s t := by
  letI := c₁
  intro i
  refine ⟨hs.1 i, (Γ₁) i, (Cin).hodge.star i, outputAt (Cin) i, tFrame (Cin) i,
    entry_flat_patch x d n hn S hS anchor B hAb pos i, ?_⟩
  intro z hz
  exact ht i z hz

theorem entry_dual (s : TwoRaw (Cin)) (hs : matchesTwo (Cin) s)
    (hy : ∀ u, pairsZero (Cin) s (Knot036.NativeGraph.plain (Cin) (B₁) u)) :
    letI := c₁
    dual_data (ic) (Iρ) (R₁) s := by
  letI := c₁
  intro i
  refine ⟨hs.1 i, (Γ₁) i, (Cin).hodge.star i, outputAt (Cin) i, tFrame (Cin) i,
    entry_flat_patch x d n hn S hS anchor B hAb pos i, hs.2.2.2 i, ?_⟩
  exact unit_orthogonal (Cin) (B₁) (incoming_laws x d n hn S hS anchor B hAb (deck₀)) i s hs hy

#print axioms entry_data
#print axioms entry_dual
end Knot036.Tail
end

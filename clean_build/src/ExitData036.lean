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
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩


local notation "g₂" => P043OutgoingPhysical.metric x d n hn S anchor B hS
local notation "A₂" => P043OutgoingPhysical.atlas x d n hn S anchor B hS
local notation "nc" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "sel" => P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS

local notation "Mρ" => fun (i : sel) (z : Plane) => density4 ((g₂).tensor i z)

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor

local notation "Cout" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)

local notation "R₂" => fun (i : sel) => onFrame ((A₂).domain i) ((g₂).tensor i)
  ((g₂).symmetric i) ((g₂).positive i)
local notation "Γ₂" => P026LC.nativeLC (A₂) (g₂)

local notation "B₂" => P043OutgoingPhysical.coefficientLaws x d n hn S hS hAb anchor B (deck₀) 0 (-0)

theorem exit_data (s : OneRaw (Cout)) (hs : matchesOne (Cout) s)
    (t : sel → Plane → NativeAlternating 4 2 VV)
    (ht : ∀ i z, z ∈ (A₂).domain i →
       outputAt (Cout) i (s i) z = (0,plus_phys (Cout) i z (t i z))) :
    letI := c₂
    primal_data (nc) (Mρ) (R₂) s t := by
  letI := c₂
  intro i
  refine ⟨hs.1 i, (Γ₂) i, (Cout).hodge.star i, outputAt (Cout) i, tFrame (Cout) i,
    exit_flat_patch x d n hn S hS anchor B hAb pos i, ?_⟩
  intro z hz
  exact ht i z hz

theorem exit_dual (s : TwoRaw (Cout)) (hs : matchesTwo (Cout) s)
    (hy : ∀ u, pairsZero (Cout) s (Knot036.NativeGraph.plain (Cout) (B₂) u)) :
    letI := c₂
    dual_data (nc) (Mρ) (R₂) s := by
  letI := c₂
  intro i
  refine ⟨hs.1 i, (Γ₂) i, (Cout).hodge.star i, outputAt (Cout) i, tFrame (Cout) i,
    exit_flat_patch x d n hn S hS anchor B hAb pos i, hs.2.2.2 i, ?_⟩
  exact unit_orthogonal (Cout) (B₂) (outgoing_laws x d n hn S hS anchor B hAb (deck₀)) i s hs hy

#print axioms exit_data
#print axioms exit_dual
end Knot036.Tail
end

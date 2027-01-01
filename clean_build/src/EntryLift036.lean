import FlatGather036
import EntryCharts036
import GlobalFields036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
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
local notation "NN" => ActualIncomingNativeCap x d
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "smoothI" => P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "ic" => fun _ : Unit => (L).toPartialDiffeomorph

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor

local notation "Cin" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)

theorem entry_one_lift (L' : VV →L[ℝ] ℂ)
    (s : OneRaw (Cin)) (hs : matchesOne (Cin) s) :
    letI := c₁; letI := smoothI
    ∃ b : NForm NN 1, ∀ z, coord ((ic) ()) b.val z = view1 L' (s () z) := by
  letI := c₁
  letI := smoothI
  k036_bind (gather_flat_one (L) L') from_slots [s (),hs.1 ()]

theorem entry_two_lift (L' : VV →L[ℝ] ℂ)
    (s : TwoRaw (Cin)) (hs : matchesTwo (Cin) s) :
    letI := c₁; letI := smoothI
    ∃ b : NForm NN 2, ∀ z, coord ((ic) ()) b.val z = view2 L' (s () z).2 := by
  letI := c₁
  letI := smoothI
  k036_bind (gather_flat_two (L) L') from_slots [s (),hs.1 ()]

theorem entry_zero_lift (L' : VV →L[ℝ] ℂ)
    (s : TwoRaw (Cin)) (hs : matchesTwo (Cin) s) :
    letI := c₁; letI := smoothI
    ∃ b : NForm NN 0, ∀ z, coord ((ic) ()) b.val z = view0 L' (s () z).1 := by
  letI := c₁
  letI := smoothI
  k036_bind (gather_flat_zero (L) L') from_slots [s (),hs.1 ()]

#print axioms entry_one_lift
#print axioms entry_two_lift
#print axioms entry_zero_lift
end Knot036.Tail
end

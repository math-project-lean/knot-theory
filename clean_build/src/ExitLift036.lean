import Gather036
import GlobalFields036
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
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩


local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "nc" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "D₂" => P043OutgoingPhysical.coverData x d n hn S anchor B hS

local notation "smoothO" => P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor
local notation "actC" => signedTransport x d S hS hAb anchor (deck₀)

local notation "Cout" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)

theorem exit_one_lift (L : VV →L[ℝ] ℂ) (χ : ZMod n → ℂ) (hχ : χ 0 = 1)
    (hL : ∀ k v, L ((actC) k v) = χ k * L v) (s : OneRaw (Cout)) (hs : matchesOne (Cout) s) :
    letI := c₂; letI := smoothO
    ∃ b : NForm OO 1, (∀ i z, z ∈ ((nc) i).target → coord ((nc) i) b.val z = view1 L (s i z)) ∧
      ∀ l, pb ((F) l).contMDiff 1 b = χ l • b := by
  letI := c₂
  letI := smoothO
  exact gather_one (nc) (F) (D₂) (W:=VV) (B':=(Cout).adjoint) L χ hχ
    (fun a _ v => hL a.shift v) ((Cout).ordered 1) s hs.1 hs.2

theorem exit_two_lift (L : VV →L[ℝ] ℂ) (χ : ZMod n → ℂ) (hχ : χ 0 = 1)
    (hL : ∀ k v, L ((actC) k v) = χ k * L v) (s : TwoRaw (Cout)) (hs : matchesTwo (Cout) s) :
    letI := c₂; letI := smoothO
    ∃ b : NForm OO 2, (∀ i z, z ∈ ((nc) i).target → coord ((nc) i) b.val z = view2 L (s i z).2) ∧
      ∀ l, pb ((F) l).contMDiff 2 b = χ l • b := by
  letI := c₂
  letI := smoothO
  exact gather_two (nc) (F) (D₂) (W:=VV) (B':=(Cout).adjoint) L χ hχ
    (fun a _ v => hL a.shift v) (Cout).alternating2 (fun i z => (s i z).2)
    (fun i => (hs.1 i).snd) hs.2.2.1

theorem exit_zero_lift (L : VV →L[ℝ] ℂ) (χ : ZMod n → ℂ) (hχ : χ 0 = 1)
    (hL : ∀ k v, L ((actC) k v) = χ k * L v) (s : TwoRaw (Cout)) (hs : matchesTwo (Cout) s) :
    letI := c₂; letI := smoothO
    ∃ b : NForm OO 0, (∀ i z, z ∈ ((nc) i).target → coord ((nc) i) b.val z = view0 L (s i z).1) ∧
      ∀ l, pb ((F) l).contMDiff 0 b = χ l • b := by
  letI := c₂
  letI := smoothO
  exact gather_zero (nc) (F) (D₂) (W:=VV) (B':=(Cout).adjoint) L χ hχ
    (fun a _ v => hL a.shift v) ((Cout).ordered 0) (fun i z => (s i z).1)
    (fun i => (hs.1 i).fst) hs.2.1

#print axioms exit_one_lift
#print axioms exit_two_lift
#print axioms exit_zero_lift
end Knot036.Tail
end

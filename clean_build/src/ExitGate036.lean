import CokerClosed036
import SigmaInverse036
import NormalLiftRead036
import CylinderEnd036
import ExitDualSmooth036
import ExitPrim036
import CapIntegral036
import ExitFamily036
import ExitBasis036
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (m₀ : ℕ)
  (S : ASDSetup.Raw.{u} d.disk (m₀+1) x.omega) 
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d (m₀+1) S (Nat.succ_pos m₀) anchor)
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)
local notation "π₂" => outgoingNativeToPhysical x d (m₀+1) (Nat.succ_pos m₀)
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d (m₀+1) (Nat.succ_pos m₀) S anchor B
local notation "μ₂" => actualGG40NativeSeamMeasure x d (m₀+1) (Nat.succ_pos m₀) S anchor B
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)) :=
  outgoingNativeAuxiliary_hausdorff x d (m₀+1) (Nat.succ_pos m₀)
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩


local notation "g₂" => P043OutgoingPhysical.metric x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "A₂" => P043OutgoingPhysical.atlas x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "nc" => P043OutgoingPhysical.charts x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "sel" => P043OutgoingPhysical.ChartIndex x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS

local notation "Mρ" => fun (i : sel) (z : Plane) => density4 ((g₂).tensor i z)
local notation "smoothO" => P037OutgoingAtlas.smoothManifold x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "deck₀" => deck x d (m₀+1) S hS hAb pos anchor

local notation "Cout" => P043OutgoingPhysical.channel x d (m₀+1) (Nat.succ_pos m₀) S hS hAb anchor B (deck₀) 0 (-0)
local notation "W₂" => fun t : ℝ => P043OutgoingPhysical.weight x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS t (-t)

local notation "R₂" => fun (i : sel) => onFrame ((A₂).domain i) ((g₂).tensor i)
  ((g₂).symmetric i) ((g₂).positive i)

open Knot036.NativeGraph NativePositiveWeights

local notation "B₂" => P043OutgoingPhysical.coefficientLaws x d (m₀+1) (Nat.succ_pos m₀) S hS hAb anchor B (deck₀) 0 (-0)
local notation "H₂" => fun p : OO => height (Cout) (W₂) (π₂ p)

local notation "r₂" => actualOutgoingNativeEndHeight x d (m₀+1) (Nat.succ_pos m₀)

local instance : SigmaCompactSpace (ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)) :=
  P037OutgoingMeasure.outgoingNative_sigmaCompact x d (m₀+1) (Nat.succ_pos m₀)

set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000

local notation "eₒ" => end_post x d m₀ S hS anchor B
local notation "by₂" => outgoingBoundaryChartedSpace x d (m₀+1) (Nat.succ_pos m₀)

def exit_gate : Prop :=
  letI := c₂
  letI := smoothO
  letI := by₂
  cylinder_end (nc) (Mρ) (R₂) (μ₂) (r₂) (H₂) (eₒ) B.gamma

theorem exit_test (hp : 0 < m₀) (I : SourceEndpointContracts.Task0306.Input)
    (hcomp : ∃ ell : ℕ, ((m₀+1:ℕ):ℝ) * x.omega.val = (ell:ℝ))
    (h : exit_gate x d m₀ S hS anchor B hAb pos) :
    testSmooth (Cout) (B₂) (W₂) (Fin 2 → ℂ) := by
  letI := c₂
  letI := smoothO
  letI := by₂
  have hr := cylinder_steady (nc) (Mρ) (R₂) (μ₂) (r₂) (H₂) (eₒ) B.gamma h
    (exit_one x d m₀ S hS anchor B)
  obtain ⟨G,hG,hK,hpos,he⟩ := exit_basis x d m₀ S hS anchor B hp I hcomp
  have hc : ∀ v, IsCompact (supportF (G v)) := by
    obtain ⟨K,hK,hsub⟩ := hK
    exact fun v => hK.of_isClosed_subset isClosed_closure (hsub v)
  obtain ⟨T,hT⟩ := exit_post x d (m₀+1) (Nat.succ_pos m₀) S hS anchor B hAb pos (G.restrictScalars ℝ) (fun v => (hG v).2) hc
  refine ⟨T,exit_prim x d (m₀+1) (Nat.succ_pos m₀) S hS anchor B hAb pos T hr G hK (fun v => (hG v).1) hpos hT,?_⟩
  apply exit_dual_smooth x d (m₀+1) (Nat.succ_pos m₀) S hS anchor B hAb pos (by omega) T h.1 G hT
  · exact fun a ha hf => h.2.2.2.2 a (exit_fixed x d m₀ S hS anchor B hp a ha hf)
  · exact fun a ha hf ho => h.2.2.2.2 a (he a ha hf ho)

#print axioms exit_gate
#print axioms exit_test
end Knot036.Tail
end

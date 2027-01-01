import ExitStraight036
import CylinderData036
import ExitBoundaryConnected036
import HeightSmooth036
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

local notation "H₂" => fun p : OO => height (Cout) (W₂) (π₂ p)

local notation "r₂" => actualOutgoingNativeEndHeight x d (m₀+1) (Nat.succ_pos m₀)

local instance : SigmaCompactSpace (ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)) :=
  P037OutgoingMeasure.outgoingNative_sigmaCompact x d (m₀+1) (Nat.succ_pos m₀)

set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000

local notation "eₒ" => end_post x d m₀ S hS anchor B
local notation "by₂" => outgoingBoundaryChartedSpace x d (m₀+1) (Nat.succ_pos m₀)

open P037AuxiliaryGlobalMetric P037MetricGluing P037GlobalMetric P037OrientedCharts
open P037OrientedGeometry P043QuotientAtlasAllRefinement
theorem exit_cylinder_data :
    letI := c₂
    letI := smoothO
    letI := by₂
    cylinder_data (γ:=B.gamma) (nc) (Mρ) (R₂) (eₒ) (r₂) (μ₂) (H₂) := by
  letI := c₂
  letI := smoothO
  letI := by₂
  have h := exit_book x d (m₀+1) (Nat.succ_pos m₀) S hS anchor B
  refine ⟨exit_collared x d m₀ S hS anchor B,
    exit_straight x d m₀ S hS anchor B, h, exit_volume x d (m₀+1) (Nat.succ_pos m₀) S hS anchor B,
    actualOutgoingNativeEndHeight_sublevel_compact x d (m₀+1) (Nat.succ_pos m₀), exit_connected x d m₀ S hS anchor B, ?_, ?_⟩
  · apply log_on_atlas (nc) (Mρ) h.1 (fun p => ((W₂) 1).val (π₂ p)) (fun p => ((W₂) 1).pos _)
    intro i
    have he : (fun p : OO => ((W₂) 1).val (π₂ p)) ∘ (((nc) i).symm : Plane → OO) =
        fun z => ((W₂) 1).val ((A₂).projection i z) := by
      funext z
      exact congrArg ((W₂) 1).val (exit_projection x d (m₀+1) (Nat.succ_pos m₀) S hS anchor B i z)
    rw [he]
    exact ((W₂) 1).smooth i
  · intro p hp
    change Real.log (((W₂) 1).val (π₂ p)) = (r₂) p
    rw [out_exp x d (m₀+1) (Nat.succ_pos m₀) S hS anchor B 1 p hp, Real.log_exp,one_mul]
#print axioms exit_cylinder_data
end Knot036.Tail
end

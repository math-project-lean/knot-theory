import KadBalance
import ActualLocalPair
import ErasedTerm036
import CarryForm036
import SimplifyOrbital036
import SignedClock036
import FilledPeriods036
import ExitMass036
import PoolEnd036
import PrimalEnd036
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
local notation "π₂" => outgoingNativeToPhysical x d n hn
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "μ₂" => actualGG40NativeSeamMeasure x d n hn S anchor B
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
local notation "smoothO" => P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "deck₀" => deck x d n S hS hAb pos anchor
local notation "χ₁" => fun k : ZMod n => zeta x ^ k.val
local notation "χ₀" => fun _ : ZMod n => (1 : ℂ)

local notation "Q₁" => root_read x d n S hS anchor hAb
local notation "Q₀" => axis_read x d n S hS anchor hAb
local notation "col" => root_column x d n S hS anchor hAb
local notation "Cout" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)
local notation "W₂" => fun t : ℝ => P043OutgoingPhysical.weight x d n hn S anchor B hS t (-t)

local notation "R₂" => fun (i : sel) => onFrame ((A₂).domain i) ((g₂).tensor i)
  ((g₂).symmetric i) ((g₂).positive i)

open Knot036.NativeGraph NativePositiveWeights

local notation "H₂" => fun p : OO => height (Cout) (W₂) (π₂ p)

local notation "r₂" => actualOutgoingNativeEndHeight x d n hn

local instance : SigmaCompactSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  P037OutgoingMeasure.outgoingNative_sigmaCompact x d n hn

set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000

theorem exit_prim (T : (Fin 2 → ℂ) →ₗ[ℝ] (Cout).TargetCore) :
    letI := c₂; letI := smoothO
    steady_end (nc) (Mρ) (R₂) (μ₂) (r₂) (H₂) →
    ∀ G : (Fin 2 → ℂ) →ₗ[ℂ] NForm OO 2,
      (∃ K : Set OO, IsCompact K ∧ ∀ j, supportF (G j) ⊆ K) →
      (∀ j, dForm (G j) = 0) →
      (∀ j, j ≠ 0 → 0 < ∫ p, cross (nc) (Mρ) (G j) (G j) p ∂(μ₂)) →
      (∀ j i z, z ∈ ((nc) i).target → targetField (Cout) (T j) i z =
        (0,plus_phys (Cout) i z ((col).compContinuousAlternatingMap (coord ((nc) i) (G j).val z)))) →
      primSmooth (Cout) (W₂) T := by
  letI := c₂
  letI := smoothO

  letI := exit_finite x d n hn S hS anchor B
  letI := exit_open_pos x d n hn S hS anchor B

  intro h G hc hd hp ht
  obtain ⟨q,hq⟩ := primal_end (nc) (Mρ) (R₂) (μ₂) (Q₀) (Q₁)
    (component_sum x d n S hS anchor hAb) (r₂) (H₂) h n hn G (map_zero G) hc hd hp
  refine ⟨q,?_⟩
  intro s j hs hy
  obtain ⟨a,ha,da⟩ := exit_one_lift x d n hn S hS anchor B hAb pos (Q₀) (χ₀) (rfl)
    (axis_shift x d n S hS anchor hAb pos) s hs
  obtain ⟨b,hb,db⟩ := exit_one_lift x d n hn S hS anchor B hAb pos (Q₁) (χ₁) (by simp)
    (root_shift x d n S hS anchor hAb pos) s hs
  let t := fun i z => (col).compContinuousAlternatingMap (coord ((nc) i) (G j).val z)
  have he := exit_data x d n hn S hS anchor B hAb pos s hs t (fun i z hz => (hy i z hz).trans (ht j i z hz))
  have hv := column_fields (nc) (Q₀) (Q₁) (col)
    (fun z => (read_column x d n S hS anchor hAb z).1)
    (fun z => (read_column x d n S hS anchor hAb z).2) (G j)
  intro f hf
  exact hq s t a b j he ha hb hv.1 hv.2 f (exit_samples x d n hn S hS anchor B hAb pos s q f hf a b ha hb)

#print axioms exit_prim
end Knot036.Tail
end

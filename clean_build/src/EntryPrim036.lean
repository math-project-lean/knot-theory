import K036GapIncoming
import K036GapOutgoing
import EntryMass036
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
local notation "NN" => ActualIncomingNativeCap x d
local notation "π₁" => physicalProjection x d n
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "μ₁" => P037IncomingMeasure.nativeMeasure x d n hn S hS
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "g₁" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "A₁" => P043IncomingPhysicalAtlas.atlas x d n
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "smoothI" => P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "ic" => fun _ : Unit => (L).toPartialDiffeomorph
local notation "Iρ" => fun (i : Unit) (z : Plane) => density4 ((g₁).tensor i z)

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor

local notation "Q₁" => root_read x d n S hS anchor hAb
local notation "Q₀" => axis_read x d n S hS anchor hAb
local notation "Cin" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)
local notation "W₁" => fun t : ℝ => P043IncomingPhysicalWeight.weight x d n hn S anchor B t (-t)

local notation "R₁" => fun (i : Unit) => onFrame ((A₁).domain i) ((g₁).tensor i)
  ((g₁).symmetric i) ((g₁).positive i)

open Knot036.NativeGraph NativePositiveWeights

local notation "H₁" => fun p : NN => height (Cin) (W₁) (π₁ p)

local notation "r₁" => endHeight x d

local instance : SigmaCompactSpace (ActualIncomingNativeCap x d) := sigma_in x d

set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000

theorem entry_prim :
    letI := c₁; letI := smoothI
    steady_end (ic) (Iρ) (R₁) (μ₁) (r₁) (H₁) →
    primSmooth (Cin) (W₁) (0 : (Fin 0 → ℝ) →ₗ[ℝ] (Cin).TargetCore) := by
  letI := c₁
  letI := smoothI

  letI := (radialHomeomorph x d).symm.t2Space
  letI := chart_finite (ic) (Iρ) (entry_positive x d n hn S hS anchor B) (μ₁) (entry_volume x d n hn S hS anchor B)
  letI := chart_positive (ic) (Iρ) (entry_positive x d n hn S hS anchor B) (μ₁) (entry_volume x d n hn S hS anchor B)

  intro h
  let G : (Fin 0 → ℝ) → NForm NN 2 := fun _ => 0
  have hc : ∃ K : Set NN, IsCompact K ∧ ∀ j, supportF (G j) ⊆ K :=
    ⟨∅,isCompact_empty,fun _ => zero_support.subset⟩
  have hd : ∀ j, dForm (G j) = 0 := fun _ => map_zero _
  have hp : ∀ j, j ≠ 0 → 0 < ∫ p, cross (ic) (Iρ) (G j) (G j) p ∂(μ₁) :=
    fun _ hj => (hj (Subsingleton.elim _ _)).elim
  obtain ⟨q,hq⟩ := primal_end (ic) (Iρ) (R₁) (μ₁) (Q₀) (Q₁)
    (component_sum x d n S hS anchor hAb) (r₁) (H₁) h n hn G rfl hc hd hp
  refine ⟨q,?_⟩
  intro s j hs hy
  obtain ⟨a,ea⟩ := entry_one_lift x d n hn S hS anchor B hAb pos (Q₀) s hs
  have ha : chart_field (ic) a (fun i z => view1 (Q₀) (s i z)) :=
    fun _ z _ => ea z
  obtain ⟨b,eb⟩ := entry_one_lift x d n hn S hS anchor B hAb pos (Q₁) s hs
  have hb : chart_field (ic) b (fun i z => view1 (Q₁) (s i z)) :=
    fun _ z _ => eb z
  let t := fun (_ : Unit) (_ : Plane) => (0 : NativeAlternating 4 2 VV)
  have he := entry_data x d n hn S hS anchor B hAb pos s hs t (by
    intro i z hz
    rw [hy i z hz]
    change Knot036.Cutoff.observe (Cin) i z 0 = (0,plus_phys (Cin) i z 0)
    rw [map_zero,map_zero]
    rfl)
  have hv (L' : VV →L[ℝ] ℂ) : chart_field (ic) 0 (fun i z => view2 L' (t i z)) := by
    intro i z hz
    change coord ((ic) i) (0 : NRaw NN 2) z = view2 L' 0
    rw [map_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  intro f hf
  exact hq s t a b j he ha hb (hv _) (hv _) f (entry_samples x d n hn S hS anchor B hAb pos s q f hf a b ha hb)

#print axioms entry_prim
end Knot036.Tail
end

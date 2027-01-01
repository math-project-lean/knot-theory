import FiniteCoordinates036
import AssembleMotion036
import NaturalFrame036
import ChartRepresentation036
import AreaDomain036
import AreaChange036
import AreaGrid036
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

open Gaussian
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "GG" => P026LC.nativeLC (A) w.Q.D8.metric
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

local notation "channel" => fun i => frameConn ((GG) i) ((RR) i)
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001
local notation "Σ₀" => actualTwoCapDivisor x d S.completion
local notation "pa" => patch (A)


local notation "au" => axis_domain x d n S anchor hn w
local notation "ap" => axis_project x d n S anchor hn w
local notation "oa" => axis_overlap x d n S anchor hn w
local notation "ac" => axis_change x d n S anchor hn w

local notation "wi" => edge_weight x d n S anchor hn w

local notation "X₀" => ActualTwoCapAttachment x d S.completion

private theorem countWithPartition (I : Type*) (J : Type*) (Y : Type*) [Fintype I] (idx : I → J)
    (D : J → Set Axis2) (π₁ : J → Axis2 → Y) (P : J → J → Axis2 → Axis2)
    (T : Set Y) (χ : I → Y → ℝ) (b : I → Axis2 → ℝ)
    (a c : J → Axis2 → ℝ) (f : J → Axis2 → Axis2) (K : Finset Y) (sign : Y → ℝ)
    (total : ℝ)
    (hK : ∀ z ∈ K, z ∈ T) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (D i))
    (hz : ∀ i, ∀ u ∈ D i, f i u = 0 ↔ π₁ i u ∈ K)
    (hj : ∀ i, ∀ u ∈ D i, f i u = 0 →
      Function.Bijective (fderiv ℝ (f i) u) ∧ jacSign (f i) u = sign (π₁ i u))
    (hg : ∀ i j, ∀ u ∈ D i ∩ π₁ i ⁻¹' (π₁ j '' D j),
      phaseCompatible (a i) (c i) (a j) (c j) (f i) (f j) (P i j) u)
    (he : ∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧ tsupport (b i) ⊆ D (idx i))
    (hp : ∀ i, Set.InjOn (π₁ i) (D i))
    (hr : ∀ i, ∀ u ∈ D (idx i), b i u = χ i (π₁ (idx i) u) ^ 2)
    (hχ : ∀ z, ∑ i, χ i z ^ 2 = 1)
    (hc : ∀ i, ∀ z ∈ T, χ i z ^ 2 ≠ 0 → z ∈ π₁ (idx i) '' D (idx i))
    (hsum : (∑ i, ∫ u, movingBoundary (b i) (a (idx i)) (c (idx i)) u /
      (-2 * Real.pi)) = total)
    (hd : ∀ i, IsOpen (D i))
    (ha : ∀ i, ContDiffOn ℝ ∞ (a (idx i)) (D (idx i)))
    (hc' : ∀ i, ContDiffOn ℝ ∞ (c (idx i)) (D (idx i)))
    (ho : ∀ i j, IsOpen (D i ∩ π₁ i ⁻¹' (π₁ j '' D j)))
    (hw : ∀ i j, ContDiffOn ℝ ∞ (fun u => χ j (π₁ (idx i) u) ^ 2) (D (idx i)))
    (hsub : ∀ i j, ∀ u ∈ D (idx i), χ j (π₁ (idx i) u) ^ 2 ≠ 0 →
      u ∈ D (idx i) ∩ π₁ (idx i) ⁻¹' (π₁ (idx j) '' D (idx j)))
    (hbij : ∀ i j, Set.BijOn (P i j) (D i ∩ π₁ i ⁻¹' (π₁ j '' D j))
      (D j ∩ π₁ j ⁻¹' (π₁ i '' D i)))
    (hsm : ∀ i j, ∀ u ∈ D i ∩ π₁ i ⁻¹' (π₁ j '' D j), ContDiffAt ℝ ∞ (P i j) u)
    (hchange : ∀ i j, ∀ u ∈ D (idx i) ∩ π₁ (idx i) ⁻¹' (π₁ (idx j) '' D (idx j)),
      let v := P (idx i) (idx j) u
      b i u = χ i (π₁ (idx j) v) ^ 2 ∧ χ j (π₁ (idx i) u) ^ 2 = b j v) :
    total = ∑ y ∈ K, sign y := by
  let U (i : I) := D (idx i)
  let π₀ (i : I) := π₁ (idx i)
  let W (i : I) (z : Y) := χ i z ^ 2
  let G (i : I) := f (idx i)
  let O (i j : I) := U i ∩ π₀ i ⁻¹' (π₀ j '' U j)
  obtain ⟨Z,hZ,hT,hval⟩ := finite_coordinates U π₀ (fun i => hp (idx i)) b W hr
    G K sign (fun y _ => hχ y) (fun i y hy => hc i y (hK y hy))
    (fun i => hz (idx i)) (fun i => hj (idx i))
  refine hsum.symm.trans (Eq.trans ?_ hval)
  exact motion_balance U b (fun i => a (idx i)) (fun i => c (idx i)) G Z
    (fun i => hd (idx i)) (fun i => (he i).1) (fun i => (he i).2.1)
    (fun i => (he i).2.2) ha hc' (fun i => hf (idx i)) hZ
    (fun i u hu => hT i u ((he i).2.2 hu))
    (fun i j u => χ j (π₀ i u) ^ 2) O (fun i j => P (idx i) (idx j))
    (fun i j => ho (idx i) (idx j)) (fun _ _ _ hu => hu.1) hw
    (fun i j y => sq_nonneg (χ j (π₀ i y))) (fun i u _ => hχ (π₀ i u)) hsub
    (fun i j => hbij (idx i) (idx j))
    (fun i j u hu => (hsm (idx i) (idx j) u hu).differentiableAt (by simp))
    hchange (fun i j => hg (idx i) (idx j))

theorem surface_root_count (h3 : 2 < n) (p q : Fin 4) (m : ℝ)
    (f : (A).Chart → Axis2 → Axis2) (K : Finset (X₀)) (sign : X₀ → ℝ)
    (hK : ∀ z ∈ K, z ∈ (Σ₀)) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) ((au) i))
    (hz : ∀ i, ∀ u ∈ (au) i, f i u = 0 ↔ (ap) i u ∈ K)
    (hj : ∀ i, ∀ u ∈ (au) i, f i u = 0 →
      Function.Bijective (fderiv ℝ (f i) u) ∧ jacSign (f i) u = sign ((ap) i u))
    (hg : ∀ i j, ∀ u ∈ (oa) i j,
      phaseCompatible
        (fun z => m * axialSlot ((channel) i) p q 0 z) (fun z => m * axialSlot ((channel) i) p q 1 z)
        (fun z => m * axialSlot ((channel) j) p q 0 z) (fun z => m * axialSlot ((channel) j) p q 1 z)
        (f i) (f j) ((ac) i j) u) :
    m * total_boundary x d n S anchor hn w p q = ∑ y ∈ K, sign y := by
  let row (k : Fin 4) (i : (A).Chart) (u : Axis2) :=
    m * axialSlot ((channel) i) p q k u
  k036_bind countWithPartition (Label (A)) (A).Chart (X₀) (pa) from_slots
    [(au), (ap), (ac), (Σ₀), chart_scalar (A), (wi), row 0, row 1, f, K, sign,
     m * total_boundary x d n S anchor hn w p q, hK, hf, hz, hj, hg,
     edge_smooth x d n S anchor hn w, axis_project_inj x d n S anchor hn w,
     edge_read x d n S anchor hn w, chart_scalar_square (A),
     edge_covers x d n S anchor hn w h3, edge_sum x d n S anchor hn w p q m,
     axis_domain_open x d n S anchor hn w,
     edge_slot_smooth x d n S anchor hn w p q 0 m,
     edge_slot_smooth x d n S anchor hn w p q 1 m,
     overlap_open x d n S anchor hn w h3, edge_partition_smooth x d n S anchor hn w,
     edge_overlaps x d n S anchor hn w h3, change_bijOn x d n S anchor hn w,
     change_smooth x d n S anchor hn w h3, edge_change x d n S anchor hn w]
#print axioms surface_root_count
end Knot036.Chart
end

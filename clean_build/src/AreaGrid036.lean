import NaturalFrame036
import ChartRepresentation036
import AreaDomain036
import SheetBoundary036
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
local notation "proj" => (A).projection
local notation "Σ₀" => actualTwoCapDivisor x d S.completion
local notation "pa" => patch (A)


local notation "au" => axis_domain x d n S anchor hn w
local notation "ap" => axis_project x d n S anchor hn w
local notation "oa" => axis_overlap x d n S anchor hn w
local notation "ac" => axis_change x d n S anchor hn w

def edge_weight (i : Label (A)) : Axis2 → ℝ :=
  if (A).order ((pa) i) = 1 then 0 else axialWeight (factor (A) i)

def edge_partition (i j : Label (A)) (u : Axis2) : ℝ :=
  chart_scalar (A) j ((ap) ((pa) i) u) ^ 2

def edge_slot (p q k : Fin 4) (m : ℝ) (i : Label (A)) (u : Axis2) : ℝ :=
  m * axialSlot ((channel) ((pa) i)) p q k u


local notation "wi" => edge_weight x d n S anchor hn w
local notation "wij" => edge_partition x d n S anchor hn w
local notation "arep" => edge_slot x d n S anchor hn w

private theorem gridWeightSmooth (r : ℕ) (D : Set Plane) (b : Plane → ℝ)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hs : tsupport b ⊆ D) :
    let g : Axis2 → ℝ := if r = 1 then 0 else axialWeight b
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {u | axisBase u ∈ D ∧ r ≠ 1} := by
  dsimp only
  split_ifs with ho
  · exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  · have h := sheet_weight_good hb hk hs
    exact ⟨h.1, h.2.1, fun _ hu => ⟨h.2.2 hu, ho⟩⟩

private theorem gridSlotSmooth (D : Set Plane) (r : ℕ) (B : Connection Plane)
    (hB : ContDiffOn ℝ ∞ B D) (p q k : Fin 4) (m : ℝ) :
    ContDiffOn ℝ ∞ (fun u => m * axialSlot B p q k u)
      {u | axisBase u ∈ D ∧ r ≠ 1} := by
  have hs : {u : Axis2 | axisBase u ∈ D ∧ r ≠ 1} ⊆ axisBase ⁻¹' D := fun _ hu => hu.1
  exact contDiffOn_const.mul ((sheetSlot_smooth hB p q (unit k)).mono hs)

private theorem gridPartitionSmooth (D : Set Plane) (r : ℕ) (g : Plane → ℝ)
    (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun u => g (axisBase u) ^ 2) {u | axisBase u ∈ D ∧ r ≠ 1} := by
  have hs : MapsTo inclAxis {u | axisBase u ∈ D ∧ r ≠ 1} D := fun _ hu => hu.1
  exact (hg.comp inclAxis.contDiff.contDiffOn hs).pow 2

private theorem gridWeightRead (r : ℕ) (D : Set Plane) (b g : Plane → ℝ)
    (hg : ∀ y ∈ D, g y = b y) (u : Axis2) (hu : axisBase u ∈ D ∧ r ≠ 1) :
    (if r = 1 then (0 : Axis2 → ℝ) else axialWeight b) u = g (axisBase u) ^ 2 := by
  rw [if_neg hu.2, hg _ hu.1]
  rfl

private theorem gridCover (Y : Type*) (U : Set Axis2) (p : Axis2 → Y)
    (T V : Set Y) (z : Y) (a : ℝ) (he : p '' U = T ∩ V)
    (hz : z ∈ T) (ha : a ≠ 0 → z ∈ V) (hw : a ^ 2 ≠ 0) : z ∈ p '' U := by
  rw [he]
  exact ⟨hz, ha (fun h => hw (by rw [h]; norm_num))⟩

private theorem gridOverlap (Y : Type*) (U : Set Axis2) (p : Axis2 → Y)
    (T V W : Set Y) (g : Y → ℝ) (he : p '' U = T ∩ V)
    (hc : ∀ z ∈ T, g z ^ 2 ≠ 0 → z ∈ W) (u : Axis2) (hu : u ∈ U)
    (hw : g (p u) ^ 2 ≠ 0) : u ∈ U ∩ p ⁻¹' W := by
  have hm : p u ∈ p '' U := ⟨u, hu, rfl⟩
  rw [he] at hm
  exact ⟨hu, hc _ hm.1 hw⟩

private theorem gridChange (Y : Type*) (U V : Set Axis2) (p q : Axis2 → Y)
    (b c : Axis2 → ℝ) (g h : Y → ℝ) (u v : Axis2)
    (hu : u ∈ U ∩ p ⁻¹' (q '' V)) (hv : v ∈ V ∧ q v = p u)
    (hb : ∀ z ∈ U, b z = g (p z) ^ 2) (hc : ∀ z ∈ V, c z = h (q z) ^ 2) :
    b u = g (q v) ^ 2 ∧ h (p u) ^ 2 = c v := by
  rw [hb u hu.1, hc v hv.1, hv.2]
  exact ⟨rfl, rfl⟩

private theorem gridBoundaryScale (r : ℕ) (b : Plane → ℝ) (B : Connection Plane)
    (p q : Fin 4) (m : ℝ) :
    (∫ u, movingBoundary (if r = 1 then 0 else axialWeight b)
        (fun z => m * axialSlot B p q 0 z) (fun z => m * axialSlot B p q 1 z) u /
        (-2 * Real.pi)) =
      m * (if r = 1 then 0 else ∫ u, boundaryRow b B p q u) := by
  split_ifs
  · simp [movingBoundary]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    unfold boundaryRow movingBoundary
    ring

theorem edge_smooth (i : Label (A)) :
    ContDiff ℝ ∞ ((wi) i) ∧ HasCompactSupport ((wi) i) ∧ tsupport ((wi) i) ⊆ (au) ((pa) i) := by
  k036_bind gridWeightSmooth from_slots
    [(A).order ((pa) i), (A).domain ((pa) i), factor (A) i,
     factor_smooth (A) w.Q.D7.laws i, factor_compact (A) i, factor_support (A) i]

theorem edge_slot_smooth (p q k : Fin 4) (m : ℝ) (i : Label (A)) :
    ContDiffOn ℝ ∞ ((arep) p q k m i) ((au) ((pa) i)) := by
  have h := actual_frames x d n S anchor hn w ((pa) i)
  k036_bind gridSlotSmooth from_slots
    [(A).domain ((pa) i), (A).order ((pa) i), (channel) ((pa) i), h.smooth, p, q, k, m]

theorem edge_partition_smooth (i j : Label (A)) :
    ContDiffOn ℝ ∞ ((wij) i j) ((au) ((pa) i)) := by
  have h₁ : ContDiffOn ℝ ∞ (chart_scalar (A) j ∘ (proj) ((pa) i)) ((A).domain ((pa) i)) := by
    k036_done P053E28.compactAtlasChi_smooth (A) Set.univ isCompact_univ
      w.Q.D7.laws.lift_complete j ((pa) i)
  k036_bind gridPartitionSmooth from_slots
    [(A).domain ((pa) i), (A).order ((pa) i), chart_scalar (A) j ∘ (proj) ((pa) i), h₁]

theorem edge_read (i : Label (A)) (u : Axis2) (hu : u ∈ (au) ((pa) i)) :
    (wi) i u = chart_scalar (A) i ((ap) ((pa) i) u)^2 := by
  k036_bind gridWeightRead from_slots
    [(A).order ((pa) i), (A).domain ((pa) i), factor (A) i,
     chart_scalar (A) i ∘ (proj) ((pa) i), chart_scalar_pull (A) i, u, hu]

theorem edge_covers (h3 : 2 < n) (j : Label (A))
    (z : ActualTwoCapAttachment x d S.completion) (hz : z ∈ (Σ₀))
    (hw : chart_scalar (A) j z ^ 2 ≠ 0) :
    z ∈ (ap) ((pa) j) '' (au) ((pa) j) := by
  k036_bind gridCover (ActualTwoCapAttachment x d S.completion) from_slots
    [(au) ((pa) j), (ap) ((pa) j), (Σ₀), (proj) ((pa) j) '' (A).domain ((pa) j),
     z, chart_scalar (A) j z, native_axis_image x d n S anchor hn w h3 ((pa) j),
     hz, chart_scalar_preimage (A) j z, hw]

theorem edge_overlaps (h3 : 2 < n) (i j : Label (A)) (u : Axis2)
    (hu : u ∈ (au) ((pa) i)) (hw : (wij) i j u ≠ 0) :
    u ∈ (oa) ((pa) i) ((pa) j) := by
  k036_bind gridOverlap (ActualTwoCapAttachment x d S.completion) from_slots
    [(au) ((pa) i), (ap) ((pa) i), (Σ₀), (proj) ((pa) i) '' (A).domain ((pa) i),
     (ap) ((pa) j) '' (au) ((pa) j), chart_scalar (A) j,
     native_axis_image x d n S anchor hn w h3 ((pa) i),
     edge_covers x d n S anchor hn w h3 j, u, hu, hw]

theorem edge_change (i j : Label (A)) (u : Axis2) (hu : u ∈ (oa) ((pa) i) ((pa) j)) :
    let v := (ac) ((pa) i) ((pa) j) u
    (wi) i u = (wij) j i v ∧ (wij) i j u = (wi) j v := by
  k036_bind gridChange (ActualTwoCapAttachment x d S.completion) from_slots
    [(au) ((pa) i), (au) ((pa) j), (ap) ((pa) i), (ap) ((pa) j),
     (wi) i, (wi) j, chart_scalar (A) i, chart_scalar (A) j, u,
     (ac) ((pa) i) ((pa) j) u, hu,
     axis_change_read x d n S anchor hn w ((pa) i) ((pa) j) u hu,
     edge_read x d n S anchor hn w i, edge_read x d n S anchor hn w j]

private theorem sumGridScale {ι : Type*} [Fintype ι] (m : ℝ)
    (f g : ι → ℝ) (eq : ∀ i, f i = m * g i) :
    (∑ i, f i) = m * ∑ i, g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => eq i)

theorem edge_sum (p q : Fin 4) (m : ℝ) :
    (∑ i : Label (A), ∫ u, movingBoundary ((wi) i) ((arep) p q 0 m i)
      ((arep) p q 1 m i) u / (-2 * Real.pi)) =
      m * total_boundary x d n S anchor hn w p q := by
  let f (i : Label (A)) := ∫ u, movingBoundary ((wi) i) ((arep) p q 0 m i)
    ((arep) p q 1 m i) u / (-2 * Real.pi)
  let g (i : Label (A)) := sheet_boundary x d n S anchor hn w i p q
  have hs (i : Label (A)) : f i = m * g i := by
    k036_bind gridBoundaryScale from_slots
      [(A).order ((pa) i), factor (A) i, (channel) ((pa) i), p, q, m]
  k036_bind (sumGridScale (ι := Label (A)) m) from_slots [f,g,hs]
#print axioms edge_weight
#print axioms edge_partition
#print axioms edge_slot
#print axioms edge_smooth
#print axioms edge_slot_smooth
#print axioms edge_partition_smooth
#print axioms edge_read
#print axioms edge_covers
#print axioms edge_overlaps
#print axioms edge_change
#print axioms edge_sum
end Knot036.Chart
end

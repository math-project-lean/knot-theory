import GG39bActualNativeCoreWeights
import P053E28NativeReconstruction
import P053E28GenuineTarget
import P053E28PartitionEstimates
import P053E28Compact
import P053E28Translated
import GG39bGuardEstimates
import BoundaryPhysicalFrames
import P046CompositionBoundaryDeRham

/-! Consolidated from P053E28OriginalPartition. -/
/-! The GC10/GG39b square partition and nested guards act on the SAME
original D7 native core. Every scalar is the original threshold-normalized
profile, and every coordinate estimate uses the original native projection. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open GG39bNativeCore GG39bNativeLocallyFinite
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (F : D7.native.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport D7.native F)

def originalPartitionCut (a : index x d n S hn D7) :
    NativeCompactCore.Core D7.native F R →ₗ[ℝ] NativeCompactCore.Core D7.native F R :=
  nativeScalar D7.native F R (scalar x d n S hn D7 a)
    (native_scalar_smooth x d n S hn D7 a)

def originalPartitionGuard (a : index x d n S hn D7) :
    NativeCompactCore.Core D7.native F R →ₗ[ℝ] NativeCompactCore.Core D7.native F R :=
  nativeScalar D7.native F R (guard x d n S hn D7 a)
    (native_guard_smooth x d n S hn D7 a)

theorem original_partition_reconstruction (s : NativeCompactCore.Core D7.native F R) :
    ∑ a, originalPartitionCut x d n S hn D7 F R a
      (originalPartitionCut x d n S hn D7 F R a s) = s :=
  native_partition_reconstruction D7.native F R
    (scalar x d n S hn D7) (native_scalar_smooth x d n S hn D7)
    s univ (fun _ _ _ h => False.elim (h (mem_univ _)))
    (fun y _ => square_sum x d n S hn D7 y)

theorem original_partition_guard_absorbs (a : index x d n S hn D7)
    (s : NativeCompactCore.Core D7.native F R) :
    originalPartitionGuard x d n S hn D7 F R a
      (originalPartitionCut x d n S hn D7 F R a s) =
        originalPartitionCut x d n S hn D7 F R a s := by
  apply native_guard_absorbs
  intro y hy
  exact ((guard_one_nhds x d n S hn D7 a).filter_mono
    (nhds_le_nhdsSet hy)).self_of_nhds

/-- The distribution is evaluated on the unchanged original native test
carrier. In particular this does not replace a negative physical dual by
an L2 or high-order Riesz representative. -/
theorem original_partition_distribution {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core D7.native F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core D7.native F R) :
    ∑ a, T (originalPartitionCut x d n S hn D7 F R a
      (originalPartitionCut x d n S hn D7 F R a s)) = T s := by
  rw [← map_sum, original_partition_reconstruction x d n S hn D7 F R s]

section GenuineTarget
variable (V : D7.native.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData D7.native V)
  (Ra : NativeAlternatingTensorData D7.native V B 2)
  (H : NativeHodgeTwoData D7.native V)
  (R0 : NativeOrderedTensorData D7.native V B 0)

def originalTargetPartitionCut (a : index x d n S hn D7) :
    ActualNativeCores.Target D7.native V B Ra H R0 →ₗ[ℝ]
      ActualNativeCores.Target D7.native V B Ra H R0 :=
  nativeTargetScalar D7.native V B Ra H R0 (scalar x d n S hn D7 a)
    (native_scalar_smooth x d n S hn D7 a)

theorem original_target_partition_reconstruction
    (s : ActualNativeCores.Target D7.native V B Ra H R0) :
    ∑ a, originalTargetPartitionCut x d n S hn D7 V B Ra H R0 a
      (originalTargetPartitionCut x d n S hn D7 V B Ra H R0 a s) = s :=
  native_target_partition_reconstruction D7.native V B Ra H R0
    (scalar x d n S hn D7) (native_scalar_smooth x d n S hn D7)
    s univ (fun _ _ _ h => False.elim (h (mem_univ _)))
    (fun y _ => square_sum x d n S hn D7 y)

theorem original_target_partition_distribution {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : ActualNativeCores.Target D7.native V B Ra H R0 →ₗ[ℝ] G)
    (s : ActualNativeCores.Target D7.native V B Ra H R0) :
    ∑ a, T (originalTargetPartitionCut x d n S hn D7 V B Ra H R0 a
      (originalTargetPartitionCut x d n S hn D7 V B Ra H R0 a s)) = T s := by
  rw [← map_sum, original_target_partition_reconstruction x d n S hn D7 V B Ra H R0 s]
end GenuineTarget

variable (K : Set (ActualTwoCapAttachment x d S.completion)) (hK : IsCompact K)

def originalPartitionClosures := closures D7.native K hK

theorem original_partition_finite_jet_sum (m : ℕ) :
    let P := originalPartitionClosures x d n S hn D7 K hK
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : P.labels, ∀ k ≤ m,
      ∀ z ∈ closedBall (P.center j) (P.radius j),
        (∑ a, (‖iteratedFDeriv ℝ k
          (scalar x d n S hn D7 a ∘ D7.native.projection (P.chart j)) z‖ +
          ‖iteratedFDeriv ℝ k
          (guard x d n S hn D7 a ∘ D7.native.projection (P.chart j)) z‖)) ≤ C :=
  finite_partition_jet_sum D7.native (scalar x d n S hn D7) (guard x d n S hn D7)
    (native_scalar_smooth x d n S hn D7) (native_guard_smooth x d n S hn D7)
    (originalPartitionClosures x d n S hn D7 K hK) m

theorem original_partition_enlarged_overlap (y : ActualTwoCapAttachment x d S.completion) :
    (Finset.univ.filter (fun a => y ∈ tsupport (guard x d n S hn D7 a))).card ≤
      Fintype.card (index x d n S hn D7) :=
  finite_partition_enlarged_overlap (guard x d n S hn D7) y

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
end

/-! Consolidated from P053E28ProductEstimates. -/
/-! Full mixed derivative sums for the original fixed translated product
profiles, including their enlarged guards. The finite spatial profiles are
the actual compact native partition just constructed, not new scalar data. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 600000
open Set Function
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open GG39bFixedGrid P038.Cutoffs GG39bNativeLocallyFinite
universe u v
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type v} [Fintype ι] (f : ι → E → ℝ)
  (hc : ∀ a, HasCompactSupport (f a)) (hs : ∀ a, ContDiff ℝ ∞ (f a))

include hc hs in
theorem full_product_cutoff_derivative_sum (m k : ℕ) (hk : k ≤ m) (q : E × ℝ) :
    (∑ a, ∑ n ∈ gridSupportIndices q.2,
      ‖iteratedFDeriv ℝ k (chartTranslated (f a) (n : ℝ)) q‖) ≤
        (Fintype.card ι : ℝ) * (3 * chartDerivativeBound f m) := by
  calc
    _ ≤ ∑ _a : ι, (3 * chartDerivativeBound f m) := Finset.sum_le_sum (fun a _ =>
      finite_overlap_sum_bound (gridSupportIndices q.2) _ 3 (chartDerivativeBound f m)
        (chartDerivativeBound_positive f m).le (gridSupportIndices_card q.2)
        (fun n _ => chartTranslated_derivative_bound f hc hs m k hk a (n : ℝ) q))
    _ = _ := by simp

include hc hs in
theorem full_product_guard_derivative_sum (m k : ℕ) (hk : k ≤ m) (q : E × ℝ) :
    (∑ a, ∑ n ∈ enlargedGridIndices q.2,
      ‖iteratedFDeriv ℝ k (GG39bGuardEstimates.translated (f a) (n : ℝ)) q‖) ≤
        (Fintype.card ι : ℝ) * (7 * GG39bGuardEstimates.derivativeBound f m) := by
  calc
    _ ≤ ∑ _a : ι, (7 * GG39bGuardEstimates.derivativeBound f m) := Finset.sum_le_sum (fun a _ =>
      finite_overlap_sum_bound (enlargedGridIndices q.2) _ 7 (GG39bGuardEstimates.derivativeBound f m)
        (GG39bGuardEstimates.derivativeBound_positive f m).le (enlargedGridIndices_card q.2)
        (fun n _ => GG39bGuardEstimates.translated_bound f hc hs m k hk a (n : ℝ) q))
    _ = _ := by simp

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (K : Set M) (hK : IsCompact K) (hLift : NativeLiftComplete A)

def actual_product_cutoff_jet_sum (m k : ℕ) (hk : k ≤ m) (q : A.Model × ℝ) :=
  full_product_cutoff_derivative_sum (compactAtlasNativeChi A K hK)
    (compactAtlasNativeChi_compact A K hK) (compactAtlasNativeChi_smooth A K hK hLift)
    m k hk q

def actual_product_guard_jet_sum (m k : ℕ) (hk : k ≤ m) (q : A.Model × ℝ) :=
  full_product_guard_derivative_sum (fun a => (compactAtlasCutoffs A K hK a).outer.value)
    (fun a => (compactAtlasCutoffs A K hK a).outer.compact_carrier.of_isClosed_subset
      isClosed_closure (compactAtlasCutoffs A K hK a).outer.support_subset)
    (fun a => (compactAtlasCutoffs A K hK a).outer.smooth) m k hk q

/-- Pointwise square reconstruction on the actual product space; this is
the same finite native partition and the unchanged GG39b clock grid. -/
theorem actual_product_square_sum (q : M × ℝ) (hq : q.1 ∈ K) :
    ∑ a, ∑ n ∈ activeGrid q.2,
      (compactAtlasChi A K hK a q.1 * GG39bFixedGrid.translated (n : ℝ) q.2)^2 = 1 := by
  simp only [mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [grid_square_sum]
  simpa using compactAtlasChi_square_sum A K hK q.1 hq

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
end

noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28Refinement
open Set Function Filter _root_.Topology
open scoped Topology ContDiff Manifold BigOperators
open GG39bSquareCover GG39bNativeClosure

section Finite
variable {E H M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [Fintype ι] [Fintype κ]
  {U : ι → Set M} {W : κ → Set M}
  (p : Data I M ι univ U) (q : Data I M κ univ W)

/-- Each unchanged original square weight is split by the fixed native
chart square partition. This is an exact identity for that same weight. -/
theorem original_square (j : κ) (x : M) :
    ∑ i, (p.scalar i x * q.scalar j x)^2 = q.scalar j x ^ 2 := by
  simp only [mul_pow]
  rw [← Finset.sum_mul,p.square_sum x (mem_univ x),one_mul]

/-- Only the original finite native scalar and original invariant scalar
are multiplied; the larger guard is the product of their original guards. -/
def data : Data I M (ι × κ) univ (fun ij => U ij.1) where
  scalar ij x := p.scalar ij.1 x * q.scalar ij.2 x
  smooth ij := (p.smooth ij.1).mul (q.smooth ij.2)
  nonnegative ij x := mul_nonneg (p.nonnegative ij.1 x) (q.nonnegative ij.2 x)
  support_subordinate ij := tsupport_mul_subset_left.trans (p.support_subordinate ij.1)
  square_sum x hx := by
    rw [Fintype.sum_prod_type]
    simp only [mul_pow]
    simp_rw [← Finset.mul_sum,q.square_sum x hx,mul_one]
    exact p.square_sum x hx
  guard ij x := p.guard ij.1 x * q.guard ij.2 x
  guard_smooth ij := (p.guard_smooth ij.1).mul (q.guard_smooth ij.2)
  guard_nonnegative ij x := mul_nonneg (p.guard_nonnegative ij.1 x) (q.guard_nonnegative ij.2 x)
  guard_le_one ij x := by
    have hp0 := p.guard_nonnegative ij.1 x
    have hp1 := p.guard_le_one ij.1 x
    have hq0 := q.guard_nonnegative ij.2 x
    have hq1 := q.guard_le_one ij.2 x
    nlinarith
  guard_one ij x hx := by
    rw [p.guard_one ij.1 x (tsupport_mul_subset_left hx),
      q.guard_one ij.2 x (tsupport_mul_subset_right hx),one_mul]
  guard_one_nhds ij := by
    have hp := (p.guard_one_nhds ij.1).filter_mono
      (nhdsSet_mono (tsupport_mul_subset_left (f := p.scalar ij.1) (g := q.scalar ij.2)))
    have hq := (q.guard_one_nhds ij.2).filter_mono
      (nhdsSet_mono (tsupport_mul_subset_right (f := p.scalar ij.1) (g := q.scalar ij.2)))
    filter_upwards [hp,hq] with x hx hy
    rw [hx,hy,one_mul]
  guard_support ij := tsupport_mul_subset_left.trans (p.guard_support ij.1)

theorem data_scalar_le_one (ij : ι × κ) (x : M) : (data p q).scalar ij x ≤ 1 := by
  have hsum := (data p q).square_sum x (mem_univ x)
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun jk : ι × κ => (data p q).scalar jk x ^ 2)
    (fun jk _ => sq_nonneg _) (Finset.mem_univ ij)
  rw [hsum] at hle
  nlinarith [(data p q).nonnegative ij x]

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

theorem original_weight_smul (j : κ) (x : M) (v : V) :
    ∑ i, (p.scalar i x * q.scalar j x) • ((p.scalar i x * q.scalar j x) • v) =
      q.scalar j x • (q.scalar j x • v) := by
  simp only [smul_smul,← pow_two]
  rw [← Finset.sum_smul,original_square]
end Finite

section Coordinate
variable {E F H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {I : ModelWithCorners ℝ E H} [Fintype ι]
  (e : ι → OpenPartialHomeomorph M F)
  (p : Data I M ι univ (fun i => (e i).source))

theorem coordinate_guard_one_nhds (i : ι) :
    ∀ᶠ z in 𝓝ˢ (tsupport (coordinate (e i) (p.scalar i))),
      coordinate (e i) (p.guard i) z = 1 := by
  rw [eventually_nhdsSet_iff_forall]
  intro z hz
  obtain ⟨x,hx,hxz⟩ := coordinate_tsupport (e i) (p.scalar i)
    (HasCompactSupport.of_compactSpace _) (p.support_subordinate i) hz
  have hxU := p.support_subordinate i hx
  have hzT : z ∈ (e i).target := hxz ▸ (e i).map_source hxU
  have hη : ∀ᶠ y in 𝓝 ((e i).symm z), p.guard i y = 1 := by
    have hi : (e i).symm z ∈ tsupport (p.scalar i) := by
      rw [← hxz,(e i).left_inv hxU]
      exact hx
    exact (p.guard_one_nhds i).filter_mono (nhds_le_nhdsSet hi)
  have he := (e i).symm.continuousOn.continuousAt ((e i).open_target.mem_nhds hzT)
  filter_upwards [he.eventually hη,(e i).open_target.mem_nhds hzT] with y hy ht
  simp only [coordinate,if_pos ht,hy]

theorem coordinate_support_domain (i : ι) :
    tsupport (coordinate (e i) (p.scalar i)) ⊆ (e i).target := by
  rintro z hz
  obtain ⟨x,hx,rfl⟩ := coordinate_tsupport (e i) (p.scalar i)
    (HasCompactSupport.of_compactSpace _) (p.support_subordinate i) hz
  exact (e i).map_source (p.support_subordinate i hx)

theorem coordinate_guard_support_domain (i : ι) :
    tsupport (coordinate (e i) (p.guard i)) ⊆ (e i).target := by
  rintro z hz
  obtain ⟨x,hx,rfl⟩ := coordinate_tsupport (e i) (p.guard i)
    (HasCompactSupport.of_compactSpace _) (p.guard_support i) hz
  exact (e i).map_source (p.guard_support i hx)
end Coordinate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28Refinement
end

noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28Refinement
open Set Function Filter _root_.Topology
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG41Product GG39bFixedGrid

/-- The literal finite native chart refinement of the unchanged original
invariant boundary partition; its indices keep both original chart labels. -/
def incomingData (n : ℕ) (hn : 0 < n) :=
  data GG39bActualBoundary.incomingCover (GG39bInvariantBoundary.incomingCover n hn)

theorem incoming_original_square (n : ℕ) (hn : 0 < n) (j : IncomingChartIndex)
    (k : ℤ) (p : IncomingCylinder) :
    ∑ i : IncomingChartIndex,
      ((incomingData n hn).scalar (i,j) p.1 * translated (k : ℝ) p.2)^2 =
      GG39bInvariantBoundary.incomingScalar n hn j k p ^ 2 := by
  change (∑ i : IncomingChartIndex,
    ((GG39bActualBoundary.incomingCover.scalar i p.1 *
      (GG39bInvariantBoundary.incomingCover n hn).scalar j p.1) * translated (k : ℝ) p.2)^2) = _
  simp only [mul_pow]
  rw [← Finset.sum_mul,← Finset.sum_mul,
    GG39bActualBoundary.incomingCover.square_sum p.1 (mem_univ _),one_mul]
  exact (mul_pow _ _ 2).symm

theorem incoming_original_guard (n : ℕ) (hn : 0 < n)
    (ij : IncomingChartIndex × IncomingChartIndex) (k : ℤ) (p : IncomingCylinder) :
    (incomingData n hn).guard ij p.1 * translatedGuard (k : ℝ) p.2 =
      GG39bActualBoundary.incomingCover.guard ij.1 p.1 *
        GG39bInvariantBoundary.incomingGuard n hn ij.2 k p := by
  change (_ * _) * _ = _ * (_ * _)
  exact mul_assoc _ _ _

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def outgoingData :=
  data (GG39bActualBoundary.outgoingCover x d n hn) (GG39bInvariantBoundary.outgoingCover x d n hn)

theorem outgoing_original_square (j : OutgoingChartIndex x d n hn)
    (k : ℤ) (p : OutgoingCylinder x d n) :
    ∑ i : OutgoingChartIndex x d n hn,
      ((outgoingData x d n hn).scalar (i,j) p.1 * translated (k : ℝ) p.2)^2 =
      GG39bInvariantBoundary.outgoingScalar x d n hn j k p ^ 2 := by
  change (∑ i : OutgoingChartIndex x d n hn,
    (((GG39bActualBoundary.outgoingCover x d n hn).scalar i p.1 *
      (GG39bInvariantBoundary.outgoingCover x d n hn).scalar j p.1) * translated (k : ℝ) p.2)^2) = _
  simp only [mul_pow]
  rw [← Finset.sum_mul,← Finset.sum_mul,
    (GG39bActualBoundary.outgoingCover x d n hn).square_sum p.1 (mem_univ _),one_mul]
  exact (mul_pow _ _ 2).symm

theorem outgoing_original_guard
    (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn)
    (k : ℤ) (p : OutgoingCylinder x d n) :
    (outgoingData x d n hn).guard ij p.1 * translatedGuard (k : ℝ) p.2 =
      (GG39bActualBoundary.outgoingCover x d n hn).guard ij.1 p.1 *
        GG39bInvariantBoundary.outgoingGuard x d n hn ij.2 k p := by
  change (_ * _) * _ = _ * (_ * _)
  exact mul_assoc _ _ _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28Refinement
end

import P053E28CoarseCutoff
import P053E28CoverNormalization
import P053E28PartitionEstimates
import P053E28NativeReconstruction
import CutoffCoefficientExtension
import BoundaryStageInstances

/-! Consolidated from P053E28CompactAtlas. -/
/-! A finite square partition on the literal original compact native
atlas. The compact cover, invariant inner bumps, and enlarged guards are
constructed, and all overlaps are handled by the original complete lifts. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 700000
open Set Function Metric Filter
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open P038.Cutoffs GG39bNativeLocallyFinite
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (K : Set M) (hK : IsCompact K)

abbrev CompactAtlasIndex := (closures A K hK).labels

def compactAtlasCutoffs (a : CompactAtlasIndex A K hK) :=
  nestedCutoffs A ((closures A K hK).chart a)
    (closedBall ((closures A K hK).center a) ((closures A K hK).radius a))
    (isCompact_closedBall _ _) ((closures A K hK).inside a)

def compactAtlasRho (a : CompactAtlasIndex A K hK) : M → ℝ :=
  coarseCutoff (compactAtlasCutoffs A K hK a).inner
def compactAtlasChi (a : CompactAtlasIndex A K hK) : M → ℝ :=
  coverNormalize (compactAtlasRho A K hK) a
def compactAtlasEta (a : CompactAtlasIndex A K hK) : M → ℝ :=
  coarseCutoff (compactAtlasCutoffs A K hK a).outer

theorem compactAtlasRho_cover (q : M) (hq : q ∈ K) :
    1 ≤ ∑ a, compactAtlasRho A K hK a q := by
  obtain ⟨a,z,hz,hzq⟩ := mem_iUnion.mp ((closures A K hK).covers hq)
  have hval : compactAtlasRho A K hK a q = 1 := by
    apply coarseCutoff_one
    exact ⟨z,ball_subset_closedBall hz,hzq⟩
  rw [← hval]
  exact Finset.single_le_sum (fun j _ => (coarseCutoff_range
    (compactAtlasCutoffs A K hK j).inner q).1) (Finset.mem_univ a)

theorem compactAtlasChi_square_sum (q : M) (hq : q ∈ K) :
    ∑ a, compactAtlasChi A K hK a q ^ 2 = 1 :=
  coverNormalize_square_sum _ q (compactAtlasRho_cover A K hK q hq)

theorem compactAtlasChi_support (a : CompactAtlasIndex A K hK) :
    tsupport (compactAtlasChi A K hK a) ⊆
      A.projection ((closures A K hK).chart a) '' (compactAtlasCutoffs A K hK a).inner.carrier :=
  (coverNormalize_tsupport _ a).trans (coarseCutoff_support _)

theorem compactAtlasEta_support (a : CompactAtlasIndex A K hK) :
    tsupport (compactAtlasEta A K hK a) ⊆
      A.projection ((closures A K hK).chart a) '' (compactAtlasCutoffs A K hK a).outer.carrier :=
  coarseCutoff_support _

theorem compactAtlasEta_one (a : CompactAtlasIndex A K hK)
    (q : M) (hq : q ∈ tsupport (compactAtlasChi A K hK a)) :
    compactAtlasEta A K hK a q = 1 :=
  coarse_nested_guard_one (compactAtlasCutoffs A K hK a) q
    (coverNormalize_tsupport _ a hq)

theorem compactAtlasEta_one_nhds (a : CompactAtlasIndex A K hK) :
    ∀ᶠ q in 𝓝ˢ (tsupport (compactAtlasChi A K hK a)), compactAtlasEta A K hK a q = 1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro q hq
  exact (coarse_nested_guard_one_nhds (compactAtlasCutoffs A K hK a)).filter_mono
    (nhds_le_nhdsSet (coverNormalize_tsupport _ a hq))

variable (hLift : NativeLiftComplete A)

include hLift in
theorem compactAtlasRho_smooth (a : CompactAtlasIndex A K hK) (j : A.Chart) :
    ContDiffOn ℝ ∞ (compactAtlasRho A K hK a ∘ A.projection j) (A.domain j) :=
  coarseCutoff_native_smooth hLift _ j

include hLift in
theorem compactAtlasChi_smooth (a : CompactAtlasIndex A K hK) (j : A.Chart) :
    ContDiffOn ℝ ∞ (compactAtlasChi A K hK a ∘ A.projection j) (A.domain j) :=
  coverNormalize_smooth (fun b => compactAtlasRho A K hK b ∘ A.projection j)
    (fun b => compactAtlasRho_smooth A K hK hLift b j) a

include hLift in
theorem compactAtlasEta_smooth (a : CompactAtlasIndex A K hK) (j : A.Chart) :
    ContDiffOn ℝ ∞ (compactAtlasEta A K hK a ∘ A.projection j) (A.domain j) :=
  coarseCutoff_native_smooth hLift _ j

include hLift in
theorem compactAtlas_finite_jet_sum (m : ℕ) :
    let P := closures A K hK
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : P.labels, ∀ k ≤ m,
      ∀ z ∈ closedBall (P.center j) (P.radius j),
        (∑ a, (‖iteratedFDeriv ℝ k
          (compactAtlasChi A K hK a ∘ A.projection (P.chart j)) z‖ +
          ‖iteratedFDeriv ℝ k
          (compactAtlasEta A K hK a ∘ A.projection (P.chart j)) z‖)) ≤ C :=
  finite_partition_jet_sum A (compactAtlasChi A K hK) (compactAtlasEta A K hK)
    (compactAtlasChi_smooth A K hK hLift) (compactAtlasEta_smooth A K hK hLift)
    (closures A K hK) m

theorem compactAtlas_enlarged_overlap (q : M) :
    (Finset.univ.filter (fun a => q ∈
      A.projection ((closures A K hK).chart a) '' (compactAtlasCutoffs A K hK a).outer.carrier)).card ≤
      Fintype.card (CompactAtlasIndex A K hK) :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

variable (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F)

def compactAtlasCut (a : CompactAtlasIndex A K hK) :
    NativeCompactCore.Core A F R →ₗ[ℝ] NativeCompactCore.Core A F R :=
  nativeScalar A F R (compactAtlasChi A K hK a) (compactAtlasChi_smooth A K hK hLift a)

theorem compactAtlas_reconstruction (s : NativeCompactCore.Core A F R)
    (hs : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K → s.val i z = 0) :
    ∑ a, compactAtlasCut A K hK hLift F R a (compactAtlasCut A K hK hLift F R a s) = s :=
  native_partition_reconstruction A F R (compactAtlasChi A K hK)
    (compactAtlasChi_smooth A K hK hLift) s K hs (compactAtlasChi_square_sum A K hK)

theorem compactAtlas_distribution {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core A F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core A F R)
    (hs : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K → s.val i z = 0) :
    ∑ a, T (compactAtlasCut A K hK hLift F R a
      (compactAtlasCut A K hK hLift F R a s)) = T s := by
  rw [← map_sum, compactAtlas_reconstruction A K hK hLift F R s hs]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
end

/-! Consolidated from P053E28CompactProfiles. -/
/-! The actual normalized compact partition has globally smooth compact
profiles in its selected original native charts. The zero extension uses
the original inner carrier and keeps the same enlarged outer guard. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 600000
open Set Function Metric
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open P038.Cutoffs GG39bNativeLocallyFinite
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (K : Set M) (hK : IsCompact K)

def compactAtlasNativeChi (a : CompactAtlasIndex A K hK) : A.Model → ℝ :=
  coefficientExtension (A.domain ((closures A K hK).chart a))
    (compactAtlasCutoffs A K hK a).inner.value
    (fun z => (Real.sqrt (coverDenominator (compactAtlasRho A K hK)
      (A.projection ((closures A K hK).chart a) z)))⁻¹)

theorem compactAtlasNativeChi_readback (a : CompactAtlasIndex A K hK)
    (z : A.Model) (hz : z ∈ A.domain ((closures A K hK).chart a)) :
    compactAtlasNativeChi A K hK a z =
      compactAtlasChi A K hK a (A.projection ((closures A K hK).chart a) z) := by
  unfold compactAtlasNativeChi
  rw [coefficientExtension_on _ _ z hz]
  change (compactAtlasCutoffs A K hK a).inner.value z *
    (Real.sqrt (coverDenominator (compactAtlasRho A K hK)
      (A.projection ((closures A K hK).chart a) z)))⁻¹ =
    compactAtlasRho A K hK a (A.projection ((closures A K hK).chart a) z) /
      Real.sqrt (coverDenominator (compactAtlasRho A K hK)
        (A.projection ((closures A K hK).chart a) z))
  rw [show compactAtlasRho A K hK a (A.projection ((closures A K hK).chart a) z) =
      (compactAtlasCutoffs A K hK a).inner.value z from coarseCutoff_on _ z hz]
  rfl

theorem compactAtlasNativeChi_support (a : CompactAtlasIndex A K hK) :
    tsupport (compactAtlasNativeChi A K hK a) ⊆ (compactAtlasCutoffs A K hK a).inner.carrier :=
  coefficientExtension_support (compactAtlasCutoffs A K hK a).inner.compact_carrier
    _ (compactAtlasCutoffs A K hK a).inner.support_subset _

theorem compactAtlasNativeChi_compact (a : CompactAtlasIndex A K hK) :
    HasCompactSupport (compactAtlasNativeChi A K hK a) :=
  (compactAtlasCutoffs A K hK a).inner.compact_carrier.of_isClosed_subset
    isClosed_closure (compactAtlasNativeChi_support A K hK a)

variable (hLift : NativeLiftComplete A)

include hLift in
theorem compactAtlasNativeChi_smooth (a : CompactAtlasIndex A K hK) :
    ContDiff ℝ ∞ (compactAtlasNativeChi A K hK a) := by
  apply coefficientExtension_smooth
    (A.domain_open ((closures A K hK).chart a))
    (compactAtlasCutoffs A K hK a).inner.compact_carrier
    (compactAtlasCutoffs A K hK a).inner.carrier_subset
    _ (compactAtlasCutoffs A K hK a).inner.smooth
    (compactAtlasCutoffs A K hK a).inner.support_subset
  have hd := coverDenominator_smooth
    (fun b z => compactAtlasRho A K hK b (A.projection ((closures A K hK).chart a) z))
    (fun b => compactAtlasRho_smooth A K hK hLift b ((closures A K hK).chart a))
  exact (hd.sqrt (fun z _ => (coverDenominator_pos (compactAtlasRho A K hK)
    (A.projection ((closures A K hK).chart a) z)).ne')).inv
    (fun z _ => (Real.sqrt_pos.mpr (coverDenominator_pos (compactAtlasRho A K hK)
      (A.projection ((closures A K hK).chart a) z))).ne')

theorem compactAtlasNativeChi_deck (a : CompactAtlasIndex A K hK)
    (g : ZMod (A.order ((closures A K hK).chart a)))
    (z : A.Model) (hz : z ∈ A.domain ((closures A K hK).chart a)) :
    compactAtlasNativeChi A K hK a (A.deck ((closures A K hK).chart a) g z) =
      compactAtlasNativeChi A K hK a z := by
  rw [compactAtlasNativeChi_readback A K hK a _ (A.deck_mem _ g z hz),
    compactAtlasNativeChi_readback A K hK a z hz,A.deck_projection _ g z hz]

theorem compactAtlasNativeGuard_one (a : CompactAtlasIndex A K hK)
    (z : A.Model) (hz : z ∈ tsupport (compactAtlasNativeChi A K hK a)) :
    (compactAtlasCutoffs A K hK a).outer.value z = 1 :=
  (compactAtlasCutoffs A K hK a).outer.one z
    ((compactAtlasCutoffs A K hK a).outer.contains
      ((compactAtlasCutoffs A K hK a).middle.plateau_subset
        ((compactAtlasCutoffs A K hK a).middle.contains
          (compactAtlasNativeChi_support A K hK a hz))))

include hLift in
theorem compactAtlasNativeChi_finite_jets (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : A.Model,
      (∑ a, ‖iteratedFDeriv ℝ j (compactAtlasNativeChi A K hK a) z‖) ≤ C := by
  choose B hB hBound using fun a =>
    (compactAtlasNativeChi_compact A K hK a).exists_bound_iteratedFDeriv
      (compactAtlasNativeChi_smooth A K hK hLift a) m
  refine ⟨∑ a, B a, Finset.sum_nonneg (fun a _ => hB a), ?_⟩
  intro j hj z
  exact Finset.sum_le_sum (fun a _ => hBound a j hj z)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
end

/-! Consolidated from P053E28PartitionCutoffs. -/
/-! The actual normalized partition members are the inner cutoffs consumed
by E26/E27. Their carriers and both enlarged guards are the original
constructed compact-atlas carriers and guards. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 700000
open Set Function Metric
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open P038.Cutoffs GG39bNativeLocallyFinite
universe u v

theorem coverNormalize_range {ι : Type*} [Fintype ι] {X : Type*}
    (rho : ι → X → ℝ) (a : ι) (x : X) (h : 0 ≤ rho a x) :
    0 ≤ coverNormalize rho a x ∧ coverNormalize rho a x ≤ 1 := by
  have hd := coverDenominator_pos rho x
  have hs := Real.sqrt_pos.mpr hd
  have hsq : rho a x ^ 2 ≤ coverDenominator rho x :=
    (Finset.single_le_sum (fun b _ => sq_nonneg (rho b x)) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have hr : rho a x ≤ Real.sqrt (coverDenominator rho x) := by
    have hsqroot := Real.sq_sqrt hd.le
    nlinarith
  exact ⟨div_nonneg h hs.le,(div_le_one hs).mpr hr⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (K : Set M) (hK : IsCompact K)

theorem compactAtlasChi_range (a : CompactAtlasIndex A K hK) (q : M) :
    0 ≤ compactAtlasChi A K hK a q ∧ compactAtlasChi A K hK a q ≤ 1 :=
  coverNormalize_range _ _ _ (coarseCutoff_range (compactAtlasCutoffs A K hK a).inner q).1

theorem compactAtlasNativeChi_range (a : CompactAtlasIndex A K hK) (z : A.Model) :
    0 ≤ compactAtlasNativeChi A K hK a z ∧ compactAtlasNativeChi A K hK a z ≤ 1 := by
  by_cases hz : z ∈ A.domain ((closures A K hK).chart a)
  · rw [compactAtlasNativeChi_readback A K hK a z hz]
    exact compactAtlasChi_range A K hK a _
  · have he : compactAtlasNativeChi A K hK a z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz
        ((compactAtlasCutoffs A K hK a).inner.carrier_subset
          (compactAtlasNativeChi_support A K hK a h)))
    rw [he]
    norm_num

variable (hLift : NativeLiftComplete A)

/-- A partition member has no required unit plateau of its own. Taking
the explicitly empty plateau records precisely that fact; its actual
profile, full carrier, and genuine nested middle/outer plateaux are retained. -/
def compactAtlasPartitionCutoff (a : CompactAtlasIndex A K hK) :
    NativeCutoff A ((closures A K hK).chart a) (∅ : Set A.Model) where
  value := compactAtlasNativeChi A K hK a
  carrier := (compactAtlasCutoffs A K hK a).inner.carrier
  plateau := ∅
  compact_carrier := (compactAtlasCutoffs A K hK a).inner.compact_carrier
  carrier_subset := (compactAtlasCutoffs A K hK a).inner.carrier_subset
  open_plateau := isOpen_empty
  contains := subset_rfl
  plateau_subset := empty_subset _
  smooth := compactAtlasNativeChi_smooth A K hK hLift a
  support_subset := compactAtlasNativeChi_support A K hK a
  range := compactAtlasNativeChi_range A K hK a
  one := by intro z hz; exact False.elim hz
  invariant := compactAtlasNativeChi_deck A K hK a

def compactAtlasPartitionNested (a : CompactAtlasIndex A K hK) :
    NestedCutoffs A ((closures A K hK).chart a) (∅ : Set A.Model) where
  inner := compactAtlasPartitionCutoff A K hK hLift a
  middle := (compactAtlasCutoffs A K hK a).middle
  outer := (compactAtlasCutoffs A K hK a).outer

theorem compactAtlasPartition_inner_readback (a : CompactAtlasIndex A K hK)
    (z : A.Model) (hz : z ∈ A.domain ((closures A K hK).chart a)) :
    (compactAtlasPartitionNested A K hK hLift a).inner.value z =
      compactAtlasChi A K hK a (A.projection ((closures A K hK).chart a) z) :=
  compactAtlasNativeChi_readback A K hK a z hz

theorem compactAtlasPartition_same_middle (a : CompactAtlasIndex A K hK) :
    (compactAtlasPartitionNested A K hK hLift a).middle.value =
      (compactAtlasCutoffs A K hK a).middle.value := rfl

theorem compactAtlasPartition_same_outer (a : CompactAtlasIndex A K hK) :
    (compactAtlasPartitionNested A K hK hLift a).outer.value =
      (compactAtlasCutoffs A K hK a).outer.value := rfl

/-- Global readback retains every native axis fibre; it is not restricted
to the complement of the branch divisor. -/
theorem compactAtlasPartition_coarse (a : CompactAtlasIndex A K hK) :
    coarseCutoff (compactAtlasPartitionCutoff A K hK hLift a) = compactAtlasChi A K hK a := by
  funext q
  by_cases hq : q ∈ A.projection ((closures A K hK).chart a) ''
      (compactAtlasCutoffs A K hK a).inner.carrier
  · obtain ⟨z,hz,rfl⟩ := hq
    rw [coarseCutoff_on _ z ((compactAtlasCutoffs A K hK a).inner.carrier_subset hz)]
    exact compactAtlasNativeChi_readback A K hK a z
      ((compactAtlasCutoffs A K hK a).inner.carrier_subset hz)
  · rw [coarseCutoff_zero_outside (compactAtlasPartitionCutoff A K hK hLift a) q hq]
    symm
    exact image_eq_zero_of_notMem_tsupport (fun h => hq (compactAtlasChi_support A K hK a h))

theorem compactAtlasPartition_fixed_profile (a : CompactAtlasIndex A K hK) (r m : ℕ) :
    (compactAtlasPartitionNested A K hK hLift a).inner.FixedProfileUniform r m ∧
    (compactAtlasPartitionNested A K hK hLift a).middle.FixedProfileUniform r m ∧
    (compactAtlasPartitionNested A K hK hLift a).outer.FixedProfileUniform r m :=
  ⟨NativeCutoff.fixed_profile_uniform _ r m,NativeCutoff.fixed_profile_uniform _ r m,
    NativeCutoff.fixed_profile_uniform _ r m⟩

theorem compactAtlasPartition_all_finite_jets (m j : ℕ) (hj : j ≤ m)
    (shift : CompactAtlasIndex A K hK → A.Model) (z : A.Model) :
    (∑ a,
      (‖iteratedFDeriv ℝ j (fun y =>
        (compactAtlasPartitionNested A K hK hLift a).inner.value (y-shift a)) z‖ +
       ‖iteratedFDeriv ℝ j (fun y =>
        (compactAtlasPartitionNested A K hK hLift a).middle.value (y-shift a)) z‖ +
       ‖iteratedFDeriv ℝ j (fun y =>
        (compactAtlasPartitionNested A K hK hLift a).outer.value (y-shift a)) z‖)) ≤
      finiteCutoffJetBudget (fun a => (closures A K hK).chart a)
        (fun _ => (∅ : Set A.Model)) (compactAtlasPartitionNested A K hK hLift) m :=
  finite_nested_cutoff_jet_sum (fun a => (closures A K hK).chart a)
    (fun _ => (∅ : Set A.Model)) (compactAtlasPartitionNested A K hK hLift) m j hj shift z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
end

/-! Consolidated from P053E28BoundaryPartition. -/
/-! Finite native square partition on the actual Raw S boundary, on
both sides and through every axis fibre. The original boundary core is
definitionally I01's native compact core with its original transport. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open GG39bNativeLocallyFinite
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side

def boundaryLiftComplete : NativeLiftComplete (A) :=
  BoundaryActualAtlas.lift_complete S hS side

def boundaryPartitionCompact : IsCompact (Set.univ : Set S3) := isCompact_univ

abbrev BoundaryPartitionIndex :=
  CompactAtlasIndex (A) univ (boundaryPartitionCompact)

def boundaryPartitionChi : BoundaryPartitionIndex S hS side → S3 → ℝ :=
  compactAtlasChi (A) univ (boundaryPartitionCompact)
def boundaryPartitionEta : BoundaryPartitionIndex S hS side → S3 → ℝ :=
  compactAtlasEta (A) univ (boundaryPartitionCompact)

def boundaryPartitionNested (a : BoundaryPartitionIndex S hS side) :=
  compactAtlasPartitionNested (A) univ (boundaryPartitionCompact)
    (boundaryLiftComplete S hS side) a

theorem boundary_partition_inner_readback (a : BoundaryPartitionIndex S hS side)
    (z : (A).Model)
    (hz : z ∈ (A).domain ((closures (A) univ (boundaryPartitionCompact)).chart a)) :
    (boundaryPartitionNested S hS side a).inner.value z =
      boundaryPartitionChi S hS side a
        ((A).projection ((closures (A) univ (boundaryPartitionCompact)).chart a) z) :=
  compactAtlasPartition_inner_readback (A) univ (boundaryPartitionCompact)
    (boundaryLiftComplete S hS side) a z hz

theorem boundary_partition_square_sum (q : S3) :
    ∑ a, boundaryPartitionChi S hS side a q ^ 2 = 1 :=
  compactAtlasChi_square_sum (A) univ (boundaryPartitionCompact) q (mem_univ q)

theorem boundary_partition_native_smooth (a : BoundaryPartitionIndex S hS side) (i : (A).Chart) :
    ContDiffOn ℝ ∞ (boundaryPartitionChi S hS side a ∘ (A).projection i) ((A).domain i) :=
  compactAtlasChi_smooth (A) univ (boundaryPartitionCompact)
    (boundaryLiftComplete S hS side) a i

theorem boundary_partition_guard_native_smooth (a : BoundaryPartitionIndex S hS side) (i : (A).Chart) :
    ContDiffOn ℝ ∞ (boundaryPartitionEta S hS side a ∘ (A).projection i) ((A).domain i) :=
  compactAtlasEta_smooth (A) univ (boundaryPartitionCompact)
    (boundaryLiftComplete S hS side) a i

theorem boundary_partition_guard_one (a : BoundaryPartitionIndex S hS side)
    (q : S3) (hq : q ∈ tsupport (boundaryPartitionChi S hS side a)) :
    boundaryPartitionEta S hS side a q = 1 :=
  compactAtlasEta_one (A) univ (boundaryPartitionCompact) a q hq

local instance : AddCommGroup (BoundaryActualCore.Core S hS side) :=
  P038.BoundaryStageInstances.coreAddGroup S hS side
local instance : Module ℝ (BoundaryActualCore.Core S hS side) :=
  (BoundaryActualCore.Core S hS side).module

def boundaryPartitionCut (a : BoundaryPartitionIndex S hS side) :
    BoundaryActualCore.Core S hS side →ₗ[ℝ] BoundaryActualCore.Core S hS side :=
  nativeScalar (A) (fun _ => BoundaryActualTransport.Fiber) (T)
    (boundaryPartitionChi S hS side a) (boundary_partition_native_smooth S hS side a)

theorem boundary_partition_reconstruction (s : BoundaryActualCore.Core S hS side) :
    ∑ a, boundaryPartitionCut S hS side a (boundaryPartitionCut S hS side a s) = s :=
  native_partition_reconstruction (A) (fun _ => BoundaryActualTransport.Fiber) (T)
    (boundaryPartitionChi S hS side) (boundary_partition_native_smooth S hS side)
    s univ (fun _ _ _ h => False.elim (h (mem_univ _)))
    (fun q _ => boundary_partition_square_sum S hS side q)

theorem boundary_partition_distribution {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (L : BoundaryActualCore.Core S hS side →ₗ[ℝ] G)
    (s : BoundaryActualCore.Core S hS side) :
    ∑ a, L (boundaryPartitionCut S hS side a (boundaryPartitionCut S hS side a s)) = L s := by
  rw [← map_sum, boundary_partition_reconstruction S hS side s]

def boundary_partition_finite_jets (m : ℕ) :=
  compactAtlas_finite_jet_sum (A) univ (boundaryPartitionCompact)
    (boundaryLiftComplete S hS side) m

def boundary_partition_enlarged_overlap (q : S3) :=
  compactAtlas_enlarged_overlap (A) univ (boundaryPartitionCompact) q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
end

/-! Consolidated from P053E28OriginalCompact. -/
/-! The constructed finite compact atlas and partition cutoffs on the
literal original four-dimensional D7 atlas. No new atlas law or partition
estimate is assumed. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

def originalLiftComplete : NativeLiftComplete D7.native := D7.laws.lift_complete

variable (K : Set (ActualTwoCapAttachment x d S.completion)) (hK : IsCompact K)

abbrev OriginalCompactIndex := CompactAtlasIndex D7.native K hK

def originalCompactNested (a : OriginalCompactIndex x d n S hn D7 K hK) :=
  compactAtlasPartitionNested D7.native K hK (originalLiftComplete x d n S hn D7) a

def originalCompactChi (a : OriginalCompactIndex x d n S hn D7 K hK) :=
  compactAtlasChi D7.native K hK a

def originalCompactEta (a : OriginalCompactIndex x d n S hn D7 K hK) :=
  compactAtlasEta D7.native K hK a

theorem original_compact_square_sum (q : ActualTwoCapAttachment x d S.completion)
    (hq : q ∈ K) :
    ∑ a, originalCompactChi x d n S hn D7 K hK a q ^ 2 = 1 :=
  compactAtlasChi_square_sum D7.native K hK q hq

theorem original_compact_inner_readback (a : OriginalCompactIndex x d n S hn D7 K hK)
    (z : D7.native.Model) (hz : z ∈ D7.native.domain ((GG39bNativeLocallyFinite.closures D7.native K hK).chart a)) :
    (originalCompactNested x d n S hn D7 K hK a).inner.value z =
      originalCompactChi x d n S hn D7 K hK a
        (D7.native.projection ((GG39bNativeLocallyFinite.closures D7.native K hK).chart a) z) :=
  compactAtlasPartition_inner_readback D7.native K hK (originalLiftComplete x d n S hn D7) a z hz

theorem original_compact_native_smooth (a : OriginalCompactIndex x d n S hn D7 K hK)
    (j : D7.native.Chart) :
    ContDiffOn ℝ ∞ (originalCompactChi x d n S hn D7 K hK a ∘ D7.native.projection j)
      (D7.native.domain j) :=
  compactAtlasChi_smooth D7.native K hK (originalLiftComplete x d n S hn D7) a j

def original_compact_finite_jets (m : ℕ) :=
  compactAtlas_finite_jet_sum D7.native K hK (originalLiftComplete x d n S hn D7) m

def original_compact_enlarged_overlap (q : ActualTwoCapAttachment x d S.completion) :=
  compactAtlas_enlarged_overlap D7.native K hK q

def original_compact_fixed_profiles (a : OriginalCompactIndex x d n S hn D7 K hK) (r m : ℕ) :=
  compactAtlasPartition_fixed_profile D7.native K hK (originalLiftComplete x d n S hn D7) a r m

variable (F : D7.native.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport D7.native F)

def originalCompactCut (a : OriginalCompactIndex x d n S hn D7 K hK) :
    NativeCompactCore.Core D7.native F R →ₗ[ℝ] NativeCompactCore.Core D7.native F R :=
  compactAtlasCut D7.native K hK (originalLiftComplete x d n S hn D7) F R a

theorem original_compact_reconstruction (s : NativeCompactCore.Core D7.native F R)
    (hs : ∀ i z, z ∈ D7.native.domain i → D7.native.projection i z ∉ K → s.val i z = 0) :
    ∑ a, originalCompactCut x d n S hn D7 K hK F R a
      (originalCompactCut x d n S hn D7 K hK F R a s) = s :=
  compactAtlas_reconstruction D7.native K hK (originalLiftComplete x d n S hn D7) F R s hs

theorem original_compact_distribution {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core D7.native F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core D7.native F R)
    (hs : ∀ i z, z ∈ D7.native.domain i → D7.native.projection i z ∉ K → s.val i z = 0) :
    ∑ a, T (originalCompactCut x d n S hn D7 K hK F R a
      (originalCompactCut x d n S hn D7 K hK F R a s)) = T s :=
  compactAtlas_distribution D7.native K hK (originalLiftComplete x d n S hn D7) F R T s hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
end

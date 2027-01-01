import GG39bProductTailPartition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A genuine compact-core/countable-product-tail square partition. A finite
core cover is obtained from the actual proper height, then the finite smooth
partition is constructed from that cover. The tail is multiplied by the same
fixed finite-boundary/integer-translate partition. No partition conclusion is
assumed by the geometry constructor. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Set Function Topology Filter
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bCoreJoin
open GG39bSquareCover GG39bFixedGrid
variable {EM EY F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM HY : Type*} [TopologicalSpace HM] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EM HM} {J : ModelWithCorners ℝ EY HY}
  {M Y : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace Y] [ChartedSpace HY Y]
  {α : Type*}

/-- Exactly the selected finite native core chart domains, truncated by the
proper height, together with the actual open product-tail domain. -/
def openCover (C : α → OpenPartialHomeomorph M F) (H : M → ℝ) (r : ℝ)
    (tail : Set M) (s : Finset α) : Option s → Set M
  | none => tail
  | some i => (C i.val).source ∩ H ⁻¹' Iio (r+1)

variable [FiniteDimensional ℝ EM] [IsManifold I ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- A chosen finite core chart subcover and its actually constructed finite
square partition. The finite type depends on the compact core itself. -/
structure FiniteCoreData (C : α → OpenPartialHomeomorph M F)
    (H : M → ℝ) (r : ℝ) (tail : Set M) where
  indices : Finset α
  partition : Data I M (Option indices) univ (openCover C H r tail indices)

theorem exists_finiteCoreData (C : α → OpenPartialHomeomorph M F)
    (hC : ∀ x, ∃ i, x ∈ (C i).source) (H : M → ℝ) (hH : Continuous H)
    (hcompact : ∀ r, IsCompact (H ⁻¹' Iic r)) (r : ℝ)
    (tail : Set M) (htail : IsOpen tail) (hfar : H ⁻¹' Ioi r ⊆ tail) :
    Nonempty (FiniteCoreData (I := I) C H r tail) := by
  obtain ⟨s,hs⟩ := (hcompact r).elim_finite_subcover (fun i => (C i).source)
    (fun i => (C i).open_source) (fun x _ => mem_iUnion.mpr (hC x))
  have ho : ∀ i, IsOpen (openCover C H r tail s i) := by
    rintro (_ | i)
    · exact htail
    · exact (C i.val).open_source.inter (isOpen_Iio.preimage hH)
  have hc : univ ⊆ ⋃ i, openCover C H r tail s i := by
    intro x _
    by_cases hx : r < H x
    · exact mem_iUnion.mpr ⟨none,hfar hx⟩
    · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs (le_of_not_gt hx))
      refine mem_iUnion.mpr ⟨some ⟨i,hi⟩,hxi,?_⟩
      change H x < r+1
      linarith [le_of_not_gt hx]
  obtain ⟨p⟩ := exists_data (I := I) isClosed_univ (openCover C H r tail s) ho hc
  exact ⟨⟨s,p⟩⟩

def finiteCoreData (C : α → OpenPartialHomeomorph M F)
    (hC : ∀ x, ∃ i, x ∈ (C i).source) (H : M → ℝ) (hH : Continuous H)
    (hcompact : ∀ r, IsCompact (H ⁻¹' Iic r)) (r : ℝ)
    (tail : Set M) (htail : IsOpen tail) (hfar : H ⁻¹' Ioi r ⊆ tail) :
    FiniteCoreData (I := I) C H r tail :=
  Classical.choice (exists_finiteCoreData C hC H hH hcompact r tail htail hfar)

theorem core_compact {C : α → OpenPartialHomeomorph M F} {H : M → ℝ}
    {r : ℝ} {tail : Set M} (p : FiniteCoreData (I := I) C H r tail)
    (hcompact : ∀ r, IsCompact (H ⁻¹' Iic r)) (i : p.indices) :
    HasCompactSupport (p.partition.scalar (some i)) := by
  apply (hcompact (r+1)).of_isClosed_subset isClosed_closure
  intro x hx
  exact le_of_lt (show H x < r+1 from (p.partition.support_subordinate (some i) hx).2)

theorem core_guard_compact {C : α → OpenPartialHomeomorph M F} {H : M → ℝ}
    {r : ℝ} {tail : Set M} (p : FiniteCoreData (I := I) C H r tail)
    (hcompact : ∀ r, IsCompact (H ⁻¹' Iic r)) (i : p.indices) :
    HasCompactSupport (p.partition.guard (some i)) := by
  apply (hcompact (r+1)).of_isClosed_subset isClosed_closure
  intro x hx
  exact le_of_lt (show H x < r+1 from (p.partition.guard_support (some i) hx).2)

section Join
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {U : Option κ → Set M} {V : ι → Set Y}
  (p : Data I M (Option κ) univ U) (q : Data J Y ι univ V)
  (e : PartialDiffeomorph I (J.prod 𝓘(ℝ)) M (Y × ℝ) ∞)
  (hs : tsupport (p.scalar none) ⊆ e.source)
  (hg : tsupport (p.guard none) ⊆ e.source)

def tailScalar (i : ι) (k : ℤ) (x : M) : ℝ :=
  p.scalar none x * GG39bProductTail.scalar q i k (e x)
def tailGuard (i : ι) (k : ℤ) (x : M) : ℝ :=
  p.guard none x * GG39bProductTail.guard q i k (e x)

theorem mul_pullback_tsupport (a : M → ℝ) (hsub : tsupport a ⊆ e.source)
    (f : Y × ℝ → ℝ) :
    tsupport (fun x => a x * f (e x)) ⊆ tsupport a ∩ e ⁻¹' tsupport f := by
  intro x hx
  have ha : x ∈ tsupport a := tsupport_mul_subset_left hx
  refine ⟨ha,?_⟩
  by_contra hf
  have hz : f =ᶠ[𝓝 (e x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hf
  have he : ContinuousAt e x := e.toOpenPartialHomeomorph.continuousOn.continuousAt (e.open_source.mem_nhds (hsub ha))
  have hf' : (fun x => a x * f (e x)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hz.comp_tendsto he] with y hy
    change f (e y) = 0 at hy
    simp [hy]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hf') hx

include hs in
theorem tailScalar_tsupport (i : ι) (k : ℤ) :
    tsupport (tailScalar p q e i k) ⊆ tsupport (p.scalar none) ∩
      e ⁻¹' tsupport (GG39bProductTail.scalar q i k) :=
  mul_pullback_tsupport e _ hs _

include hg in
theorem tailGuard_tsupport (i : ι) (k : ℤ) :
    tsupport (tailGuard p q e i k) ⊆ tsupport (p.guard none) ∩
      e ⁻¹' tsupport (GG39bProductTail.guard q i k) :=
  mul_pullback_tsupport e _ hg _

include hs in
theorem tailScalar_smooth (i : ι) (k : ℤ) :
    ContMDiff I 𝓘(ℝ) ∞ (tailScalar p q e i k) := by
  apply contMDiff_of_tsupport
  intro x hx
  have he := hs ((tailScalar_tsupport p q e hs i k) hx).1
  exact (p.smooth none x).mul (((GG39bProductTail.scalar_smooth q i k) (e x)).comp x
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds he)))

include hg in
theorem tailGuard_smooth (i : ι) (k : ℤ) :
    ContMDiff I 𝓘(ℝ) ∞ (tailGuard p q e i k) := by
  apply contMDiff_of_tsupport
  intro x hx
  have he := hg ((tailGuard_tsupport p q e hg i k) hx).1
  exact (p.guard_smooth none x).mul (((GG39bProductTail.guard_smooth q i k) (e x)).comp x
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds he)))

include hs in
theorem tailGuard_one_nhdsSupport (i : ι) (k : ℤ) :
    ∀ᶠ x in 𝓝ˢ (tsupport (tailScalar p q e i k)), tailGuard p q e i k x = 1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨hpx,hqx⟩ := tailScalar_tsupport p q e hs i k hx
  change e x ∈ tsupport (GG39bProductTail.scalar q i k) at hqx
  have hp : ∀ᶠ y in 𝓝 x, p.guard none y=1 :=
    (p.guard_one_nhds none).filter_mono (nhds_le_nhdsSet hpx)
  have hq : ∀ᶠ y in 𝓝 (e x), GG39bProductTail.guard q i k y=1 :=
    (GG39bProductTail.guard_one_nhdsSupport q i k).filter_mono (nhds_le_nhdsSet hqx)
  have he : ContinuousAt e x := e.toOpenPartialHomeomorph.continuousOn.continuousAt
    (e.open_source.mem_nhds (hs hpx))
  filter_upwards [hp,Filter.Tendsto.eventually he hq] with y hy hyt
  simp [tailGuard,hy,hyt]

theorem joined_square_sum (x : M) :
    (∑ j : κ, p.scalar (some j) x ^ 2) +
      (∑ i, ∑ k ∈ activeGrid (e x).2, tailScalar p q e i k x ^ 2) = 1 := by
  have hq := GG39bProductTail.square_sum q (e x)
  have hp := p.square_sum x (mem_univ _)
  rw [Fintype.sum_option] at hp
  simp only [tailScalar,mul_pow]
  simp_rw [←Finset.mul_sum]
  rw [hq,mul_one]
  linarith

include hs in
theorem tail_locallyFinite : LocallyFinite
    (fun ik : ι × ℤ => tsupport (tailScalar p q e ik.1 ik.2)) := by
  intro x
  by_cases hx : x ∈ tsupport (p.scalar none)
  · obtain ⟨W,hW,hfin⟩ := GG39bProductTail.locallyFinite_supports q (e x)
    have he : ContinuousAt e x := e.toOpenPartialHomeomorph.continuousOn.continuousAt
      (e.open_source.mem_nhds (hs hx))
    refine ⟨e ⁻¹' W,he.preimage_mem_nhds hW,hfin.subset ?_⟩
    rintro ⟨i,k⟩ ⟨y,hy,hyW⟩
    exact ⟨e y,(tailScalar_tsupport p q e hs i k hy).2,hyW⟩
  · refine ⟨(tsupport (p.scalar none))ᶜ,isClosed_closure.isOpen_compl.mem_nhds hx,?_⟩
    apply Set.finite_empty.subset
    rintro ⟨i,k⟩ ⟨y,hy,hyn⟩
    exact False.elim (hyn ((tailScalar_tsupport p q e hs i k hy).1))

include hs in
theorem tail_overlap_bound (x : M) :
    {ik : ι × ℤ | x ∈ tsupport (tailScalar p q e ik.1 ik.2)}.ncard ≤
      Fintype.card ι * 3 := by
  apply le_trans (Set.ncard_le_ncard (fun ik hx =>
    (tailScalar_tsupport p q e hs ik.1 ik.2 hx).2)
      ((GG39bProductTail.locallyFinite_supports q).point_finite (e x)))
  exact GG39bProductTail.overlap_bound q (e x)
end Join
#print axioms exists_finiteCoreData
#print axioms joined_square_sum
#print axioms tailGuard_one_nhdsSupport
#print axioms tail_locallyFinite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bCoreJoin

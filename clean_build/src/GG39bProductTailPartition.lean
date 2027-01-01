import GG39bFiniteSquarePartition

/-! Genuine countable product-tail partitions with finite uniform overlap of
closed supports, local finiteness and nested smooth support guards. This
applies to the actual invariant native boundary data constructed separately. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bProductTail
open GG39bSquareCover GG39bFixedGrid
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {U : ι → Set M}
  (p : Data I M ι univ U)

def scalar (i : ι) (k : ℤ) (q : M × ℝ) : ℝ := p.scalar i q.1 * translated (k : ℝ) q.2
def guard (i : ι) (k : ℤ) (q : M × ℝ) : ℝ := p.guard i q.1 * translatedGuard (k : ℝ) q.2

theorem scalar_smooth (i : ι) (k : ℤ) :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (scalar p i k) :=
  ((p.smooth i).comp contMDiff_fst).mul ((translated_smooth (k : ℝ)).contMDiff.comp contMDiff_snd)

theorem guard_smooth (i : ι) (k : ℤ) :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (guard p i k) := by
  have ht : ContDiff ℝ ∞ (translatedGuard (k : ℝ)) :=
    GG39bFixedGrid.guard_smooth.comp (contDiff_id.sub contDiff_const)
  exact ((p.guard_smooth i).comp contMDiff_fst).mul (ht.contMDiff.comp contMDiff_snd)

theorem scalar_tsupport (i : ι) (k : ℤ) :
    tsupport (scalar p i k) ⊆ tsupport (p.scalar i) ×ˢ tsupport (translated (k : ℝ)) := by
  apply closure_minimal _ (isClosed_closure.prod isClosed_closure)
  intro q hq
  have h : p.scalar i q.1 * translated (k : ℝ) q.2 ≠ 0 := hq
  exact ⟨subset_closure (fun h0 => h (by simp [h0])),
    subset_closure (fun h0 => h (by simp [h0]))⟩

theorem guard_tsupport (i : ι) (k : ℤ) :
    tsupport (guard p i k) ⊆ tsupport (p.guard i) ×ˢ tsupport (translatedGuard (k : ℝ)) := by
  apply closure_minimal _ (isClosed_closure.prod isClosed_closure)
  intro q hq
  have h : p.guard i q.1 * translatedGuard (k : ℝ) q.2 ≠ 0 := hq
  exact ⟨subset_closure (fun h0 => h (by simp [h0])),
    subset_closure (fun h0 => h (by simp [h0]))⟩

theorem guard_one_nhdsSupport (i : ι) (k : ℤ) :
    ∀ᶠ q in 𝓝ˢ (tsupport (scalar p i k)), guard p i k q = 1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro q hq
  have hs := scalar_tsupport p i k hq
  have hb : ∀ᶠ y in 𝓝 q.1, p.guard i y=1 :=
    (p.guard_one_nhds i).filter_mono (nhds_le_nhdsSet hs.1)
  have ht : ∀ᶠ t in 𝓝 q.2, translatedGuard (k : ℝ) t=1 :=
    (translatedGuard_one_nhdsSupport (k : ℝ)).filter_mono (nhds_le_nhdsSet hs.2)
  have hb' := Filter.Tendsto.eventually (continuous_fst.continuousAt :
    ContinuousAt (Prod.fst : M × ℝ → M) q) hb
  have ht' := Filter.Tendsto.eventually (continuous_snd.continuousAt :
    ContinuousAt (Prod.snd : M × ℝ → ℝ) q) ht
  filter_upwards [hb',ht'] with y hy hyt
  simp [guard,hy,hyt]

theorem square_sum (q : M × ℝ) :
    ∑ i, ∑ k ∈ activeGrid q.2, scalar p i k q ^ 2 = 1 := by
  simp only [scalar,mul_pow]
  simp_rw [← Finset.mul_sum,grid_square_sum,mul_one]
  exact p.square_sum q.1 (mem_univ _)

theorem locallyFinite_supports : LocallyFinite (fun ik : ι × ℤ => tsupport (scalar p ik.1 ik.2)) := by
  intro q
  obtain ⟨N,hN,hfin⟩ := grid_locallyFinite q.2
  refine ⟨Prod.snd ⁻¹' N, continuous_snd.continuousAt.preimage_mem_nhds hN, ?_⟩
  apply ((Set.toFinite (univ : Set ι)).prod hfin).subset
  rintro ⟨i,k⟩ ⟨y,hy,hyN⟩
  exact ⟨mem_univ _,⟨y.2,(scalar_tsupport p i k hy).2,hyN⟩⟩

theorem overlap_bound (q : M × ℝ) :
    {ik : ι × ℤ | q ∈ tsupport (scalar p ik.1 ik.2)}.ncard ≤ Fintype.card ι * 3 := by
  have hs : {ik : ι × ℤ | q ∈ tsupport (scalar p ik.1 ik.2)} ⊆
      (univ : Set ι) ×ˢ {k : ℤ | q.2 ∈ tsupport (translated (k : ℝ))} := by
    rintro ⟨i,k⟩ h
    exact ⟨mem_univ _,(scalar_tsupport p i k h).2⟩
  have hf := (Set.toFinite (univ : Set ι)).prod (grid_locallyFinite.point_finite q.2)
  calc
    _ ≤ ((univ : Set ι) ×ˢ {k : ℤ | q.2 ∈ tsupport (translated (k : ℝ))}).ncard :=
      Set.ncard_le_ncard hs hf
    _ = Fintype.card ι * {k : ℤ | q.2 ∈ tsupport (translated (k : ℝ))}.ncard := by
      rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_left _ (grid_tsupport_overlap_bound q.2)

#print axioms guard_one_nhdsSupport
#print axioms square_sum
#print axioms locallyFinite_supports
#print axioms overlap_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bProductTail

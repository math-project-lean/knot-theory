import GG39bContinuousSquare
import GG39bGuardEstimates

/-! The fixed grid is evaluated on the genuine continuous end height. The
finite boundary family affects only the finite overlap factor. Each translated
piece has actual compact support whenever height sublevels are compact. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bHeightGrid
open GG39bFixedGrid
variable {M ι : Type*} [TopologicalSpace M] [Fintype ι]
  (H : M→ℝ) (hH : Continuous H) (f g : ι→M→ℝ)

def scalar (i : ι) (k : ℤ) (x : M) : ℝ := f i x*translated (k : ℝ) (H x)
def guard (i : ι) (k : ℤ) (x : M) : ℝ := g i x*translatedGuard (k : ℝ) (H x)

include hH in
theorem scalar_tsupport (i : ι) (k : ℤ) : tsupport (scalar H f i k)⊆tsupport (f i)∩H ⁻¹' tsupport (translated (k : ℝ)) := by
  intro x hx
  exact ⟨tsupport_mul_subset_left hx,
    tsupport_comp_subset_preimage _ hH (tsupport_mul_subset_right hx)⟩
include hH in
theorem guard_tsupport (i : ι) (k : ℤ) : tsupport (guard H g i k)⊆tsupport (g i)∩H ⁻¹' tsupport (translatedGuard (k : ℝ)) := by
  intro x hx
  exact ⟨tsupport_mul_subset_left hx,
    tsupport_comp_subset_preimage _ hH (tsupport_mul_subset_right hx)⟩
include hH in
theorem scalar_compact (hproper : ∀r : ℝ,IsCompact (H ⁻¹' Iic r)) (i : ι) (k : ℤ) :
    HasCompactSupport (scalar H f i k) :=
  (hproper (k+2)).of_isClosed_subset isClosed_closure (fun _ hx =>
    (translated_tsupport (k : ℝ) (scalar_tsupport H hH f i k hx).2).2)
include hH in
theorem guard_compact (hproper : ∀r : ℝ,IsCompact (H ⁻¹' Iic r)) (i : ι) (k : ℤ) :
    HasCompactSupport (guard H g i k) :=
  (hproper (k+4)).of_isClosed_subset isClosed_closure (fun _ hx =>
    (translatedGuard_tsupport (k : ℝ) (guard_tsupport H hH g i k hx).2).2)
include hH in
theorem scalar_continuous (hf : ∀i,Continuous (f i)) (i : ι) (k : ℤ) : Continuous (scalar H f i k) :=
  (hf i).mul ((translated_smooth (k : ℝ)).continuous.comp hH)
include hH in
theorem guard_continuous (hg : ∀i,Continuous (g i)) (i : ι) (k : ℤ) : Continuous (guard H g i k) :=
  (hg i).mul ((GG39bFixedGrid.guard_smooth.comp (contDiff_id.sub contDiff_const)).continuous.comp hH)

include hH in
theorem guard_one_nhds (hfg : ∀i,∀ᶠx in 𝓝ˢ (tsupport (f i)),g i x=1) (i : ι) (k : ℤ) :
    ∀ᶠx in 𝓝ˢ (tsupport (scalar H f i k)),guard H g i k x=1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨hfx,hkx⟩ := scalar_tsupport H hH f i k hx
  have hgf := (hfg i).filter_mono (nhds_le_nhdsSet hfx)
  change H x∈tsupport (translated (k : ℝ)) at hkx
  have hkg := (translatedGuard_one_nhdsSupport (k : ℝ)).filter_mono (nhds_le_nhdsSet hkx)
  filter_upwards [hgf,hH.continuousAt.eventually hkg] with y hy hk
  simp only [guard,hy,hk,mul_one]

theorem square_sum (x : M) : ∑i,∑k∈activeGrid (H x),scalar H f i k x^2=∑i,f i x^2 := by
  simp only [scalar,mul_pow]
  simp_rw [←Finset.mul_sum,grid_square_sum,mul_one]

include hH in
theorem locallyFinite_scalar : LocallyFinite (fun ik : ι×ℤ => tsupport (scalar H f ik.1 ik.2)) := by
  intro x
  obtain ⟨N,hN,hfin⟩ := grid_locallyFinite (H x)
  refine ⟨H ⁻¹' N,hH.continuousAt.preimage_mem_nhds hN,?_⟩
  apply ((Set.toFinite (univ : Set ι)).prod hfin).subset
  rintro ⟨i,k⟩ ⟨y,hy,hyN⟩
  exact ⟨mem_univ _,⟨H y,(scalar_tsupport H hH f i k hy).2,hyN⟩⟩
include hH in
theorem scalar_overlap (x : M) : {ik : ι×ℤ | x∈tsupport (scalar H f ik.1 ik.2)}.ncard≤Fintype.card ι*3 := by
  have hs : {ik : ι×ℤ | x∈tsupport (scalar H f ik.1 ik.2)}⊆
      (univ : Set ι)×ˢ{k : ℤ | H x∈tsupport (translated (k : ℝ))} := by
    rintro ⟨i,k⟩ h
    exact ⟨mem_univ _,(scalar_tsupport H hH f i k h).2⟩
  have hf := (Set.toFinite (univ : Set ι)).prod (grid_locallyFinite.point_finite (H x))
  calc
    _≤((univ : Set ι)×ˢ{k : ℤ | H x∈tsupport (translated (k : ℝ))}).ncard := Set.ncard_le_ncard hs hf
    _=Fintype.card ι*{k : ℤ | H x∈tsupport (translated (k : ℝ))}.ncard := by
      rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card]
    _≤_ := Nat.mul_le_mul_left _ (grid_tsupport_overlap_bound (H x))

include hH in
theorem locallyFinite_guard : LocallyFinite (fun ik : ι×ℤ => tsupport (guard H g ik.1 ik.2)) := by
  intro x
  obtain ⟨N,hN,hfin⟩ := GG39bGuardEstimates.grid_locallyFinite (H x)
  refine ⟨H ⁻¹' N,hH.continuousAt.preimage_mem_nhds hN,?_⟩
  apply ((Set.toFinite (univ : Set ι)).prod hfin).subset
  rintro ⟨i,k⟩ ⟨y,hy,hyN⟩
  exact ⟨mem_univ _,⟨H y,(guard_tsupport H hH g i k hy).2,hyN⟩⟩
include hH in
theorem guard_overlap (x : M) : {ik : ι×ℤ | x∈tsupport (guard H g ik.1 ik.2)}.ncard≤Fintype.card ι*7 := by
  have hs : {ik : ι×ℤ | x∈tsupport (guard H g ik.1 ik.2)}⊆
      (univ : Set ι)×ˢ{k : ℤ | H x∈tsupport (translatedGuard (k : ℝ))} := by
    rintro ⟨i,k⟩ h
    exact ⟨mem_univ _,(guard_tsupport H hH g i k h).2⟩
  have hf := (Set.toFinite (univ : Set ι)).prod (GG39bGuardEstimates.grid_locallyFinite.point_finite (H x))
  calc
    _≤((univ : Set ι)×ˢ{k : ℤ | H x∈tsupport (translatedGuard (k : ℝ))}).ncard := Set.ncard_le_ncard hs hf
    _=Fintype.card ι*{k : ℤ | H x∈tsupport (translatedGuard (k : ℝ))}.ncard := by
      rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card]
    _≤_ := Nat.mul_le_mul_left _ (guard_grid_tsupport_overlap_bound (H x))

#print axioms scalar_compact
#print axioms guard_one_nhds
#print axioms scalar_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bHeightGrid

import CutoffsBumps

/-! Finite deck saturation and invariant compact cutoffs on the same
NativeAtlasData. All deck laws are those stored by the original atlas. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
open Function Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P038.Cutoffs
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (i : A.Chart)

local instance : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩

def deckSaturation (K : Set A.Model) : Set A.Model :=
  ⋃ g : ZMod (A.order i), A.deck i g '' K

theorem deckSaturation_compact {K : Set A.Model} (hK : IsCompact K)
    (hKU : K ⊆ A.domain i) : IsCompact (deckSaturation A i K) := by
  apply isCompact_iUnion
  intro g
  exact hK.image_of_continuousOn ((A.deck_smooth i g).continuousOn.mono hKU)

theorem deckSaturation_subset {K : Set A.Model} (hKU : K ⊆ A.domain i) :
    deckSaturation A i K ⊆ A.domain i := by
  rintro x hx
  obtain ⟨g,y,hy,rfl⟩ := mem_iUnion.mp hx
  exact A.deck_mem i g y (hKU hy)

theorem subset_deckSaturation {K : Set A.Model} (hKU : K ⊆ A.domain i) :
    K ⊆ deckSaturation A i K := by
  intro x hx
  exact mem_iUnion.mpr ⟨0,x,hx,A.deck_zero i x (hKU hx)⟩

theorem deckSaturation_deck {K : Set A.Model} (hKU : K ⊆ A.domain i)
    (g : ZMod (A.order i)) {x : A.Model} (hx : x ∈ deckSaturation A i K) :
    A.deck i g x ∈ deckSaturation A i K := by
  obtain ⟨h,y,hy,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨g+h,y,hy,A.deck_add i g h y (hKU hy)⟩

theorem deck_cancel (g : ZMod (A.order i)) {x : A.Model} (hx : x ∈ A.domain i) :
    A.deck i (-g) (A.deck i g x) = x := by
  rw [← A.deck_add i (-g) g x hx, neg_add_cancel, A.deck_zero i x hx]

def deckAverage (f : A.Model → ℝ) (x : A.Model) : ℝ :=
  (A.order i : ℝ)⁻¹ * ∑ g : ZMod (A.order i), f (A.deck i g x)

def compactDeckAverage (f : A.Model → ℝ) : A.Model → ℝ :=
  (A.domain i).indicator (deckAverage A i f)

theorem compactDeckAverage_on {f : A.Model → ℝ} {x : A.Model}
    (hx : x ∈ A.domain i) :
    compactDeckAverage A i f x = deckAverage A i f x := by
  exact Set.indicator_of_mem hx _

theorem compactDeckAverage_zero_outside {f : A.Model → ℝ} {K : Set A.Model}
    (hf : tsupport f ⊆ K) (hKU : K ⊆ A.domain i) {x : A.Model}
    (hx : x ∉ deckSaturation A i K) : compactDeckAverage A i f x = 0 := by
  classical
  by_cases hU : x ∈ A.domain i
  · rw [compactDeckAverage_on A i hU]
    have hzero (g : ZMod (A.order i)) : f (A.deck i g x) = 0 := by
      by_contra hn
      have hK : A.deck i g x ∈ K := hf (subset_tsupport f hn)
      apply hx
      exact mem_iUnion.mpr ⟨-g,A.deck i g x,hK,deck_cancel A i g hU⟩
    simp only [deckAverage,hzero,Finset.sum_const_zero,mul_zero]
  · exact Set.indicator_of_notMem hU _

theorem compactDeckAverage_support {f : A.Model → ℝ} {K : Set A.Model}
    (hK : IsCompact K) (hf : tsupport f ⊆ K) (hKU : K ⊆ A.domain i) :
    tsupport (compactDeckAverage A i f) ⊆ deckSaturation A i K := by
  apply closure_minimal _ (deckSaturation_compact A i hK hKU).isClosed
  intro x hx
  by_contra hn
  exact hx (compactDeckAverage_zero_outside A i hf hKU hn)

theorem deckAverage_smoothOn {f : A.Model → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (deckAverage A i f) (A.domain i) := by
  classical
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro g hg
  exact hf.comp_contDiffOn (A.deck_smooth i g)

theorem compactDeckAverage_smooth {f : A.Model → ℝ} {K : Set A.Model}
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (hf : ContDiff ℝ ∞ f) (hfK : tsupport f ⊆ K) :
    ContDiff ℝ ∞ (compactDeckAverage A i f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hU : x ∈ A.domain i
  · apply ((deckAverage_smoothOn A i hf).contDiffAt ((A.domain_open i).mem_nhds hU)).congr_of_eventuallyEq
    exact Filter.mem_of_superset ((A.domain_open i).mem_nhds hU)
      (fun y hy => compactDeckAverage_on A i hy)
  · have hx : x ∉ deckSaturation A i K :=
      fun hx => hU (deckSaturation_subset A i hKU hx)
    have he : compactDeckAverage A i f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.mem_of_superset
        ((deckSaturation_compact A i hK hKU).isClosed.isOpen_compl.mem_nhds hx)
        (fun y hy => compactDeckAverage_zero_outside A i hfK hKU hy)
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem compactDeckAverage_invariant {f : A.Model → ℝ}
    (h : ZMod (A.order i)) {x : A.Model} (hx : x ∈ A.domain i) :
    compactDeckAverage A i f (A.deck i h x) = compactDeckAverage A i f x := by
  classical
  rw [compactDeckAverage_on A i (A.deck_mem i h x hx), compactDeckAverage_on A i hx]
  unfold deckAverage
  congr 1
  calc
    (∑ g, f (A.deck i g (A.deck i h x))) = ∑ g, f (A.deck i (g+h) x) := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [A.deck_add i g h x hx]
    _ = ∑ g, f (A.deck i g x) :=
      Equiv.sum_comp (Equiv.addRight h) (fun g => f (A.deck i g x))

theorem compactDeckAverage_range {f : A.Model → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : A.Model) :
    0 ≤ compactDeckAverage A i f x ∧ compactDeckAverage A i f x ≤ 1 := by
  classical
  by_cases hx : x ∈ A.domain i
  · rw [compactDeckAverage_on A i hx]
    have hn : 0 < (A.order i : ℝ) := Nat.cast_pos.mpr (A.order_pos i)
    have hsum : 0 ≤ ∑ g : ZMod (A.order i), f (A.deck i g x) :=
      Finset.sum_nonneg (fun g _ => (hf _).1)
    have hle : (∑ g : ZMod (A.order i), f (A.deck i g x)) ≤ (A.order i : ℝ) := by
      calc
        _ ≤ ∑ _g : ZMod (A.order i), (1 : ℝ) :=
          Finset.sum_le_sum (fun g _ => (hf _).2)
        _ = _ := by simp
    refine ⟨mul_nonneg (inv_nonneg.mpr hn.le) hsum, ?_⟩
    calc
      _ ≤ (A.order i : ℝ)⁻¹ * (A.order i : ℝ) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn.le)
      _ = 1 := inv_mul_cancel₀ hn.ne'
  · rw [compactDeckAverage,Set.indicator_of_notMem hx]
    exact ⟨le_rfl,zero_le_one⟩

def invariantNeighborhood (N : Set A.Model) : Set A.Model :=
  ⋂ g : ZMod (A.order i), A.domain i ∩ (A.deck i g ⁻¹' N)

theorem invariantNeighborhood_open {N : Set A.Model} (hN : IsOpen N) :
    IsOpen (invariantNeighborhood A i N) := by
  apply isOpen_iInter_of_finite
  intro g
  exact (A.deck_smooth i g).continuousOn.isOpen_inter_preimage (A.domain_open i) hN

theorem invariantNeighborhood_subset {N : Set A.Model} :
    invariantNeighborhood A i N ⊆ A.domain i := by
  intro x hx
  exact (mem_iInter.mp hx 0).1

theorem subset_invariantNeighborhood {K N : Set A.Model}
    (hKU : K ⊆ A.domain i) (hKN : deckSaturation A i K ⊆ N) :
    K ⊆ invariantNeighborhood A i N := by
  intro x hx
  apply mem_iInter.mpr
  intro g
  exact ⟨hKU hx,hKN (mem_iUnion.mpr ⟨g,x,hx,rfl⟩)⟩

theorem compactDeckAverage_one {f : A.Model → ℝ} {N : Set A.Model}
    (hf : ∀ x ∈ N, f x = 1) {x : A.Model}
    (hx : x ∈ invariantNeighborhood A i N) : compactDeckAverage A i f x = 1 := by
  classical
  rw [compactDeckAverage_on A i (invariantNeighborhood_subset A i hx)]
  have hall (g : ZMod (A.order i)) : f (A.deck i g x) = 1 :=
    hf _ (mem_iInter.mp hx g).2
  have hn : (A.order i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (A.order_pos i)).ne'
  simp only [deckAverage,hall,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [ZMod.card,inv_mul_cancel₀ hn]

/-- An invariant smooth cutoff and a true compact support, produced for an
arbitrary compact subset of this exact chart. The finite group is unchanged. -/
theorem nativeInvariantCutoff (K : Set A.Model) (hK : IsCompact K)
    (hKU : K ⊆ A.domain i) :
    ∃ (χ : A.Model → ℝ) (C N : Set A.Model),
      IsCompact C ∧ C ⊆ A.domain i ∧ IsOpen N ∧ K ⊆ N ∧ N ⊆ C ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ C ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ N, χ x = 1) ∧
      ∀ g : ZMod (A.order i), ∀ x ∈ A.domain i, χ (A.deck i g x) = χ x := by
  classical
  let Ks := deckSaturation A i K
  have hKs : IsCompact Ks := deckSaturation_compact A i hK hKU
  have hKsU : Ks ⊆ A.domain i := deckSaturation_subset A i hKU
  obtain ⟨ε,hε,hQc,hQe,hce,heU,f,η,Nf,Nη,hf,hη,hfQ,hηQ,hr,hNf,hNη,hKf,hcNη,hf1,hη1⟩ :=
    originalBumpPair (A.domain_open i) hKs hKsU
  let Qc := NativeMollifiers.inflatedSupport A.dimension Ks ε
  have hQcU : Qc ⊆ A.domain i := hce.trans heU
  let χ := compactDeckAverage A i f
  let C := deckSaturation A i Qc
  let N := invariantNeighborhood A i Nf
  have hCN : tsupport χ ⊆ C := compactDeckAverage_support A i hQc hfQ hQcU
  have hN1 : ∀ x ∈ N, χ x = 1 := fun x hx => compactDeckAverage_one A i hf1 hx
  refine ⟨χ,C,N,deckSaturation_compact A i hQc hQcU,
    deckSaturation_subset A i hQcU,invariantNeighborhood_open A i hNf,
    subset_invariantNeighborhood A i hKU hKf,?_,
    compactDeckAverage_smooth A i hQc hQcU hf hfQ,hCN,
    compactDeckAverage_range A i (fun x => ⟨(hr x).1,(hr x).2.1⟩),hN1,
    fun g x hx => compactDeckAverage_invariant A i g hx⟩
  intro x hx
  apply hCN
  apply subset_tsupport χ
  change χ x ≠ 0
  rw [hN1 x hx]
  exact one_ne_zero

end P038.Cutoffs

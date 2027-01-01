import GG39bTranslatedSquarePartition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Genuine finite smooth square partitions from a specified open cover.
The construction starts from an actual manifold/open-cover proof. It does not
assume a desired square partition as an input. The extra square in the global
denominator keeps the normalization smooth away from the covered closed set. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bSquareCover

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {s : Set M}

def denominator (p : SmoothPartitionOfUnity ι I M s) (x : M) : ℝ :=
  (∑ i, p i x ^ 2) + (1 - ∑ i, p i x) ^ 2

theorem denominator_positive (p : SmoothPartitionOfUnity ι I M s) (x : M) :
    0 < denominator p x := by
  have hn : 0 ≤ ∑ i, p i x ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_contra h
  have hzero : ∑ i, p i x ^ 2 = 0 := by
    have hh : denominator p x ≤ 0 := le_of_not_gt h
    unfold denominator at hh
    nlinarith [sq_nonneg (1 - ∑ i, p i x)]
  have hp : ∀ i, p i x = 0 := by
    intro i
    have hle : p i x ^ 2 ≤ ∑ j, p j x ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (p j x)) (Finset.mem_univ i)
    rw [hzero] at hle
    nlinarith [sq_nonneg (p i x)]
  have hval : denominator p x = 1 := by simp [denominator, hp]
  exact h (by rw [hval]; norm_num)

def normalized (p : SmoothPartitionOfUnity ι I M s) (i : ι) (x : M) : ℝ :=
  p i x / Real.sqrt (denominator p x)

theorem denominator_smooth (p : SmoothPartitionOfUnity ι I M s) :
    ContMDiff I 𝓘(ℝ) ∞ (denominator p) := by
  have hsum : ContMDiff I 𝓘(ℝ) ∞ (fun x => ∑ i, p i x) :=
    ContMDiff.sum (fun i _ => (p i).contMDiff)
  have hsq : ContMDiff I 𝓘(ℝ) ∞ (fun x => ∑ i, p i x ^ 2) :=
    ContMDiff.sum (fun i _ => (p i).contMDiff.pow 2)
  exact hsq.add ((contMDiff_const.sub hsum).pow 2)

theorem normalized_smooth (p : SmoothPartitionOfUnity ι I M s) (i : ι) :
    ContMDiff I 𝓘(ℝ) ∞ (normalized p i) := by
  intro x
  have hpos := denominator_positive p x
  have hsqrt : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => Real.sqrt (denominator p x)) x :=
    (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x ((denominator_smooth p) x)
  exact ((p i).contMDiff x).div₀ hsqrt (Real.sqrt_ne_zero'.mpr hpos)

theorem normalized_nonneg (p : SmoothPartitionOfUnity ι I M s) (i : ι) (x : M) :
    0 ≤ normalized p i x :=
  div_nonneg (p.nonneg i x) (Real.sqrt_nonneg _)

theorem normalized_tsupport (p : SmoothPartitionOfUnity ι I M s) (i : ι) :
    tsupport (normalized p i) ⊆ tsupport (p i) := by
  apply closure_mono
  intro x hx
  by_contra h
  have hp : p i x = 0 := notMem_support.mp h
  exact hx (by simp [normalized, hp])

theorem normalized_square_sum (p : SmoothPartitionOfUnity ι I M s) (x : M) (hx : x ∈ s) :
    ∑ i, normalized p i x ^ 2 = 1 := by
  have hp : ∑ i, p i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hx
  have hd : denominator p x = ∑ i, p i x ^ 2 := by simp [denominator, hp]
  have hne : (∑ i, p i x ^ 2) ≠ 0 := by
    rw [← hd]
    exact (denominator_positive p x).ne'
  simp only [normalized, div_pow]
  rw [← Finset.sum_div, Real.sq_sqrt (denominator_positive p x).le, hd, div_self hne]

/-- Actual finite square partition with genuine nested smooth support guards. -/
structure Data (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (ι : Type*) [Fintype ι] (s : Set M) (U : ι → Set M) where
  scalar : ι → M → ℝ
  smooth : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (scalar i)
  nonnegative : ∀ i x, 0 ≤ scalar i x
  support_subordinate : ∀ i, tsupport (scalar i) ⊆ U i
  square_sum : ∀ x ∈ s, ∑ i, scalar i x ^ 2 = 1
  guard : ι → M → ℝ
  guard_smooth : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (guard i)
  guard_nonnegative : ∀ i x, 0 ≤ guard i x
  guard_le_one : ∀ i x, guard i x ≤ 1
  guard_one : ∀ i x, x ∈ tsupport (scalar i) → guard i x = 1
  guard_one_nhds : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (scalar i)), guard i x = 1
  guard_support : ∀ i, tsupport (guard i) ⊆ U i

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- Construction from the specified finite native chart cover. All partition
and nested support fields are produced by this theorem. -/
theorem exists_data (hs : IsClosed s) (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (hcover : s ⊆ ⋃ i, U i) : Nonempty (Data I M ι s U) := by
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hs U ho hcover
  have hsub : ∀ i, tsupport (normalized p i) ⊆ U i :=
    fun i => (normalized_tsupport p i).trans (hp i)
  have hex : ∀ i, ∃ g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ x in 𝓝ˢ (tsupport (normalized p i)), g x = 1) ∧
      tsupport g ⊆ U i ∧ ∀ x, g x ∈ Icc 0 1 := by
    intro i
    obtain ⟨V,hVo,hqV,hVU⟩ := normal_exists_closure_subset isClosed_closure (ho i) (hsub i)
    have hd : Disjoint Vᶜ (tsupport (normalized p i)) :=
      disjoint_left.mpr (fun x hx hq => hx (hqV hq))
    obtain ⟨g,hg0,hg1,hgI⟩ :=
      exists_contMDiffMap_zero_one_nhds_of_isClosed I hVo.isClosed_compl isClosed_closure hd
        (n := (⊤ : ℕ∞))
    refine ⟨g,hg1,?_,hgI⟩
    apply (closure_mono ?_).trans hVU
    intro x hx
    by_contra h
    exact hx (hg0.self_of_nhdsSet x h)
  choose g hg1 hgsub hgI using hex
  exact ⟨{
    scalar := normalized p
    smooth := normalized_smooth p
    nonnegative := normalized_nonneg p
    support_subordinate := hsub
    square_sum := normalized_square_sum p
    guard := fun i => g i
    guard_smooth := fun i => (g i).contMDiff
    guard_nonnegative := fun i x => (hgI i x).1
    guard_le_one := fun i x => (hgI i x).2
    guard_one := fun i x hx => (hg1 i).self_of_nhdsSet x hx
    guard_one_nhds := hg1
    guard_support := hgsub }⟩

#print axioms normalized_square_sum
#print axioms exists_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bSquareCover

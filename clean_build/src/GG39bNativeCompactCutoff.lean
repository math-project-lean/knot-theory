import GG39bNativeOpenSeeds

/-! Native compact-set cutoff from a finite subcover of actual native bumps.
No smoothness of the branched coarse projection is used or assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeOpen
open GC10Primitive1085
variable {X : Type*} [TopologicalSpace X] [T2Space X] {N : ℕ} (A : Atlas X N)

structure CompactCutoff (K U : Set X) where
  scalar : X → ℝ
  continuous : Continuous scalar
  compact : HasCompactSupport scalar
  support : tsupport scalar⊆U
  range : ∀ y,scalar y∈Icc 0 1
  one_nhds : ∀ᶠ y in 𝓝ˢ K,scalar y=1
  smooth : (calculus A).regular scalar

theorem exists_compactCutoff (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) :
    Nonempty (CompactCutoff A K U) := by
  classical
  have hex : ∀ q : K,∃ F : X → ℝ, Continuous F ∧ HasCompactSupport F ∧ tsupport F⊆U ∧ F q.val=1 ∧
      (∀ y,F y∈Icc 0 1) ∧ (calculus A).regular F :=
    fun q => seed_in_open A U hU q.val (hKU q.property)
  choose F hFc hFcompact hFU hFone hFrange hFsm using hex
  let V : K → Set X := fun q => {y | (1/2 : ℝ)<F q y}
  have hVo : ∀ q,IsOpen (V q) := fun q => isOpen_lt continuous_const (hFc q)
  have hcover : K⊆⋃ q,V q := by
    intro y hy
    refine mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩
    change (1/2 : ℝ)<F ⟨y,hy⟩ y
    rw [hFone ⟨y,hy⟩]
    norm_num
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hVo hcover
  let f : X → ℝ := fun y => ∑ q∈s,F q y
  let L : Set X := ⋃ q∈s,tsupport (F q)
  have hLc : IsCompact L := s.isCompact_biUnion (fun q _ => hFcompact q)
  have hLU : L⊆U := by
    intro y hy
    obtain ⟨q,_,hq⟩ := mem_iUnion₂.mp hy
    exact hFU q hq
  have hfc : Continuous f := continuous_finsetSum _ (fun q _ => hFc q)
  have hfs : (calculus A).regular f := fun j => ContDiffOn.sum (fun q _ => hFsm q j)
  have hfpos : ∀ y∈K,(1/2 : ℝ)<f y := by
    intro y hy
    obtain ⟨q,hqs,hq⟩ := mem_iUnion₂.mp (hs hy)
    exact (show (1/2 : ℝ)<F q y from hq).trans_le
      (Finset.single_le_sum (fun r _ => (hFrange r y).1) hqs)
  have hfzero : ∀ y∉L,f y=0 := by
    intro y hy
    apply Finset.sum_eq_zero
    intro q hq
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hy (mem_iUnion₂.mpr ⟨q,hq,h⟩)
  let c : X → ℝ := fun y => Real.smoothTransition (4*f y-1)
  have hcs : tsupport c⊆L := by
    apply closure_minimal _ hLc.isClosed
    intro y hy
    by_contra h
    exact hy (by simp [c,hfzero y h,Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ)≤0)])
  refine ⟨{
    scalar := c
    continuous := Real.smoothTransition.continuous.comp ((continuous_const.mul hfc).sub continuous_const)
    compact := hLc.of_isClosed_subset isClosed_closure hcs
    support := hcs.trans hLU
    range := fun y => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    one_nhds := ?_
    smooth := fun j => Real.smoothTransition.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul (hfs j)).sub contDiffOn_const) }⟩
  apply eventually_nhdsSet_iff_forall.mpr
  intro y hy
  filter_upwards [(isOpen_lt continuous_const hfc).mem_nhds (hfpos y hy)] with z hz
  apply Real.smoothTransition.one_of_one_le
  change (1/2 : ℝ)<f z at hz
  linarith

def compactCutoff (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) :
    CompactCutoff A K U := Classical.choice (exists_compactCutoff A K U hK hU hKU)

#print axioms exists_compactCutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeOpen

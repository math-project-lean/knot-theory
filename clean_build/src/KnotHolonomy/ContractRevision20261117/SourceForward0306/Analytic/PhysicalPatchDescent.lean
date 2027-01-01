import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.AtlasPositiveFiniteCover
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable (P : CompactChartPatch A)
local instance : NeZero (A.order P.i) := ⟨Nat.ne_of_gt (A.order_pos P.i)⟩

def orbitSum (x : A.Model) : ℝ := ∑ a : ZMod (A.order P.i), P.b (A.deck P.i a x)

theorem orbitSum_same {x y : A.Model} (hx : x ∈ A.domain P.i) (hy : y ∈ A.domain P.i)
    (he : A.projection P.i x = A.projection P.i y) : orbitSum P x = orbitSum P y := by
  obtain ⟨a,rfl⟩ := (A.projection_fibres P.i x y hx hy).mp he
  unfold orbitSum
  simp_rw [← A.deck_add P.i _ a x hx]
  exact Equiv.sum_comp (Equiv.addRight a) (fun g => P.b (A.deck P.i g x)) |>.symm

def patchBase (p : M) : ℝ := by
  classical
  exact if h : ∃ y ∈ A.domain P.i,A.projection P.i y = p then orbitSum P h.choose else 0

theorem patchBase_at {y : A.Model} (hy : y ∈ A.domain P.i) :
    patchBase P (A.projection P.i y) = orbitSum P y := by
  classical
  have h : ∃ z ∈ A.domain P.i,A.projection P.i z = A.projection P.i y := ⟨y,hy,rfl⟩
  simp only [patchBase,dif_pos h]
  exact orbitSum_same P h.choose_spec.1 hy h.choose_spec.2

theorem patchBase_nonneg (p : M) : 0 ≤ patchBase P p := by
  classical
  unfold patchBase
  split
  · exact Finset.sum_nonneg fun _ _ => P.nonneg _
  · exact le_rfl

theorem patchBase_positive {p : M} (h : p ∈ P.U) : 0 < patchBase P p := by
  obtain ⟨y,hy,rfl⟩ := P.represented h
  rw [patchBase_at P hy]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun a : ZMod (A.order P.i) => P.b (A.deck P.i a y)) (fun _ _ => P.nonneg _) (Finset.mem_univ 0))
  rw [A.deck_zero P.i _ hy]; exact P.positive y hy h

def patchSupportBound : Set M := A.projection P.i '' tsupport P.b

theorem patchSupportBound_compact : IsCompact (patchSupportBound P) :=
  P.compact.image_of_continuousOn ((A.projection_continuous P.i).mono P.supp)

theorem patchBase_off {p : M} (hp : p ∉ patchSupportBound P) : patchBase P p = 0 := by
  classical
  unfold patchBase
  split
  next h =>
    apply Finset.sum_eq_zero
    intro a _
    by_contra hn
    apply hp
    exact ⟨_,subset_closure hn,(A.deck_projection P.i a h.choose h.choose_spec.1).trans h.choose_spec.2⟩
  next => rfl

theorem patchBase_chartSmooth (L : NativeAtlasLaws A) (j : A.Chart) :
    ContDiffOn ℝ ∞ (fun x => patchBase P (A.projection j x)) (A.domain j) := by
  classical
  intro x hx
  by_cases h : A.projection j x ∈ A.projection P.i '' A.domain P.i
  · obtain ⟨y,hy,he⟩ := h
    obtain ⟨a,hs,ht,ha,hay⟩ := L.lift_complete j P.i x y hx hy he.symm
    subst j
    have smoothSum : ContDiffOn ℝ ∞ (orbitSum P) (A.domain P.i) :=
      ContDiffOn.sum fun a _ => P.smooth.comp_contDiffOn (A.deck_smooth P.i a)
    have hm : Set.MapsTo (A.arrow a) (A.arrowDomain a) (A.domain P.i) := fun z hz => ht ▸ A.arrow_mem a z hz
    have hsmooth := smoothSum.comp (A.arrow_smooth a) hm
    apply (hsmooth.contDiffAt ((A.arrowDomain_open a).mem_nhds ha)).contDiffWithinAt.congr_of_eventuallyEq
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((A.arrowDomain_open a).mem_nhds ha)] with z hz
    have heq := A.arrow_projection a z hz
    rw [ht] at heq
    rw [← heq,patchBase_at P (hm hz)]
    rfl
    have heq := A.arrow_projection a x ha
    rw [ht] at heq
    rw [← heq,patchBase_at P (hm ha)]
    rfl
  · have hn : A.projection j x ∉ patchSupportBound P := fun hx => h (Set.image_mono P.supp hx)
    have hev : ∀ᶠ z in 𝓝[A.domain j] x, A.projection j z ∉ patchSupportBound P :=
      (A.projection_continuous j x hx) ((patchSupportBound_compact P).isClosed.isOpen_compl.mem_nhds hn)
    apply (contDiffWithinAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hev] with z hz
    exact patchBase_off P hz
    exact patchBase_off P hn
#print axioms patchBase_chartSmooth
#print axioms patchBase_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights

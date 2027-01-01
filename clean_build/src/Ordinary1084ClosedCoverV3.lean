import Ordinary1084Core
noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology
open scoped ContDiff Manifold BigOperators
namespace GC10Shared1084
variable {E Y ι:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [TopologicalSpace Y] [ChartedSpace E Y]
 [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Y] [T2Space Y] [CompactSpace Y]
def augmentCover {F:Set Y} (C:GC10Shared1082.OpenCover Y F ι) (closedF:IsClosed F):
 GC10Shared1082.OpenCover Y univ (Option ι) where
 region := fun i => match i with
  | none => Fᶜ
  | some j => C.region j
 region_open := by
  intro i
  cases i with
  | none => exact closedF.isOpen_compl
  | some j => exact C.region_open j
 covers:=by
  intro y _
  by_cases hy:y∈F
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (C.covers hy)
    exact mem_iUnion.mpr ⟨some i,hi⟩
  · exact mem_iUnion.mpr ⟨none,hy⟩

theorem ordinary_closed_constructor {F:Set Y} (C:GC10Shared1082.OpenCover Y F ι) (closedF:IsClosed F):
 ∃(t:Finset Y) (R:Y→Y→ℝ),
 (∀p∈t,∃i:ι,Continuous (R p) ∧ (∀y,0≤R p y) ∧ HasCompactSupport (R p) ∧
  tsupport (R p)⊆C.region i ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (R p)) ∧
 (∀y∈F,∑p∈t,R p y=1) :=by
 classical
 obtain ⟨P⟩:=ordinary_constructor (E:=E) (augmentCover C closedF)
 let t:=P.labels.filter (fun p=>P.index p≠none)
 refine ⟨t,P.weight,?_,?_⟩
 · intro p hp
   have hp':P.index p≠none:=(Finset.mem_filter.mp hp).2
   cases eq:P.index p with
   |none=>exact (hp' eq).elim
   |some i=>
    refine ⟨i,P.continuous p,P.nonnegative p,P.compact p,?_,P.smooth p⟩
    simpa only [augmentCover,eq] using P.subordinate p
 · intro y hy
   calc
    (∑p∈t,P.weight p y)=(∑p∈P.labels,P.weight p y):=by
     apply Finset.sum_subset (Finset.filter_subset _ _)
     intro p hp hnot
     have hn:P.index p=none:=by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
     by_contra nonzero
     have supp:=P.subordinate p (subset_closure nonzero)
     have bad:y∉F:=by
      change y∈Fᶜ
      simpa only [augmentCover,hn] using supp
     exact bad hy
    _=1:=P.unity y
#print axioms ordinary_closed_constructor
end GC10Shared1084

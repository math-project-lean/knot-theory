import GloballyRegularOriginalLegs
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
 theorem orderedOriginalLegs_indexed
    {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (U : Set M) {a b : M} {L : List (ℝ→M)} (chain : orderedOriginalLegs I U a b L)
    (cost : (ℝ→M) → ℝ) :
    ∃ (N : ℕ) (c : Fin (N+1) → ℝ→M),
      (∀ i,c i∈L) ∧ c 0 0=a ∧ c (Fin.last N) 1=b ∧
      (∀ i : Fin N,c i.castSucc 1=c i.succ 0) ∧ (∑ i,cost (c i))=(L.map cost).sum := by
  induction chain with
  | single c _ _ =>
      refine ⟨0,fun _=>c,fun _=>List.mem_singleton_self _,rfl,rfl,?_,?_⟩
      · intro i;exact Fin.elim0 i
      · simp
  | cons c _ _ tail ih =>
      obtain ⟨N,cs,mem,st,en,adj,sum⟩ := ih
      let ds : Fin (N+1+1) → ℝ→M := Fin.cases c cs
      refine ⟨N+1,ds,?_,rfl,?_,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem c (mem j)
      · have last : Fin.last (N+1)=(Fin.last N).succ := by ext;simp
        rw [last]
        exact en
      · intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · exact st.symm
        · exact adj j
      · rw [Fin.sum_univ_succ]
        simpa only [ds,Fin.cases_zero,Fin.cases_succ,List.map_cons,List.sum_cons] using congrArg (fun s=>cost c+s) sum
#print axioms orderedOriginalLegs_indexed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

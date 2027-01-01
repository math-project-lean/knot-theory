import Dense720FixedRegularCut
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem finite720_regular_connectors
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (A : Set M) (dense : Dense A) (N : ℕ)
    (v : Fin (N+2) → M) (U : Fin (N+1) → Set M) (op : ∀ i,IsOpen (U i))
    (ends : ∀ i,v i.castSucc∈U i ∧ v i.succ∈U i)
    (δ : ℝ) (hd : 0<δ) :
    ∃ (z : Fin (N+2) → M) (l : Fin (N+2) → ℝ),
      (∀ k,z k∈A ∧ (v k∈A → z k=v k) ∧ 0≤l k ∧ l k<δ) ∧
      (∀ i,ambientPathLength I G (U i) (v i.castSucc) (z i.castSucc) (l i.castSucc) ∧
        ambientPathLength I G (U i) (z i.castSucc) (v i.castSucc) (l i.castSucc) ∧
        ambientPathLength I G (U i) (v i.succ) (z i.succ) (l i.succ) ∧
        ambientPathLength I G (U i) (z i.succ) (v i.succ) (l i.succ)) := by
  classical
  let star := fun k : Fin (N+2)=>⋂ i : Fin (N+1),if k=i.castSucc ∨ k=i.succ then U i else univ
  have os : ∀ k,IsOpen (star k) := by
    intro k
    apply isOpen_iInter_of_finite
    intro i
    split_ifs
    · exact op i
    · exact isOpen_univ
  have vs : ∀ k,v k∈star k := by
    intro k
    apply mem_iInter.mpr
    intro i
    split_ifs with h
    · rcases h with h|h
      · simpa [h] using (ends i).1
      · simpa [h] using (ends i).2
    · trivial
  have sub : ∀ k i,k=i.castSucc ∨ k=i.succ → star k⊆U i := by
    intro k i h a ha
    simpa [h] using mem_iInter.mp ha i
  have chooseCut := fun k=>dense720_fixed_regular_cut I G pos cg A dense (star k) (os k) (v k) (vs k) δ hd
  choose z _ za fixed l ln ls go back using chooseCut
  refine ⟨z,l,fun k=>⟨za k,fixed k,ln k,ls k⟩,?_⟩
  intro i
  exact ⟨ambientPathLength_mono I (sub _ i (Or.inl rfl)) (go i.castSucc),
    ambientPathLength_mono I (sub _ i (Or.inl rfl)) (back i.castSucc),
    ambientPathLength_mono I (sub _ i (Or.inr rfl)) (go i.succ),
    ambientPathLength_mono I (sub _ i (Or.inr rfl)) (back i.succ)⟩
#print axioms finite720_regular_connectors
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

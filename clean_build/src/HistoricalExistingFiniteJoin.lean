import HistoricalOpenIntervalC1
set_option maxHeartbeats 2500000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
 theorem finite739_existing_ambient_join
    {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) (U : Set M)
    (N : ℕ) (a b : Fin (N+1) → M) (L : Fin (N+1) → ℝ)
    (legs : ∀ i,ambientPathLength I G U (a i) (b i) (L i))
    (adj : ∀ i : Fin N,b i.castSucc=a i.succ) :
    ambientPathLength I G U (a 0) (b (Fin.last N)) (∑ i,L i) := by
  induction N with
  | zero => simpa using legs 0
  | succ N ih =>
      have tail := ih (fun i=>a i.succ) (fun i=>b i.succ) (fun i=>L i.succ)
        (fun i=>legs i.succ) (fun i=>adj i.succ)
      have first := legs 0
      have eq := adj (0 : Fin (N+1))
      change b 0=a (Fin.succ 0) at eq
      rw [eq] at first
      have last : (Fin.last N).succ=Fin.last (N+1) := by ext; simp
      rw [last] at tail
      simpa only [Fin.sum_univ_succ] using first.join tail
#print axioms finite739_existing_ambient_join
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

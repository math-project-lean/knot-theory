import Finite720AxisChainApproximation
import OriginalLengthInfimumCriterion
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem physical720_chain_infimum
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (A : Set M) (dense : Dense A) (W : Set M)
    (U : ι → Set M) (op : ∀ i,IsOpen (U i)) (sub : ∀ i,U i⊆W)
    (localApprox : ∀ i a b,a∈A → b∈A → ∀ l,ambientPathLength I G (U i) a b l →
      ∀ ε : ℝ,0<ε → ∃ j,ambientPathLength I G (U i∩A) a b j ∧ j<l+ε)
    (a b : M) (ha : a∈A) (hb : b∈A)
    (fragment : ∀ l,ambientPathLength I G W a b l →
      ∃ N : ℕ, ∃ (v : Fin (N+2) → M) (f : Fin (N+1) → ι) (L : Fin (N+1) → ℝ),
        v 0=a ∧ v (Fin.last (N+1))=b ∧
        (∀ i,ambientPathLength I G (U (f i)) (v i.castSucc) (v i.succ) (L i)) ∧ (∑ i,L i)=l) :
    ambientIntrinsic I G (W∩A) a b=ambientIntrinsic I G W a b := by
  apply truePathInfimum_eq_of_endpointApprox I G (W∩A) W inter_subset_left a b
  intro l path ε he
  obtain ⟨N,v,f,L,start,stop,legs,total⟩ := fragment l path
  obtain ⟨j,hj,bd⟩ := finite720_axis_chain_approximation I G pos cg A dense W N v
    (fun i=>U (f i)) (fun i=>op (f i)) (fun i=>sub (f i)) L legs
    (by rwa [start]) (by rwa [stop]) (fun i=>localApprox (f i)) ε he
  rw [start,stop] at hj
  rw [total] at bd
  exact ⟨j,hj,bd⟩
#print axioms physical720_chain_infimum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

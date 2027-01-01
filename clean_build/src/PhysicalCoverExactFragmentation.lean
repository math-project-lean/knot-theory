import PhysicalFragmentCosts
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem physical_open_cover_exact_fragmentation
    (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M => G z.proj z.2 z.2))
    (α : ℝ → M) (reg : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t)
    (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∃ i, α t ∈ U i) :
    ∃ (τ : ℕ → ℝ) (n : ℕ) (j : Fin (n+1) → ι), τ 0 = 0 ∧ τ (n+1) = 1 ∧
      (∀ k : Fin (n+1), 0 ≤ τ k ∧ τ (k.val+1) ≤ 1 ∧ τ k < τ (k.val+1) ∧
        MapsTo α (Icc (τ k) (τ (k.val+1))) (U (j k)) ∧
        ambientPathLength I G (U (j k)) (α (τ k)) (α (τ (k.val+1)))
          (∫ t in τ k..τ (k.val+1), ambientSpeed I G α t)) ∧
      (∀ k : Fin n, α (τ (k.val+1)) ∈ U (j k.castSucc) ∩ U (j k.succ)) ∧
      (∑ k ∈ Finset.range (n+1), ∫ t in τ k..τ (k+1), ambientSpeed I G α t) =
        ∫ t in (0:ℝ)..1, ambientSpeed I G α t := by
  classical
  obtain ⟨τ,n,h0,h1,ht⟩ := physical_open_cover_time_fragmentation α
    (fun t h => (reg t h).continuousAt) U ho hc
  have choice : ∀ k : Fin (n+1), ∃ i, MapsTo α (Icc (τ k) (τ (k.val+1))) (U i) :=
    fun k => (ht k (Nat.le_of_lt_succ k.isLt)).2.2.2
  choose j hj using choice
  have bounds : ∀ k ≤ n, 0 ≤ τ k ∧ τ (k+1) ≤ 1 ∧ τ k < τ (k+1) :=
    fun k hk => ⟨(ht k hk).1,(ht k hk).2.1,(ht k hk).2.2.1⟩
  have costs := physical_fragment_exact_costs I G cg α reg τ n h0 h1 bounds
    (fun k => if h : k<n+1 then U (j ⟨k,h⟩) else ∅)
    (by intro k hk; simpa [Nat.lt_succ_of_le hk] using hj ⟨k,Nat.lt_succ_of_le hk⟩)
  refine ⟨τ,n,j,h0,h1,?_,?_,costs.2⟩
  · intro k
    have hk := Nat.le_of_lt_succ k.isLt
    refine ⟨(bounds k hk).1,(bounds k hk).2.1,(bounds k hk).2.2,hj k,?_⟩
    simpa [k.isLt] using costs.1 k hk
  · intro k
    constructor
    · exact hj k.castSucc ⟨(bounds k (Nat.le_of_lt k.isLt)).2.2.le,le_rfl⟩
    · exact hj k.succ ⟨le_rfl,(bounds (k.val+1) (Nat.succ_le_of_lt k.isLt)).2.2.le⟩
#print axioms physical_open_cover_exact_fragmentation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

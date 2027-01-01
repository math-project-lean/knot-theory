import PhysicalCoverExactFragmentation
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
inductive PhysicalCoveredChain
    (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (U : ι → Set M) : M → M → ℝ → Prop
  | piece (i : ι) {a b : M} {l : ℝ} (h : ambientPathLength I G (U i) a b l) :
      PhysicalCoveredChain G U a b l
  | join {a b c : M} {l r : ℝ} : PhysicalCoveredChain G U a b l →
      PhysicalCoveredChain G U b c r → PhysicalCoveredChain G U a c (l+r)

theorem physicalCoveredChain_finite
    (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (U : ι → Set M) (v : ℕ → M) (L : ℕ → ℝ) (n : ℕ)
    (legs : ∀ k ≤ n, ∃ i, ambientPathLength I G (U i) (v k) (v (k+1)) (L k)) :
    PhysicalCoveredChain I G U (v 0) (v (n+1)) (∑ k ∈ Finset.range (n+1), L k) := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := legs 0 (by omega)
    simpa using PhysicalCoveredChain.piece (I := I) (G := G) (U := U) i hi
  | succ n ih =>
    obtain ⟨i,hi⟩ := legs (n+1) (by omega)
    simpa [Finset.sum_range_succ] using
      (ih (fun k hk => legs k (by omega))).join (PhysicalCoveredChain.piece i hi)

theorem actualJoined_to_physicalCoveredChain
    (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M => G z.proj z.2 z.2))
    (W : Set M) (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (cover : ∀ q ∈ W, ∃ i, q ∈ U i) {a b : M} {l : ℝ}
    (path : ambientPathLength I G W a b l) : PhysicalCoveredChain I G U a b l := by
  classical
  induction path with
  | leg α reg inside =>
    obtain ⟨τ,n,j,h0,h1,legs,_,cost⟩ := physical_open_cover_exact_fragmentation I G cg α reg U ho
      (fun t ht => cover (α t) (inside ht))
    have chain := physicalCoveredChain_finite I G U (fun k => α (τ k))
      (fun k => ∫ t in τ k..τ (k+1), ambientSpeed I G α t) n
      (fun k hk => ⟨j ⟨k,Nat.lt_succ_of_le hk⟩,(legs ⟨k,Nat.lt_succ_of_le hk⟩).2.2.2.2⟩)
    simpa [h0,h1,cost] using chain
  | join _ _ ih jh => exact ih.join jh
#print axioms actualJoined_to_physicalCoveredChain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

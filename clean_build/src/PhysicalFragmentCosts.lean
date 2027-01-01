import PhysicalChartFragmentation
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem physical_fragment_exact_costs
    (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M => G z.proj z.2 z.2))
    (α : ℝ → M) (reg : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t)
    (τ : ℕ → ℝ) (n : ℕ) (h0 : τ 0 = 0) (h1 : τ (n+1) = 1)
    (bounds : ∀ k ≤ n, 0 ≤ τ k ∧ τ (k+1) ≤ 1 ∧ τ k < τ (k+1))
    (U : ℕ → Set M) (inside : ∀ k ≤ n, MapsTo α (Icc (τ k) (τ (k+1))) (U k)) :
    (∀ k ≤ n, ambientPathLength I G (U k) (α (τ k)) (α (τ (k+1)))
      (∫ t in τ k..τ (k+1), ambientSpeed I G α t)) ∧
    (∑ k ∈ Finset.range (n+1), ∫ t in τ k..τ (k+1), ambientSpeed I G α t) =
      ∫ t in (0:ℝ)..1, ambientSpeed I G α t := by
  have sub (k : ℕ) (hk : k ≤ n) : Icc (τ k) (τ (k+1)) ⊆ Icc (0:ℝ) 1 :=
    fun _ ht => ⟨(bounds k hk).1.trans ht.1, ht.2.trans (bounds k hk).2.1⟩
  have cs : ContinuousOn (ambientSpeed I G α) (Icc (0:ℝ) 1) :=
    Real.continuous_sqrt.comp_continuousOn (cg.comp_continuousOn
      (ambientVelocity_continuousOn_interval I α 0 1 (by norm_num) reg))
  constructor
  · intro k hk
    exact (timedSmoothReparam_sameLengthAndLeg I G cg (U k) α (τ k) (τ (k+1))
      (bounds k hk).2.2 (fun t ht => reg t (sub k hk ht)) (inside k hk)).2.2.2
  · have h := intervalIntegral.sum_integral_adjacent_intervals (n := n+1) (a := τ)
      (f := ambientSpeed I G α) (μ := volume) (fun k hk =>
        (cs.mono (sub k (Nat.le_of_lt_succ hk))).intervalIntegrable_of_Icc
          (bounds k (Nat.le_of_lt_succ hk)).2.2.le)
    simpa [h0,h1] using h
#print axioms physical_fragment_exact_costs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

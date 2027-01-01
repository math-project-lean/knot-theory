import Curve710AutomaticChordLength
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
 theorem finite_interval_length_budget (F : ℝ → ℝ) (τ L : ℕ → ℝ) (n : ℕ) (ε : ℝ)
    (hint : ∀ k<n,IntervalIntegrable F volume (τ k) (τ (k+1)))
    (bound : ∀ k<n,L k≤(∫ t in τ k..τ (k+1),F t)+ε*(τ (k+1)-τ k)) :
    (∑ k∈Finset.range n,L k)≤(∫ t in τ 0..τ n,F t)+ε*(τ n-τ 0) := by
  have h := Finset.sum_le_sum (fun k hk=>bound k (Finset.mem_range.mp hk))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_range_sub,
    intervalIntegral.sum_integral_adjacent_intervals hint] at h
  exact h
 theorem ambientPathLength_finite_chain
    {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (U : Set M) (p : ℕ → M) (L : ℕ → ℝ) (n : ℕ)
    (legs : ∀ k≤n,ambientPathLength I G U (p k) (p (k+1)) (L k)) :
    ambientPathLength I G U (p 0) (p (n+1)) (∑ k∈Finset.range (n+1),L k) := by
  induction n with
  | zero => simpa using legs 0 (by omega)
  | succ n ih =>
      have prev := ih (fun k hk=>legs k (by omega))
      simpa [Finset.sum_range_succ] using prev.join (legs (n+1) (by omega))
#print axioms finite_interval_length_budget
#print axioms ambientPathLength_finite_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03LocalGeodesic
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
theorem continuous_geodesic_family {m : ℕ} (g : MetricCoeff m) (z : Coord m × Coord m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) z.1)
    (hn : (g z.1).det ≠ 0) :
    ∃ r > 0, ∃ ε > 0, ∃ F : (Coord m × Coord m) × ℝ → Coord m × Coord m,
      ContinuousOn F (Metric.closedBall z r ×ˢ Icc (-ε) ε) ∧
      ∀ x ∈ Metric.closedBall z r, F (x,0) = x ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => F (x,s)) (spray g (F (x,t))) t := by
  obtain ⟨ε,hε,a,r,L,K,hr,h⟩ := IsPicardLindelof.of_contDiffAt_one
    ((spray_contDiffAt g z hs hn).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp))
  obtain ⟨F,hF,hC⟩ := (h 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add, sub_zero, add_zero] at hF hC
  refine ⟨(r : ℝ), by exact_mod_cast hr, ε,hε,F,hC,?_⟩
  intro x hx
  obtain ⟨h0,hD⟩ := hF x hx
  exact ⟨h0,fun t ht => (hD t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
#print axioms continuous_geodesic_family
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03

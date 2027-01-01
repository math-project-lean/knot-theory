import Outgoing726GlobalActualTwoSided
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapPuncturedDensity
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledCompact SourceCapFilledHausdorff
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem outgoing726_actual_global_length_sequence (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (pos : ∀ z v,v≠0 → 0<g z v v)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (a b : CapFilledCarrier x d n)
    (ha : a∉range (capBranchInclusion x d n)) (hb : b∉range (capBranchInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∀ l : ℝ, ambientPathLength (𝓡∂ 4) g U a b l →
    ∃ L : ℕ → ℝ,
      (∀ j,ambientPathLength (𝓡∂ 4) g ((U : Set _) ∩ (range (capBranchInclusion x d n))ᶜ) a b (L j)) ∧
      (∀ j,|L j-l|<1/((j:ℝ)+1)) ∧ Tendsto L atTop (𝓝 l) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg l path
  have h (j : ℕ) := outgoing726_actual_global_twoSided x d n hn g pos U a b ha hb cg l path
    (1/((j:ℝ)+1)) (by positivity)
  choose L paths bd using h
  refine ⟨L,paths,bd,?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have hn : ∀ᶠ j : ℕ in atTop, (1:ℝ)/((j:ℝ)+1)<ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hn
  refine ⟨N,?_⟩
  intro j hj
  rw [Real.dist_eq]
  exact (bd j).trans (hN j hj)
#print axioms outgoing726_actual_global_length_sequence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01UnitInward
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109

/-- The Euclidean flow is produced, never an input. Extension of the native
halfspace field is a separate obligation; this theorem does not assert it. -/
theorem supportedEuclideanFlow_exists
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (v : E → E) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∃ Φ : E → ℝ → E,
      ContDiff ℝ ∞ (fun p : E × ℝ => Φ p.1 p.2) ∧
      (∀ y, Φ y 0 = y) ∧
      (∀ y t s, Φ y (t + s) = Φ (Φ y t) s) ∧
      (∀ y t, HasDerivAt (Φ y) (v (Φ y t)) t) := by
  obtain ⟨K, hK⟩ := hv.lipschitzWith_of_hasCompactSupport hc (by simp)
  exact ⟨ODE.globalSolution v hK,
    SourceNormedSmoothFlow.globalSolution_contDiff v hK hv,
    ODE.globalSolution_zero v hK, ODE.globalSolution_add v hK,
    ODE.hasDerivAt_globalSolution v hK⟩

/-- Compactness produces one time window for every starting point of K.
The only flow used is the explicitly constructed globalSolution. -/
theorem supportedEuclideanFlow_uniform_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (v : E → E) {L : NNReal} (hL : LipschitzWith L v)
    (hv : ContDiff ℝ ∞ v) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, ∀ t : ℝ, |t| < ε →
      ODE.globalSolution v hL y t ∈ U := by
  let Φ : E × ℝ → E := fun p => ODE.globalSolution v hL p.1 p.2
  have hΦ : Continuous Φ :=
    (SourceNormedSmoothFlow.globalSolution_contDiff v hL hv).continuous
  have hprod : IsCompact (K ×ˢ ({0} : Set ℝ)) := hK.prod isCompact_singleton
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ Φ ⁻¹' U := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have ht0 : t = 0 := ht
    subst t
    change ODE.globalSolution v hL y 0 ∈ U
    rw [ODE.globalSolution_zero]
    exact hKU hy
  obtain ⟨ε,hε,hroom⟩ := hprod.exists_thickening_subset_open (hU.preimage hΦ) hsub
  refine ⟨ε,hε,?_⟩
  intro y hy t ht
  change (y,t) ∈ Φ ⁻¹' U
  apply hroom
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(y,0), ⟨hy,rfl⟩, ?_⟩
  simpa only [Prod.dist_eq, dist_self, dist_zero_right, Real.norm_eq_abs,
    max_eq_right (abs_nonneg t)] using ht

#print axioms supportedEuclideanFlow_exists
#print axioms supportedEuclideanFlow_uniform_time
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

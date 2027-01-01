import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteFlow
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- One genuine joint starting-point/time box for the produced finite-order
Euclidean flow. No family of N-dependent boxes is intersected. -/
theorem finiteGlobalFlow_local_box
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (v : E → E) {K : NNReal} (hK : LipschitzWith K v)
    (hv : ContDiff ℝ 1 v) {q : E} {U : Set E} (hU : IsOpen U) (hq : q ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, dist y q < δ → ∀ t : ℝ, |t| < δ →
      ODE.globalSolution v hK y t ∈ U := by
  let Φ : E × ℝ → E := fun z => ODE.globalSolution v hK z.1 z.2
  have hΦ : Continuous Φ := (globalSolution_contDiff_finiteOrder v hK (n := 1) le_rfl hv).continuous
  have hopen : IsOpen (Φ ⁻¹' U) := hU.preimage hΦ
  have hzero : (q,0) ∈ Φ ⁻¹' U := by
    change ODE.globalSolution v hK q 0 ∈ U
    rw [ODE.globalSolution_zero]
    exact hq
  obtain ⟨δ,hδ,hroom⟩ := Metric.isOpen_iff.mp hopen (q,0) hzero
  refine ⟨δ,hδ,?_⟩
  intro y hy t ht
  change (y,t) ∈ Φ ⁻¹' U
  apply hroom
  change dist (y,t) (q,0) < δ
  simpa only [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,max_lt_iff] using And.intro hy ht

#print axioms finiteGlobalFlow_local_box
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ReverseFlowComparison
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Smoothness on ANY signed-time family of actual trajectories remaining
in a fixed compact positive tube. In particular this covers the genuine
backward trajectories used in the explicit native collar inverse. -/
theorem fixedFlow_smoothOn_of_signed_compact_extensions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (v : E → E) {K : NNReal} (hv : LipschitzWith K v)
    (C : Set E) (P : Set (E × ℝ))
    (hstay : ∀ z ∈ P, ∀ s ∈ Set.Icc (min 0 z.2) (max 0 z.2),
      ODE.globalSolution v hv z.1 s ∈ C)
    (hext : ∀ N : ℕ, 1 ≤ N → ∃ w : E → E, ∃ L : NNReal,
      ∃ hw : LipschitzWith L w,
        ContDiff ℝ (N : WithTop ℕ∞) w ∧ Set.EqOn w v C) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => ODE.globalSolution v hv z.1 z.2) P := by
  intro z hz
  apply contDiffWithinAt_infty.mpr
  intro N
  obtain ⟨w,L,hw,hwN,heq⟩ := hext (N+1) (by omega)
  have hflow := globalSolution_contDiff_finiteOrder w hw
    (n := (N+1 : ℕ)) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hwN
  have hmatch : Set.EqOn (fun z : E × ℝ => ODE.globalSolution v hv z.1 z.2)
      (fun z => ODE.globalSolution w hw z.1 z.2) P :=
    fun a ha => globalFlow_eq_of_same_on_trajectory v w hv hw a.1 a.2 C heq (hstay a ha)
  have hnear : (fun z : E × ℝ => ODE.globalSolution v hv z.1 z.2)
      =ᶠ[nhdsWithin z P] (fun z => ODE.globalSolution w hw z.1 z.2) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact hmatch ha
  have hh := hflow.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hnear (hmatch hz)
  exact hh.of_le (by exact_mod_cast Nat.le_succ N)

#print axioms fixedFlow_smoothOn_of_signed_compact_extensions
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

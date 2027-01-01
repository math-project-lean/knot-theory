import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FlowComparison
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Comparison on a fixed positive compact tube gives weak C-infinity of the
SAME flow throughout the fixed positive-time box. Finite-order extensions
need not agree on any common negative neighborhood. -/
theorem fixedFlow_smoothOn_of_compact_extensions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (v : E → E) {K : NNReal} (hv : LipschitzWith K v)
    (C S : Set E) (δ : ℝ)
    (hstay : ∀ y ∈ S, ∀ t ∈ Set.Ico 0 δ, ODE.globalSolution v hv y t ∈ C)
    (hext : ∀ N : ℕ, 1 ≤ N → ∃ w : E → E, ∃ L : NNReal,
      ∃ hw : LipschitzWith L w,
        ContDiff ℝ (N : WithTop ℕ∞) w ∧ Set.EqOn w v C) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => ODE.globalSolution v hv z.1 z.2) (S ×ˢ Set.Ico 0 δ) := by
  intro z hz
  apply contDiffWithinAt_infty.mpr
  intro N
  obtain ⟨w,L,hw,hwN,heq⟩ := hext (N+1) (by omega)
  have hflow := globalSolution_contDiff_finiteOrder w hw
    (n := (N+1 : ℕ)) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hwN
  have hmatch : Set.EqOn (fun z : E × ℝ => ODE.globalSolution v hv z.1 z.2)
      (fun z => ODE.globalSolution w hw z.1 z.2) (S ×ˢ Set.Ico 0 δ) := by
    intro a ha
    have hh := globalFlow_eq_of_agree_along w v hw hv a.1 a.2 (by
      intro s hs
      exact (heq (hstay a.1 ha.1 s ⟨hs.1,lt_trans hs.2 ha.2.2⟩)).symm)
    exact (hh ⟨ha.2.1,le_rfl⟩).symm
  have hnear : (fun z : E × ℝ => ODE.globalSolution v hv z.1 z.2)
      =ᶠ[nhdsWithin z (S ×ˢ Set.Ico 0 δ)]
      (fun z => ODE.globalSolution w hw z.1 z.2) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact hmatch ha
  have hh := hflow.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hnear (hmatch hz)
  exact hh.of_le (by exact_mod_cast Nat.le_succ N)

#print axioms fixedFlow_smoothOn_of_compact_extensions
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

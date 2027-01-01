import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039DenseGraphLemmas

theorem graphClosure_fst_dense {E X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (j : E → X) (a : E → Y) (hd : DenseRange j) :
    Dense (Prod.fst '' closure (Set.range (fun s => (j s,a s)))) := by
  have hs : Set.range j ⊆ Prod.fst '' closure (Set.range (fun s => (j s,a s))) := by
    rintro _ ⟨s,rfl⟩
    exact ⟨(j s,a s),subset_closure (mem_range_self s),rfl⟩
  intro x
  exact closure_mono hs (hd x)

theorem continuousLinear_ext_of_dense {E X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : E → X) (hd : DenseRange j) (F G : X →L[ℝ] Y)
    (h : ∀ s, F (j s) = G (j s)) : F = G := by
  apply ContinuousLinearMap.ext
  intro x
  have hs : Set.range j ⊆ {x | F x = G x} := by
    rintro _ ⟨s,rfl⟩
    exact h s
  exact closure_minimal hs (isClosed_eq F.continuous G.continuous) (hd x)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039DenseGraphLemmas

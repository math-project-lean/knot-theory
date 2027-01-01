import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06FilledCollarProjection
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable (S : TopologicalSpace.Opens N) (f : S → M) (b₀ : M)
def totalizeOpen (y : N) : M := by
  classical
  exact if hy : y ∈ S then f ⟨y,hy⟩ else b₀
theorem totalizeOpen_value (y : S) : totalizeOpen S f b₀ y.val = f y := by
  classical
  simp [totalizeOpen,y.property]
theorem totalizeOpen_local (hf : ContMDiff J I ∞ f) : ContMDiffOn J I ∞ (totalizeOpen S f b₀) S := by
  intro y hy
  let a : S := ⟨y,hy⟩
  have he : (fun z : S => totalizeOpen S f b₀ z.val) = f := funext (totalizeOpen_value S f b₀)
  have h : ContMDiffAt J I ∞ (fun z : S => totalizeOpen S f b₀ z.val) a := by rw [he]; exact hf a
  exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt
#print axioms totalizeOpen_local
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06

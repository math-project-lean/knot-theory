import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeSmoothWeight
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem native_smoothPartition_decompose {ι : Type*} [Fintype ι] (k : ℕ)
    (w : ι → M → ℝ) (hw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (w i))
    (hOne : ∀ p, ∑ i, w i p = 1) (a : NativeSmooth (M := M) I k) :
    (∑ i, smoothWeight I k (w i) (hw i) a) = a := by
  apply Subtype.ext
  funext p
  simp only [Submodule.coe_sum, Finset.sum_apply]
  let A : E [⋀^Fin k]→L[ℝ] ℂ := a.val p
  change (∑ i, w i p • A) = A
  rw [← Finset.sum_smul, hOne p, one_smul]

#print axioms native_smoothPartition_decompose
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

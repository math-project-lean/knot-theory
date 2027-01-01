import KnotHolonomy.ContractRevision20261109.SourceCapFilledChartedSpace
import TauCeti.AlgebraicTopology.Cohomology.Relative
noncomputable section
set_option autoImplicit false
open CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
def weightPush {a b : ℕ} (f : Fin a → Fin b) : (Fin a → ℝ) →L[ℝ] (Fin b → ℝ) :=
  ContinuousLinearMap.pi (fun j => ∑ i : Fin a, if f i = j then
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a => ℝ) i) else 0)
theorem weightPush_onSimplex {a b : ℕ} (f : Fin a → Fin b) (w : StdSimplex ℝ (Fin a)) :
    weightPush f (fun i => w.weights i) = fun j => (StdSimplex.map f w).weights j := by
  funext j
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [weightPush,ContinuousLinearMap.pi_apply,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = j <;> simp [h,Finsupp.single_apply]
#print axioms weightPush_onSimplex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual

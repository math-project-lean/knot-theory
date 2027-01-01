import AD011013SmoothPrecompose
import AD011013NativeLifts
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
/-- Every vertex lies in the actual closed standard simplex; no derivative data. -/
def affineSimplex {a b : ℕ} (v : Fin a → StdSimplex ℝ (Fin b))
    (w : StdSimplex ℝ (Fin a)) : StdSimplex ℝ (Fin b) where
  weights := ∑ i, w.weights i • (v i).weights
  nonneg := by
    intro j
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (w.weights_nonneg i) ((v i).weights_nonneg j))
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hv (i : Fin a) : ∑ j, (v i).weights j = 1 := by
      have h := (v i).total
      rw [Finsupp.sum_fintype _ _ (by intro j; rfl)] at h
      exact h
    simp_rw [hv,mul_one]
    have h := w.total
    rw [Finsupp.sum_fintype _ _ (by intro j; rfl)] at h
    exact h

def affineWeights {a b : ℕ} (v : Fin a → StdSimplex ℝ (Fin b)) :
    (Fin a → ℝ) →L[ℝ] (Fin b → ℝ) :=
  ContinuousLinearMap.pi (fun j => ∑ i : Fin a,
    (v i).weights j • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin a => ℝ) i))

theorem affineWeights_onSimplex {a b : ℕ} (v : Fin a → StdSimplex ℝ (Fin b))
    (w : StdSimplex ℝ (Fin a)) :
    affineWeights v (fun i => w.weights i) = fun j => (affineSimplex v w).weights j := by
  funext j
  simp [affineWeights,affineSimplex,Finsupp.finsetSum_apply,mul_comm]
#print axioms affineSimplex
#print axioms affineWeights_onSimplex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013

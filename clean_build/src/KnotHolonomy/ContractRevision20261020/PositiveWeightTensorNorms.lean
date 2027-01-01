import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricIdentities
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Exact original weighted-tensor norm identities in the actual metric frame and
actual fiber inner product. Rank two retains all ordered pairs of directions.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

theorem actualWeightedTensor_norm_sq {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (q : M) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) a q‖ ^ 2 =
      ∑ index : Fin p → Fin n, ‖a q (fun j => metricFrame g q (index j))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [CovariantWeakSobolev.weightedTensor, PiLp.toLp_apply, one_mul,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro index hi
  exact actualMetricFiberCoefficient_norm_sq F basis q _

theorem actualWeightedOneTensor_norm_sq
    (a : Tensor (n := n) (V := V) 1) (q : M) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) a q‖ ^ 2 =
      ∑ i : Fin n, ‖a q ![metricFrame g q i]‖ ^ 2 := by
  rw [actualWeightedTensor_norm_sq]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
  intro index
  have hv : (fun j : Fin 1 => metricFrame g q (index j)) =
      ![metricFrame g q (index 0)] := by
    ext j
    fin_cases j
    rfl
  rw [hv]
  rfl

theorem actualWeightedTwoTensor_norm_sq
    (a : Tensor (n := n) (V := V) 2) (q : M) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) a q‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ‖a q ![metricFrame g q i, metricFrame g q j]‖ ^ 2 := by
  rw [actualWeightedTensor_norm_sq]
  have he := Fintype.sum_equiv (finTwoArrowEquiv (Fin n))
    (fun index : Fin 2 → Fin n => ‖a q (fun j => metricFrame g q (index j))‖ ^ 2)
    (fun index : Fin n × Fin n => ‖a q ![metricFrame g q index.1, metricFrame g q index.2]‖ ^ 2)
    (by
      intro index
      have hv : (fun j : Fin 2 => metricFrame g q (index j)) =
          ![metricFrame g q (index 0), metricFrame g q (index 1)] := by
        ext j
        fin_cases j <;> rfl
      rw [hv]
      rfl)
  simpa only [Fintype.sum_prod_type] using he

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates


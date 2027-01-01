import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricGram
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Actual inverse-Gram frame bases and the original metric fiber coefficient
isomorphism. These identify the existing pointwise tensors, without replacing
the native metric, bundle, completion, graph, or physical realization relation. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

def actualMetricBasis (g : SmoothMetric (n := n) M) (q : M) :
    Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
  (actualTangentBasis q).map
    (Matrix.toLinearEquiv (actualTangentBasis q) (CFC.sqrt (metricGram g q))⁻¹
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.isUnit_nonsing_inv_iff.mpr (actualMetricGram_sqrt_isUnit g q))))

theorem actualMetricBasis_apply (g : SmoothMetric (n := n) M) (q : M) (i : Fin n) :
    actualMetricBasis g q i = metricFrame g q i := by
  unfold actualMetricBasis
  rw [Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]
  simp only [actualTangentBasis_apply, metricFrame]

theorem tensor_eq_of_metricFrame_eq {V : M → Type*}
    [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
    (g : SmoothMetric (n := n) M) (q : M) {p : ℕ}
    (a c : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q))
    (h : ∀ index : Fin p → Fin n,
      a (fun j => metricFrame g q (index j)) = c (fun j => metricFrame g q (index j))) : a = c := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => actualMetricBasis g q)
  intro index
  simpa only [actualMetricBasis_apply, ContinuousMultilinearMap.coe_coe] using h index

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

def actualMetricFiberEquiv (q : M) : V q ≃ₗ[ℝ] (Fin r → ℝ) :=
  (fiberCoordinates F (V := V) q).toLinearEquiv.trans
    (b.equivFun.trans (Matrix.toLinearEquiv' (CFC.sqrt (fiberGram F (V := V) b q))
      (actualFiberGram_sqrt_isUnit F (V := V) b q).invertible))

theorem actualMetricFiberEquiv_apply (q : M) (v : V q) (i : Fin r) :
    actualMetricFiberEquiv F b q v i = metricFiberCoefficient F b q v i := by
  rfl

theorem actualMetricFiberCoefficient_surjective (q : M) :
    Function.Surjective (fun v : V q => metricFiberCoefficient F b q v) := by
  intro c
  obtain ⟨v, hv⟩ := (actualMetricFiberEquiv F (V := V) b q).surjective c
  refine ⟨v, ?_⟩
  simpa only [funext_iff, actualMetricFiberEquiv_apply] using congrFun hv

theorem actualWeightedTensor_injective (g : SmoothMetric (n := n) M) (p : ℕ)
    (weight : M → ℝ) (hw : ∀ q, weight q ≠ 0) :
    Function.Injective (CovariantWeakSobolev.weightedTensor F g b weight
      (p := p) (V := V)) := by
  intro a c h
  funext q
  apply tensor_eq_of_metricFrame_eq g q (a q) (c q)
  intro index
  apply actualMetricFiberCoefficient_injective F b q
  funext i
  have hi := congrArg (fun t => (t q) (index,i)) h
  change weight q * metricFiberCoefficient F b q (a q (fun j => metricFrame g q (index j))) i =
    weight q * metricFiberCoefficient F b q (c q (fun j => metricFrame g q (index j))) i at hi
  exact mul_left_cancel₀ (hw q) hi

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

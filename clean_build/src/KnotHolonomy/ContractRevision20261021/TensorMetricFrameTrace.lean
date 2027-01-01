import KnotHolonomy.ContractRevision20261021.TensorReconstruction
import KnotHolonomy.ContractRevision20261021.MetricTensorTraceBasis

/-! SOURCE ONLY. Resource decomposition of the exact original E21
coordinate operations. Public namespace, theorem statements and
proof bodies in this block are unchanged. No old-coordinate
measurability or global operator conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The original intrinsic trace has the diagonal formula in the new
orthonormal basis. This statement is purely pointwise and holds for rough T. -/
theorem nativeTrace_in_revised_metricFrame {p : ℕ}
    (T : CovariantSobolev.Tensor (n := n) (V := V) (p+2)) (q : M)
    (v : Fin p → TangentSpace (𝓡 n) q) :
    nativeTensorTraceLast g T q v =
      ∑ i : Fin n, T q (Fin.snoc (Fin.snoc v
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame
          F g (V := V) q i))
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame
          F g (V := V) q i)) := by
  have hb : ∀ i j : Fin n,
      g.tensor q (metricBasis F g (V := V) q i)
        (metricBasis F g (V := V) q j) = if i = j then 1 else 0 := by
    intro i j
    simpa only [metricBasis_apply] using
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame_orthonormal
        F g (V := V) q i j
  simpa only [metricBasis_apply] using
    KnotHolonomy.ContractRevision20261021.MetricTensorTraceBasis.nativeTrace_in_orthonormal_basis
      g T q (metricBasis F g (V := V) q) hb v

#print axioms nativeTrace_in_revised_metricFrame

end KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations

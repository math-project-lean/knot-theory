import KnotHolonomy.ContractRevision20261021.TensorTraceCoefficient
import KnotHolonomy.ContractRevision20261021.TensorReindexCoefficients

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
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLp
open KnotHolonomy.ContractRevision20261020.NativeTensorReindexLp

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

variable [MeasurableSpace M] (μ : Measure M)

theorem weightedTensor_trace_aestronglyMeasurable {p : ℕ}
    (T : CovariantSobolev.Tensor (n := n) (V := V) (p+2))
    (weight : M → ℝ)
    (hT : AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        F g b weight T) μ) :
    AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        F g b weight (nativeTensorTraceLast g T)) μ := by
  have heq :
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
          F g b weight (nativeTensorTraceLast g T) =
        nativeTraceCoefficient n r p ∘
          KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
            F g b weight T := funext (weightedTensor_trace_coefficient F g b T weight)
  rw [heq]
  exact (nativeTraceCoefficient_continuous n r p).comp_aestronglyMeasurable hT

#print axioms weightedTensor_trace_aestronglyMeasurable

theorem weightedJet_reindex_aestronglyMeasurable
    (A : CovariantDerivative (𝓡 n) F V) {p s : ℕ} (e : Fin p ≃ Fin s)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (weight : M → ℝ) (j : ℕ)
    (hT : AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        F g A b weight T j) μ) :
    AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        F g A b weight (nativeTensorReindex e T) j) μ := by
  have heq :
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          F g A b weight (nativeTensorReindex e T) j =
        nativeReindexCoefficient n r (nativeJetReindex e j) ∘
          KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            F g A b weight T j :=
    funext (weightedJet_reindex_coefficient F g b A e T weight j)
  rw [heq]
  exact (nativeReindexCoefficient_continuous n r (nativeJetReindex e j)).comp_aestronglyMeasurable hT

#print axioms weightedJet_reindex_aestronglyMeasurable
end KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations

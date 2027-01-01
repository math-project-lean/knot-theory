import KnotHolonomy.ContractRevision20261021.TensorReconstruction
import KnotHolonomy.ContractRevision20261020.NativeTensorReindexLp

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
open KnotHolonomy.ContractRevision20261020.NativeTensorReindexLp

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem weightedJet_reindex_coefficient
    (A : CovariantDerivative (𝓡 n) F V) {p s : ℕ} (e : Fin p ≃ Fin s)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (weight : M → ℝ) (j : ℕ) (q : M) :
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      F g A b weight (nativeTensorReindex e T) j q =
      nativeReindexCoefficient n r (nativeJetReindex e j)
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          F g A b weight T j q) := by
  apply PiLp.ext
  rintro ⟨index, out⟩
  simp only [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet,
    nativeReindexCoefficient, PiLp.toLp_apply, nativeJetAt_reindex]

#print axioms weightedJet_reindex_coefficient

theorem weightedTensor_reindex_coefficient {p s : ℕ} (e : Fin p ≃ Fin s)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (weight : M → ℝ) (q : M) :
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      F g b weight (nativeTensorReindex e T) q =
      nativeReindexCoefficient n r e
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
          F g b weight T q) := by
  apply PiLp.ext
  rintro ⟨index, out⟩
  rfl

#print axioms weightedTensor_reindex_coefficient

end KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations

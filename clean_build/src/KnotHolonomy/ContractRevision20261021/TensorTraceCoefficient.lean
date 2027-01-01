import KnotHolonomy.ContractRevision20261021.TensorMetricFrameTrace
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLp

/-! SOURCE ONLY. The public trace coefficient equation is unchanged.
A private literal point-evaluation lemma separates coefficient reduction from
the finite contraction proof. The previous explicit-definition attempt is
preserved with its timeout receipt. No old-coordinate vector measurability,
global operator, or proof of the whole contract is assumed. -/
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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- Only the literal finite coefficient evaluation; no selected chart is
differentiated and no old-coordinate vector equality is used. -/
private theorem weightedTensor_apply_coordinates {p : ℕ}
    (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (weight : M → ℝ) (q : M) (index : Fin p → Fin n) (out : Fin r) :
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      F g b weight T q (index, out) =
      weight q * metricFiberCoefficient (n := n) F b q
        (T q (fun j => KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame
          F g (V := V) q (index j))) out := rfl

/-- A fixed coefficient contraction, including the exact same scalar weight. -/
theorem weightedTensor_trace_coefficient {p : ℕ}
    (T : CovariantSobolev.Tensor (n := n) (V := V) (p+2))
    (weight : M → ℝ) (q : M) :
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      F g b weight (nativeTensorTraceLast g T) q =
      nativeTraceCoefficient n r p
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
          F g b weight T q) := by
  classical
  apply PiLp.ext
  rintro ⟨index, out⟩
  simp only [nativeTraceCoefficient, PiLp.toLp_apply, weightedTensor_apply_coordinates]
  simp_rw [← metricFiberEquiv_apply (n := n) F b]
  rw [nativeTrace_in_revised_metricFrame (n := n) (V := V) F g T q,
    map_sum, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [nativeTrace_snoc_map]

#print axioms weightedTensor_trace_coefficient

end KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations

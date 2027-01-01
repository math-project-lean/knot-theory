import KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates

/-!
The literal physical tensor trace in any actual orthonormal tangent basis.
This finite-dimensional identity separates the Gram-matrix calculation from
the construction of the Borel selected actual basis. Its later application
uses that very basis and does not replace any physical tensor or metric.

SOURCE ONLY until the exact source and fresh all-owned audit pass.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.MetricTensorTraceBasis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  (g : SmoothMetric (n := n) M)

theorem nativeTrace_in_orthonormal_basis {p : ℕ}
    (T : CovariantSobolev.Tensor (n := n) (V := V) (p+2)) (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (hb : ∀ i j : Fin n, g.tensor q (b i) (b j) = if i = j then 1 else 0)
    (v : Fin p → TangentSpace (𝓡 n) q) :
    nativeTensorTraceLast g T q v =
      ∑ i : Fin n, T q (Fin.snoc (Fin.snoc v (b i)) (b i)) := by
  classical
  have hGram : (actualMetricBilinear g q).toMatrix b =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply]
    exact hb i j
  rw [nativeTensorTraceLast_in_basis g T q b v, hGram, inv_one]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

#print axioms nativeTrace_in_orthonormal_basis
end KnotHolonomy.ContractRevision20261021.MetricTensorTraceBasis

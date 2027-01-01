import KnotHolonomy.ContractRevision20261020.NativeIntrinsicTensorNorm

/-! The scalar original rank-two norm in one fixed original chart. The
point-dependent preferred-frame selector is eliminated by exact algebra. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeCovariantCalculus
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The actual inverse derivative of one fixed original chart, bundled as
its genuine tangent basis only on that chart's own target. -/
def actualFixedChartTangentBasis (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm z)) := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hx : (extChartAt (𝓡 n) a).symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) a).map_target hz
  exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (e.continuousLinearEquivAt ℝ ((extChartAt (𝓡 n) a).symm z) hx).symm.toLinearEquiv

theorem actualFixedChartTangentBasis_apply (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i : Fin n) :
    actualFixedChartTangentBasis a z hz i = chartFrame a z i := by
  unfold actualFixedChartTangentBasis
  rw [Module.Basis.map_apply]
  change ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a).continuousLinearEquivAt
    ℝ ((extChartAt (𝓡 n) a).symm z) _).symm (EuclideanSpace.basisFun (Fin n) ℝ i) = _
  rw [Trivialization.symm_continuousLinearEquivAt_eq,
    ← chartFrame_eq_native_symmL a z hz i]

theorem actualFixedChartTangentBasis_gram (g : SmoothMetric (n := n) M)
    (a : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    (actualMetricBilinear g ((extChartAt (𝓡 n) a).symm z)).toMatrix
      (actualFixedChartTangentBasis a z hz) = chartMetric g a z := by
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, actualFixedChartTangentBasis_apply]
  rfl

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

/-- Exact scalar identity in the fixed chart, using the SAME original tensor
and actual inverse metric. In particular it requires no preferred-array
measurability premise. -/
theorem actualWeightedTwoTensor_norm_sq_fixedChart
    (T : Tensor (n := n) (V := V) 2) (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T
        ((extChartAt (𝓡 n) a).symm z)‖ ^ 2 =
      ∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ k : Fin n,
        (chartMetric g a z)⁻¹ j l * ((chartMetric g a z)⁻¹ i k *
          ⟪T ((extChartAt (𝓡 n) a).symm z) ![chartFrame a z i, chartFrame a z j],
            T ((extChartAt (𝓡 n) a).symm z) ![chartFrame a z k, chartFrame a z l]⟫_ℝ) := by
  simpa only [actualFixedChartTangentBasis_gram, actualFixedChartTangentBasis_apply] using
    actualWeightedTwoTensor_norm_sq_in_basis g F basis T ((extChartAt (𝓡 n) a).symm z)
      (actualFixedChartTangentBasis a z hz)

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

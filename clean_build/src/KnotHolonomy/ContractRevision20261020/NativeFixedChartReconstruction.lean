import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorReconstruction

/-! For each fixed ORIGINAL manifold/bundle chart and each fixed point, its
literal tensor coefficient depends continuously on the literal metric-weighted
array through the ORIGINAL tensor reconstruction. This is a pointwise fact;
no measurable or continuous choice of preferred moving frames is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The reconstruction recovers the same original tensor, on every fiber. -/
theorem nativeMetricReconstruction_inverse {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (x : M) :
    actualTensorFromMetricCoefficients F (V := V) g b x p
      (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a x) = a x := by
  apply tensor_eq_of_metricFrame_eq g x
  intro index
  rw [actualTensorFromMetricCoefficients_frame]
  apply (actualMetricFiberEquiv F (V := V) b x).injective
  rw [LinearEquiv.apply_symm_apply]
  funext out
  change 1 * metricFiberCoefficient F b x
    (a x (fun j => metricFrame g x (index j))) out =
    metricFiberCoefficient F b x (a x (fun j => metricFrame g x (index j))) out
  exact one_mul _

/-- Evaluation of the original reconstruction at fixed original tangent
vectors is continuous in the finite metric coefficient array. -/
theorem nativeMetricReconstruction_evaluation_continuous
    (x : M) (p : ℕ) (v : Fin p → TangentSpace (𝓡 n) x) :
    Continuous (fun c : EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) =>
      actualTensorFromMetricCoefficients F (V := V) g b x p c v) := by
  classical
  simp only [actualTensorFromMetricCoefficients, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  apply continuous_finsetSum
  intro index hindex
  apply continuous_const.smul
  exact (actualMetricFiberEquiv F (V := V) b x).symm.toLinearMap.toContinuousLinearMap.continuous.comp
    (continuous_pi (fun out => PiLp.continuous_apply 2
      (fun _ : (Fin p → Fin n) × Fin r => ℝ) (index, out)))

/-- A literal fixed-chart coefficient of the reconstruction is continuous
at every point of the actual common chart domain. -/
theorem nativeFixedChartReconstruction_continuous
    (q : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) q)
    {p : ℕ} (index : Fin p → Fin n) (out : Fin r) :
    Continuous (fun c : EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) =>
      b.repr ((trivializationAt F V q)
        ⟨(extChartAt (𝓡 n) q).symm z,
          actualTensorFromMetricCoefficients F (V := V) g b ((extChartAt (𝓡 n) q).symm z) p c
            (fun j => chartFrame q z (index j))⟩).2 out) := by
  letI : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have hrec := nativeMetricReconstruction_evaluation_continuous F (V := V) g b
    ((extChartAt (𝓡 n) q).symm z) p (fun j => chartFrame q z (index j))
  have he := ((trivializationAt F V q).continuousLinearEquivAt ℝ
    ((extChartAt (𝓡 n) q).symm z) hz.2).continuous
  exact (b.coord out).toContinuousLinearMap.continuous.comp (he.comp hrec)

/-- Original weighted-array convergence at a point implies convergence of
every original fixed-chart tensor coefficient at that same point. -/
theorem nativeFixedChartCoefficient_tendsto_of_weightedTensor {p : ℕ}
    {ι : Type*} {l : Filter ι}
    (sequence : ι → Tensor (n := n) (V := V) p) (a : Tensor (n := n) (V := V) p)
    (q : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) q)
    (index : Fin p → Fin n) (out : Fin r)
    (hconv : Tendsto
      (fun N => CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
        (sequence N) ((extChartAt (𝓡 n) q).symm z)) l
      (𝓝 (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a
        ((extChartAt (𝓡 n) q).symm z)))) :
    Tendsto (fun N => tensorCoefficient F b (sequence N) q index out z) l
      (𝓝 (tensorCoefficient F b a q index out z)) := by
  have h := ((nativeFixedChartReconstruction_continuous F g b q z hz index out).tendsto
    (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a
      ((extChartAt (𝓡 n) q).symm z))).comp hconv
  simpa only [Function.comp_def, nativeMetricReconstruction_inverse, tensorCoefficient] using h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

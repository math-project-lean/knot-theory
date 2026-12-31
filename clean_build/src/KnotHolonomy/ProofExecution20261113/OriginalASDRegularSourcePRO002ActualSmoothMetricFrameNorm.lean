import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualMetricFrameNorm

noncomputable section
open Set Function Bundle
open scoped Manifold BigOperators ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualSmoothMetricFrameNorm
universe u v w

/-- The original CFC norm identity under precisely smooth, rather than
analytic, manifold and bundle instances. The pointwise Gram-to-basis proof
is reused unchanged; the parent CFC identity is invoked directly. -/
theorem original_smooth_tensor_readout_norm_is_the_same_actual_frame_sum
    {n r p : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M]
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type w} [∀ q, NormedAddCommGroup (V q)]
    [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    (g : SmoothMetric M) (q : M) (bF : Module.Basis (Fin r) ℝ F)
    (f : Fin n → TangentSpace (𝓡 n) q)
    (hf : ∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q)) :
    ‖CFCMetricReadout.originalTensorReadout F g q bF T‖ ^ 2 =
      ∑ a : Fin p → Fin n, ‖T (fun j => f (a j))‖ ^ 2 := by
  obtain ⟨b, hb⟩ :=
    OriginalASDRegularSourcePRO002ActualMetricFrameNorm.actual_metric_frame_has_its_same_physical_orthonormal_basis g q f hf
  rw [CFCMetricReadout.originalTensorReadout_norm_sq F g q bF b T]
  apply Finset.sum_congr rfl
  intro a _
  change ‖T (fun j => PhysicalTangentMetric.PhysicalTangent.toNative g q (b (a j)))‖ ^ 2 = _
  exact congrArg (fun z => ‖T z‖ ^ 2) (funext fun j => hb (a j))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualSmoothMetricFrameNorm

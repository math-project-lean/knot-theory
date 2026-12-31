import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.TensorHSBasisChange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Set Function Bundle
open scoped Manifold BigOperators
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualMetricFrameNorm
universe u v w

/-- A full native frame orthonormal for the literal original metric is the
same orthonormal basis in its physical tangent fiber. This is pointwise and
makes no measurability or orientation assertion about the chosen frame. -/
theorem actual_metric_frame_has_its_same_physical_orthonormal_basis
    {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (g : SmoothMetric M) (q : M)
    (f : Fin n → TangentSpace (𝓡 n) q)
    (hf : ∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (PhysicalTangentMetric.PhysicalTangent g q),
      ∀ i, PhysicalTangentMetric.PhysicalTangent.toNative g q (b i) = f i := by
  classical
  let tn := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let v := fun i => tn.symm (f i)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g]
    change g.tensor q (tn (tn.symm (f i))) (tn (tn.symm (f j))) = _
    rw [tn.apply_symm_apply, tn.apply_symm_apply]
    exact hf i j
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv.linearIndependent.span_eq_top_of_card_eq_finrank'
      (PhysicalTensorReadout.physical_finrank g q).symm
  let b := OrthonormalBasis.mk hv hsp.ge
  refine ⟨b, fun i => ?_⟩
  change tn (b i) = f i
  have hb : b i = tn.symm (f i) :=
    congrFun (OrthonormalBasis.coe_mk hv hsp.ge) i
  rw [hb, tn.apply_symm_apply]

/-- Exact all-rank original CFC norm on any full native metric frame.
Only its pointwise Gram identity is needed; no preferred-frame transition
measurability and no right-inverse consequence is invoked. -/
theorem original_tensor_readout_norm_is_the_same_actual_frame_sum
    {n r p : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) (↑⊤) M]
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type w} [∀ q, NormedAddCommGroup (V q)]
    [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle (↑⊤) F V (𝓡 n)]
    (g : SmoothMetric M) (q : M) (bF : Module.Basis (Fin r) ℝ F)
    (f : Fin n → TangentSpace (𝓡 n) q)
    (hf : ∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q)) :
    ‖CFCMetricReadout.originalTensorReadout F g q bF T‖ ^ 2 =
      ∑ a : Fin p → Fin n, ‖T (fun j => f (a j))‖ ^ 2 := by
  obtain ⟨b, hb⟩ := actual_metric_frame_has_its_same_physical_orthonormal_basis g q f hf
  rw [CFCMetricReadout.originalTensorReadout_norm_sq F g q bF b T]
  apply Finset.sum_congr rfl
  intro a _
  change ‖T (fun j => PhysicalTangentMetric.PhysicalTangent.toNative g q (b (a j)))‖ ^ 2 = _
  exact congrArg (fun z => ‖T z‖ ^ 2) (funext fun j => hb (a j))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualMetricFrameNorm

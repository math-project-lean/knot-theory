import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeOrderAndCompactCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationCoreRows

universe u

/-- Returning the actual normalized physical rows through the unchanged low
target gives an element of the original CoreGraph, with its very same input
core witness, variation, exterior two-form, and physical representatives. -/
theorem same_physical_rows_and_same_target_read_supply_actual_core_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (φ : ASDGeometry.Complement S.completion → ℝ) (hpos : ∀ q, 0 < φ q)
      (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
      (r0 : ASDAdjoint.CovariantTensor S.bundle 0)
      (r2 : ASDAdjoint.CovariantTensor S.bundle 2)
      (F : ASDClosedGraph.TwoForm S.bundle)
      (y : ASDLinearization.TargetSpace S.measure 1),
      y ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 →
      ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
        S.measure S.reference S.nativeAdjoint a
        (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 φ b) F →
      (∀ᵐ q ∂S.measure, ∀ s : S.bundle.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (r0 q 0) s =
          ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
            S.reference S.nativeAdjoint a
            (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint 1 φ b) q s) →
      (∀ᵐ q ∂S.measure, r2 q =
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap) →
      ((fun q => WithLp.toLp 2
          ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)) =ᵐ[S.measure]
        fun q => WithLp.toLp 2
          ((φ q)⁻¹ • CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (r0 q),
          (φ q)⁻¹ • CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (r2 q))) →
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 1 b, y) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 φ a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro φ hpos a b r0 r2 F y hy hExterior hDiv hSD hRead
  let u0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 :=
    ⟨(WithLp.ofLp y).1, actual_original_target_scalar_jet_mem_sobolev_set S 1 y hy⟩
  let u2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 :=
    ⟨(WithLp.ofLp y).2, actual_original_target_two_form_jet_mem_sobolev_set S 1 y hy⟩
  refine ⟨b, u0, u2, r0, r2, F, rfl, rfl, hy, ?_, ?_, hExterior, ?_, hSD⟩
  · change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) r0 q) =ᵐ[S.measure]
      fun q => φ q • (WithLp.ofLp y).1 0 q
    filter_upwards [hRead] with q hq
    have h0 := congrArg (fun z => (WithLp.ofLp z).1) hq
    change (WithLp.ofLp y).1 0 q = (φ q)⁻¹ •
      CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (r0 q) at h0
    rw [h0, smul_smul, mul_inv_cancel₀ (ne_of_gt (hpos q)), one_smul]
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]
  · change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) r2 q) =ᵐ[S.measure]
      fun q => φ q • (WithLp.ofLp y).2 0 q
    filter_upwards [hRead] with q hq
    have h2 := congrArg (fun z => (WithLp.ofLp z).2) hq
    change (WithLp.ofLp y).2 0 q = (φ q)⁻¹ •
      CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (r2 q) at h2
    rw [h2, smul_smul, mul_inv_cancel₀ (ne_of_gt (hpos q)), one_smul]
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]
  · filter_upwards [hDiv] with q hq
    intro s
    have he : (fun i : Fin 0 => (Fin.elim0 i : TangentSpace (𝓡 4) q)) = 0 :=
      Subsingleton.elim _ _
    simpa only [he] using hq s

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationCoreRows

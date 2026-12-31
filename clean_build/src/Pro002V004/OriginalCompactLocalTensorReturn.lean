import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalCompactLocalTensorReturn
universe u

/-- Local native evaluations and support inside the same open region give
exactly the original global SmoothTensor predicate. The extension is zero
near every point outside the compact support. -/
theorem same_compact_local_native_tensor_is_original_smooth
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (U : Set P), IsOpen U →
      ∀ (L : Set P), IsCompact L → L ⊆ U → (∀ q ∉ L, T q = 0) →
      (∀ (O : Set P), IsOpen O → O ⊆ U →
        ∀ (V : Fin p → CovariantSobolev.VectorField (n := 4) (M := P)),
        (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun q => (⟨q,V j q⟩ : TangentBundle (𝓡 4) P)) O) →
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
          (fun q => (⟨q,T q (fun j => V j q)⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) O) →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P p T U hU L hL hLU hZero hLocal
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations
    S.bundle S.adjoint T).mpr
  intro O hO V hV q hq
  by_cases hqU : q ∈ U
  · have hLocalAt := hLocal (O ∩ U) (hO.inter hU) Set.inter_subset_right V
      (fun j => (hV j).mono Set.inter_subset_left) q ⟨hq,hqU⟩
    exact (hLocalAt.contMDiffAt ((hO.inter hU).mem_nhds ⟨hq,hqU⟩)).contMDiffWithinAt
  · have hqL : q ∉ L := fun h => hqU (hLU h)
    have hNear : ∀ᶠ x in 𝓝 q, x ∉ L := hL.isClosed.isOpen_compl.mem_nhds hqL
    have hEq : (fun x => (⟨x,T x (fun j => V j x)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) =ᶠ[𝓝 q]
        (fun x => (⟨x,(0 : ASDAdjoint.Fiber S.bundle x)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) := by
      filter_upwards [hNear] with x hx
      rw [hZero x hx]
      rfl
    exact ((Bundle.contMDiff_zeroSection (𝕜 := ℝ) (IB := 𝓡 4)
      (F := ASDAdjoint.AdjointModel) (E := ASDAdjoint.Fiber S.bundle) q).congr_of_eventuallyEq
        hEq).contMDiffWithinAt

/-- The same ActualSourceFrameReads and the original compact return admit a
locally smooth compact tensor into every original native core order. -/
theorem actual_source_frames_admit_every_same_locally_smooth_compact_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    ∀ (p k : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (U : Set P), IsOpen U →
      ∀ (L : Set P), IsCompact L → L ⊆ U → (∀ q ∉ L, T q = 0) →
      (∀ (O : Set P), IsOpen O → O ⊆ U →
        ∀ (V : Fin p → CovariantSobolev.VectorField (n := 4) (M := P)),
        (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun q => (⟨q,V j q⟩ : TangentBundle (𝓡 4) P)) O) →
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
          (fun q => (⟨q,T q (fun j => V j q)⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) O) →
      ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k, b.val.val = T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro P p k T U hU L hL hLU hZero hLocal
  exact actual_source_frames_return_every_same_compact_smooth_native_tensor
    S hFrame hGeom hν p k T
      (same_compact_local_native_tensor_is_original_smooth S p T U hU L hL hLU hZero hLocal)
      L hL hZero

end Pro002V004.OriginalCompactLocalTensorReturn

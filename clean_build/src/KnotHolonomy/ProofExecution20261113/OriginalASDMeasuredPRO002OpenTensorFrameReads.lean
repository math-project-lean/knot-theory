import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OpenTensorFixedCoefficients

noncomputable section
open Set Function MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LocalTensorFrameReads
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open private measurable_on_countable_open_cover from
  KnotHolonomy.ProofExecution20261113.OriginalASDSelectedJetFramesGiveTheActualDenseTargetInclusion

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OpenTensorFrameReads
universe u

/-- Local native tensor smoothness on the actual open physical region gives
Borel measurability of the same selected CFC read on that region. The tensor
outside the region is unrestricted; no smooth zero extension is assumed. -/
theorem actual_frames_measure_the_same_tensor_smooth_on_its_open_region
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (U : TopologicalSpace.Opens (ASDGeometry.Complement S.completion))
      (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      (∀ (O : TopologicalSpace.Opens (ASDGeometry.Complement S.completion)),
        (O : Set (ASDGeometry.Complement S.completion)) ⊆
          (U : Set (ASDGeometry.Complement S.completion)) →
        ∀ Y : Fin p → CovariantSobolev.VectorField (n := 4)
          (M := ASDGeometry.Complement S.completion),
        (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun q => (⟨q,Y j q⟩ : TangentBundle (𝓡 4)
            (ASDGeometry.Complement S.completion))) (O : Set _) ) →
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
          (fun q => (⟨q,T q (fun j => Y j q)⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) (O : Set _)) →
      Measurable (fun q : U =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q.val ASDDomains.coefficientBasis (T q.val)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  let F := ASDAdjoint.AdjointModel
  let Z := Model 4
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace F := borel _
  letI : BorelSpace F := ⟨rfl⟩
  intro U p T hEval
  let eF (a : U) := trivializationAt F (ASDAdjoint.Fiber S.bundle) a.val
  let eT (a : U) := trivializationAt Z (TangentSpace (𝓡 4) (M := P)) a.val
  let V (a : U) : Set U := {q | q.val ∈ (eF a).baseSet ∩ (eT a).baseSet}
  have hOpen (a : U) : IsOpen (V a) :=
    ((eF a).open_baseSet.inter (eT a).open_baseSet).preimage continuous_subtype_val
  have hCover (a : U) : a ∈ V a :=
    ⟨mem_baseSet_trivializationAt _ _ a.val,mem_baseSet_trivializationAt _ _ a.val⟩
  apply measurable_on_countable_open_cover V hOpen hCover
  intro a
  let W : TopologicalSpace.Opens P :=
    ⟨(U : Set P) ∩ ((eF a).baseSet ∩ (eT a).baseSet),
      U.isOpen.inter ((eF a).open_baseSet.inter (eT a).open_baseSet)⟩
  have hWU : (W : Set P) ⊆ (U : Set P) := fun _ h => h.1
  have hWB : (W : Set P) ⊆ (eF a).baseSet ∩ (eT a).baseSet := fun _ h => h.2
  have hFixed (σ : Fin p → Fin 4) : Measurable (fun q : W =>
      ((eF a) (⟨q.val,T q.val (fun j =>
        (eT a).symmL ℝ q.val (EuclideanSpace.basisFun (Fin 4) ℝ (σ j)))⟩ :
          TotalSpace F (ASDAdjoint.Fiber S.bundle))).2) :=
    OriginalASDMeasuredPRO002OpenTensorFixedCoefficients.same_native_open_tensor_has_measurable_fixed_trivialization_coefficients
        S a.val W p T hWB (hEval W hWU) σ
  have hWRead : Measurable (fun q : W =>
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q.val ASDDomains.coefficientBasis (T q.val)) :=
    actual_frames_measure_the_same_local_tensor_from_its_fixed_coefficients
      S hFrame a.val (W : Set P) hWB p T hFixed
  trace "V004_OPEN_TENSOR_FIXED_COEFFICIENTS_COMPLETE"
  have hInto : Measurable (fun q : V a =>
      (⟨q.val.val,⟨q.val.property,q.property⟩⟩ : W)) :=
    Measurable.subtype_mk
      (p := fun q : P => q ∈ (W : Set P))
      (f := fun q : V a => q.val.val)
      (h := fun q => ⟨q.val.property,q.property⟩)
      (measurable_subtype_coe.comp measurable_subtype_coe)
  trace "V004_OPEN_TENSOR_SUBTYPE_MEASURABILITY_COMPLETE"
  change Measurable (fun q : V a =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q.val.val ASDDomains.coefficientBasis (T q.val.val))
  simpa only [Function.comp_def] using hWRead.comp hInto

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OpenTensorFrameReads

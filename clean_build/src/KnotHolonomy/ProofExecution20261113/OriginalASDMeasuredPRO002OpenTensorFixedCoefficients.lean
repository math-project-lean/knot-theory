import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LocalTensorFrameReads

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
set_option maxHeartbeats 3600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OpenTensorFixedCoefficients
universe u

/-- Native smooth evaluation on the given open region is enough for the
coefficients in the fixed original bundle trivializations to be measurable.
This isolates the native smooth-evaluation proof from the later Borel cover
argument; it does not choose or replace the actual measured CFC frame. -/
theorem same_native_open_tensor_has_measurable_fixed_trivialization_coefficients
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    let F := ASDAdjoint.AdjointModel
    let Z := Model 4
    letI : MeasurableSpace P := borel P
    letI : MeasurableSpace F := borel F
    ∀ (a : P) (W : TopologicalSpace.Opens P) (p : ℕ)
      (T : ASDAdjoint.CovariantTensor S.bundle p),
      let eF := trivializationAt F (ASDAdjoint.Fiber S.bundle) a
      let eT := trivializationAt Z (TangentSpace (𝓡 4) (M := P)) a
      (W : Set P) ⊆ eF.baseSet ∩ eT.baseSet →
      (∀ Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := P),
        (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun q => (⟨q,Y j q⟩ : TangentBundle (𝓡 4) P)) (W : Set P)) →
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
          (fun q => (⟨q,T q (fun j => Y j q)⟩ :
            TotalSpace F (ASDAdjoint.Fiber S.bundle))) (W : Set P)) →
      ∀ sigma : Fin p → Fin 4,
        Measurable (fun q : W =>
          (eF (⟨q.val,T q.val (fun j => eT.symmL ℝ q.val
            (EuclideanSpace.basisFun (Fin 4) ℝ (sigma j)))⟩ :
              TotalSpace F (ASDAdjoint.Fiber S.bundle))).2) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P F Z
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  intro a W p T eF eT hW hEval sigma
  let Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := P) := fun j q =>
    eT.symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ (sigma j))
  have hY (j : Fin p) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,Y j q⟩ : TangentBundle (𝓡 4) P)) (W : Set P) :=
    (original_fixed_tangent_model_field_smooth_on a
      (EuclideanSpace.basisFun (Fin 4) ℝ (sigma j))).mono (fun q hq => (hW hq).2)
  have hNative := hEval Y hY
  have hNativeContinuous : Continuous (fun q : W =>
      (⟨q.val,T q.val (fun j => Y j q.val)⟩ :
        TotalSpace F (ASDAdjoint.Fiber S.bundle))) :=
    continuousOn_iff_continuous_restrict.mp hNative.continuousOn
  have hRead : Continuous (fun q : W =>
      eF (⟨q.val,T q.val (fun j => Y j q.val)⟩ :
        TotalSpace F (ASDAdjoint.Fiber S.bundle))) :=
    eF.continuousOn.comp_continuous hNativeContinuous
      (fun q => eF.mem_source.mpr (hW q.property).1)
  exact hRead.snd.measurable

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OpenTensorFixedCoefficients

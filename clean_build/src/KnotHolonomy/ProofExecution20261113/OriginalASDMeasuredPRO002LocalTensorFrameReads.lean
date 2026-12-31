import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedJetFramesGiveTheActualDenseTargetInclusion
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

noncomputable section
open Set Function MeasureTheory Bundle Manifold Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
open scoped Topology Manifold ContDiff BigOperators MatrixOrder
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open private fixed_tangent_expansion from
  KnotHolonomy.ProofExecution20261113.OriginalASDSelectedJetFramesGiveTheActualDenseTargetInclusion

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LocalTensorFrameReads
universe u

/-- On one fixed native bundle patch, measurable native tensor coefficients
give the original selected CFC tensor read. Every transition is one of the
four actual-frame maps of the given Raw. The result applies to local dual
tensor columns without pretending that their zero extensions are smooth. -/
theorem actual_frames_measure_the_same_local_tensor_from_its_fixed_coefficients
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    letI : MeasurableSpace ASDAdjoint.AdjointModel := borel _
    ∀ (a : ASDGeometry.Complement S.completion)
      (V : Set (ASDGeometry.Complement S.completion)),
      V ⊆ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet ∩
        (trivializationAt (Model 4)
          (TangentSpace (𝓡 4) (M := ASDGeometry.Complement S.completion)) a).baseSet →
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      (∀ σ : Fin p → Fin 4,
        Measurable (fun q : V =>
          ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a)
            (⟨q.val,T q.val (fun j =>
              (trivializationAt (Model 4)
                (TangentSpace (𝓡 4) (M := ASDGeometry.Complement S.completion)) a).symmL
                  ℝ q.val (EuclideanSpace.basisFun (Fin 4) ℝ (σ j)))⟩ :
                TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2)) →
      Measurable (fun q : V =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q.val ASDDomains.coefficientBasis (T q.val)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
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
  letI : MeasurableSpace (F →L[ℝ] F) := borel _
  letI : BorelSpace (F →L[ℝ] F) := ⟨rfl⟩
  letI : MeasurableSpace (Z →L[ℝ] Z) := borel _
  letI : BorelSpace (Z →L[ℝ] Z) := ⟨rfl⟩
  letI : MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
    originalRealFourMatrixMeasurableSpace
  intro a V hV p T hFixed
  let eF := trivializationAt F (ASDAdjoint.Fiber S.bundle) a
  let eT := trivializationAt Z (TangentSpace (𝓡 4) (M := P)) a
  let cF : P → F →L[ℝ] F := fun q =>
    ((trivializationAt F (ASDAdjoint.Fiber S.bundle) q).continuousLinearMapAt ℝ q).comp
      (eF.symmL ℝ q)
  let cT : P → Z →L[ℝ] Z := fun q =>
    (eT.continuousLinearMapAt ℝ q).comp
      ((trivializationAt Z (TangentSpace (𝓡 4) (M := P)) q).symmL ℝ q)
  let W : P → Fin 4 → Fin 4 → ℝ := fun q i j =>
    ∑ l : Fin 4, ((CFC.sqrt (CovariantSobolev.metricGram S.metricData.metric q))⁻¹) l i *
      (cT q (EuclideanSpace.basisFun (Fin 4) ℝ l)).ofLp j
  let Y (q : P) (j : Fin 4) := eT.symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ j)
  let fixed (σ : Fin p → Fin 4) (q : V) : F :=
    (eF (⟨q.val,T q.val (fun j => Y q.val (σ j))⟩ :
      TotalSpace F (ASDAdjoint.Fiber S.bundle))).2
  have hcF : Measurable cF := (hFrame a).1
  have hcT : Measurable cT := (hFrame a).2.2.2
  have hGram := original_actual_preferred_metric_gram_measurable
    S.metricData.metric (fun x => (hFrame x).2.2.2)
  have hInv : Measurable (fun q : P =>
      (CFC.sqrt (CovariantSobolev.metricGram S.metricData.metric q))⁻¹) :=
    original_real_matrix_nonsingular_inverse_measurable.comp
      (original_real_four_matrix_cfc_sqrt_measurable.comp hGram)
  have hAppT : Continuous (fun z : (Z →L[ℝ] Z) × Z => z.1 z.2) :=
    isBoundedBilinearMap_apply.continuous
  have hAppF : Continuous (fun z : (F →L[ℝ] F) × F => z.1 z.2) :=
    isBoundedBilinearMap_apply.continuous
  have hW (i j : Fin 4) : Measurable (fun q : P => W q i j) := by
    apply Finset.measurable_sum
    intro l hl
    have hv : Measurable (fun q : P => cT q (EuclideanSpace.basisFun (Fin 4) ℝ l)) :=
      hAppT.measurable.comp (hcT.prodMk measurable_const)
    exact ((hInv.eval (a := l)).eval (a := i)).mul
      ((EuclideanSpace.proj j).continuous.measurable.comp hv)
  have hExpanded (q : V) (i : Fin 4) :
      CovariantSobolev.metricFrame S.metricData.metric q.val i =
        ∑ j : Fin 4, W q.val i j • Y q.val j := by
    simpa only [W,Y,cT,eT] using
      fixed_tangent_expansion S.metricData.metric a q.val (hV q.property).2 i
  have hSelected (σ : Fin p → Fin 4) :
      Measurable (fun q : V =>
        CovariantSobolev.fiberCoordinates F q.val (T q.val (fun j => Y q.val (σ j)))) := by
    have h : Measurable (fun q : V => cF q.val (fixed σ q)) := hAppF.measurable.comp
      ((hcF.comp measurable_subtype_coe).prodMk (hFixed σ))
    have he : (fun q : V => cF q.val (fixed σ q)) =
        (fun q : V => CovariantSobolev.fiberCoordinates F q.val
          (T q.val (fun j => Y q.val (σ j)))) := by
      funext q
      dsimp [cF,fixed]
      rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
        (F := F) (E := ASDAdjoint.Fiber S.bundle) ℝ eF (hV q.property).1]
      rw [eF.symmL_continuousLinearMapAt (R := ℝ) (hV q.property).1]
      rw [(trivializationAt F (ASDAdjoint.Fiber S.bundle) q.val).continuousLinearMapAt_apply_of_mem
        ℝ (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber S.bundle) q.val)]
      rfl
    rwa [he] at h
  let colored : V → (Fin p → Fin 4) → F := fun q σ =>
    ∑ τ : Fin p → Fin 4, (∏ j : Fin p, W q.val (σ j) (τ j)) •
      CovariantSobolev.fiberCoordinates F q.val (T q.val (fun j => Y q.val (τ j)))
  have hColored (σ : Fin p → Fin 4) : Measurable (fun q : V => colored q σ) := by
    apply Finset.measurable_sum
    intro τ hτ
    have hProd : Measurable (fun q : V => ∏ j : Fin p, W q.val (σ j) (τ j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact (hW (σ j) (τ j)).comp measurable_subtype_coe
    have hSmul : Continuous (fun z : ℝ × F => z.1 • z.2) :=
      continuous_fst.smul continuous_snd
    exact hSmul.measurable.comp (hProd.prodMk (hSelected τ))
  have hExpansion (q : V) (σ : Fin p → Fin 4) :
      CovariantSobolev.fiberCoordinates F q.val
        (T q.val (fun j => CovariantSobolev.metricFrame S.metricData.metric q.val (σ j))) =
          colored q σ := by
    have hTensor : T q.val (fun j => CovariantSobolev.metricFrame S.metricData.metric q.val (σ j)) =
        ∑ τ : Fin p → Fin 4, (∏ j : Fin p, W q.val (σ j) (τ j)) •
          T q.val (fun j => Y q.val (τ j)) := by
      simp only [hExpanded q]
      rw [show T q.val (fun j => ∑ i : Fin 4, W q.val (σ j) i • Y q.val i) =
        (T q.val).toMultilinearMap
          (fun j => ∑ i : Fin 4, W q.val (σ j) i • Y q.val i) from rfl]
      rw [(T q.val).toMultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun τ _ =>
        (T q.val).toMultilinearMap.map_smul_univ _ _
    rw [hTensor]
    simp only [colored,map_sum,map_smul]
  let C : F ≃L[ℝ] EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) :=
    originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension ASDDomains.coefficientBasis
  have hRead (q : V) :
      CFCMetricReadout.originalTensorReadout F S.metricData.metric q.val
        ASDDomains.coefficientBasis (T q.val) =
      WithLp.toLp 2 (fun a : TensorHSReadout.Index 4 ASDDomains.coefficientDimension p =>
        (C (colored q a.1)).ofLp a.2) := by
    apply PiLp.ext
    rintro ⟨σ,k⟩
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    change (CFCMetricReadout.originalFiberIsometry F q.val ASDDomains.coefficientBasis
      (T q.val (fun j => CovariantSobolev.metricFrame S.metricData.metric q.val (σ j)))).ofLp k = _
    rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC S.bundle S.adjoint]
    rw [hExpansion]
  have hArray : Measurable (fun q : V =>
      fun a : TensorHSReadout.Index 4 ASDDomains.coefficientDimension p =>
        (C (colored q a.1)).ofLp a.2) := by
    apply Measurable.of_eval
    intro a
    exact (EuclideanSpace.proj a.2).continuous.measurable.comp
      (C.continuous.measurable.comp (hColored a.1))
  have hToLp : Measurable (fun q : V => WithLp.toLp 2
      (fun a : TensorHSReadout.Index 4 ASDDomains.coefficientDimension p =>
        (C (colored q a.1)).ofLp a.2)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp hArray
  have he : (fun q : V => CFCMetricReadout.originalTensorReadout F S.metricData.metric
      q.val ASDDomains.coefficientBasis (T q.val)) =
      (fun q : V => WithLp.toLp 2
        (fun a : TensorHSReadout.Index 4 ASDDomains.coefficientDimension p =>
          (C (colored q a.1)).ofLp a.2)) := funext hRead
  rw [he]
  exact hToLp

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LocalTensorFrameReads

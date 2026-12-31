import Pro002V004.OriginalFixedStripNativeFirstRowsAssembly
import Pro002V004.OriginalGlobalAndEndReferenceFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows

section
noncomputable section
open Set Function Bundle Manifold Matrix
open scoped Manifold BigOperators ContDiff InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002HigherNativeTarget
open Pro002V004.OriginalEndActualFirstRows
open Pro002V004.OriginalEndPositiveTargetPairing
open Pro002V004.OriginalEndActualTargetPointIsometry
open Pro002V004.OriginalSignedEndCoefficientAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private tracePart antisymmetricPart cutoffTensor cutoffTensor_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private color_preserves_the_same_principal_rows from
  Pro002V004.OriginalFixedStripNativeFirstRowsAssembly

namespace Pro002V004.OriginalEndLiteralReferenceRead
universe u

/-- The literal time-first principal matrix, with the original cyclic
boundary Hodge order. -/
def principalMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sigma : ℝ) (J : Fin 4 → Fin 4 → E) : PiLp 2 (fun _ : Fin 4 => E) :=
  WithLp.toLp 2 (Fin.cases (∑ i : Fin 4, J i i)
    (fun i : Fin 3 => sigma • (J 0 i.succ - J i.succ 0) +
      (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ -
        J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ)))

/-- Adding the actual temporal logarithmic weight tensor shifts precisely
the same signed cylinder, including its scalar coefficient. -/
theorem same_actual_temporal_weight_tensor_has_the_exact_signed_shift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sigma kappa : ℝ) (hSign : sigma = 1 ∨ sigma = -1)
    (a : PiLp 2 (fun _ : Fin 4 => E)) (J : Fin 4 → Fin 4 → E) :
    principalMatrix sigma (fun i j => J i j + (if i = 0 then kappa else 0) • a j) =
      principalMatrix sigma J + (sigma*kappa) • temporalSignedRead sigma a := by
  have hSquare : sigma * sigma = 1 := by
    rcases hSign with rfl | rfl <;> norm_num
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (∑ j : Fin 4, (J j j + (if j = 0 then kappa else 0) • a j)) =
      (∑ j : Fin 4, J j j) + (sigma*kappa) • (sigma • a 0)
    have hScalar : (sigma*kappa)*sigma = kappa := by
      calc
        (sigma*kappa)*sigma = (sigma*sigma)*kappa := by ring
        _ = kappa := by rw [hSquare,one_mul]
    rw [smul_smul,hScalar,Finset.sum_add_distrib]
    congr 1
    rw [Fin.sum_univ_succ]
    simp
  · change sigma •
        ((J 0 j.succ + (if (0 : Fin 4) = 0 then kappa else 0) • a j.succ) -
          (J j.succ 0 + (if j.succ = 0 then kappa else 0) • a 0)) +
        ((J (SphereIntegration.coneHodgeFirst j).succ (SphereIntegration.coneHodgeSecond j).succ +
          (if (SphereIntegration.coneHodgeFirst j).succ = 0 then kappa else 0) •
            a (SphereIntegration.coneHodgeSecond j).succ) -
        (J (SphereIntegration.coneHodgeSecond j).succ (SphereIntegration.coneHodgeFirst j).succ +
          (if (SphereIntegration.coneHodgeSecond j).succ = 0 then kappa else 0) •
            a (SphereIntegration.coneHodgeFirst j).succ)) =
      (sigma • (J 0 j.succ - J j.succ 0) +
        (J (SphereIntegration.coneHodgeFirst j).succ (SphereIntegration.coneHodgeSecond j).succ -
          J (SphereIntegration.coneHodgeSecond j).succ (SphereIntegration.coneHodgeFirst j).succ)) +
        (sigma*kappa) • a j.succ
    simp only [ite_true,Fin.succ_ne_zero,ite_false,zero_smul,add_zero,
      smul_add,smul_sub,smul_smul]
    abel

/-- The literal actual target-frame read of the same original first-order row.
The scalar sign, both original CFC slot reads, and all sixteen ordered tensor
slots are retained pointwise. -/
theorem the_original_native_first_rows_have_the_same_literal_actual_end_read
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (anchor : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let q := ASDGeometry.endPoint S.completion side p hp
    let frame := actualEndMetricFrame S side p hp anchor
    let sigma := if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1
    let color := AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear S.bundle side q)
    let Scalar := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q)
    let TensorTwo := ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q)
    ∀ (R0 : NativeZeroValue →ₗᵢ[ℝ] EndZero)
      (R2 : NativeTwoValue →ₗᵢ[ℝ] EndTwo),
      (∀ a : Scalar, R0 (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun α => color (a (fun j => frame (α j))))) →
      (∀ a : TensorTwo, R2 (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun α => color (a (fun j => frame (α j))))) →
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 2,
      let J := fun i j : Fin 4 => color (T q ![frame i,frame j])
      pointTargetRead sigma R0 R2
        (nativeFirstRows (preferredOrientationSign S.completion q)
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (T q))) =
      (WithLp.toLp 2 (Fin.cases (∑ i : Fin 4, J i i)
        (fun i : Fin 3 => sigma • (J 0 i.succ - J i.succ 0) +
          (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ -
            J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ))) :
          PiLp 2 (fun _ : Fin 4 => SingularAnalysis.SU2HilbertTrace.HilbertSU2)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro _P q frame sigma color Scalar TensorTwo R0 R2 hR0 hR2 T J
  let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun z =>
    tracePart (CovariantSobolev.tangentFrame z)
      (CovariantSobolev.metricGram S.metricData.metric z)⁻¹ (T z)
  let A : ASDClosedGraph.TwoForm S.bundle := fun z => antisymmetricPart (T z)
  let SD := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric A q
  have hNative := same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S T q
  refine (congrArg (fun v : NativePointRows => pointTargetRead sigma R0 R2 v)
    hNative).trans ?_
  have hR0a := hR0 (tr q)
  have hR2a := hR2 SD.toContinuousMultilinearMap
  have hRead : pointTargetRead sigma R0 R2
      (WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (tr q),
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis SD.toContinuousMultilinearMap)) =
      positiveTargetArrayRead sigma (color ((tr q) ![]))
        (fun i j => color (SD ![frame i,frame j])) := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change -(-(R0 (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (tr q))
          (fun j => Fin.elim0 j))) = -(-(color ((tr q) ![])))
      simp only [neg_neg]
      rw [hR0a]
      change color ((tr q) (fun j : Fin 0 => frame (Fin.elim0 j))) = color ((tr q) ![])
      exact congrArg (fun vs => color ((tr q) vs)) (by funext j; exact Fin.elim0 j)
    · change (2*sigma) • R2 (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis SD.toContinuousMultilinearMap)
          ![0,j.succ] = _
      rw [hR2a]
      change (2*sigma) • color (SD (fun l : Fin 2 => frame (![0,j.succ] l))) =
        (2*sigma) • color (SD ![frame 0,frame j.succ])
      exact congrArg (fun vs => (2*sigma) • color (SD vs))
        (by funext l; fin_cases l <;> rfl)
  refine hRead.trans ?_
  have hRows := same_actual_trace_and_selfdual_exterior_have_the_end_principal_rows
    S hGeom hNu side p ht hp anchor (T q)
  have hColored := color_preserves_the_same_principal_rows color sigma
    ((tr q) ![]) (fun i j => SD ![frame i,frame j])
    (fun i j => T q ![frame i,frame j]) (by
      simpa only [tr,tracePart,ContinuousMultilinearMap.constOfIsEmpty_apply,
        SD,ASDClosedGraph.selfDualPart,A,q,frame,sigma] using hRows)
  convert hColored using 1 <;> rfl

/-- The same normalized first tensor and actual end-frame logarithmic weight
produce the precise original signed reference shift. -/
theorem same_actual_normalized_end_tensor_has_the_prescribed_signed_reference_shift
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (anchor : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let q := ASDGeometry.endPoint S.completion side p hp
    let frame := actualEndMetricFrame S side p hp anchor
    let sigma := if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1
    let color := AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear S.bundle side q)
    let Scalar := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q)
    let TensorTwo := ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q)
    ∀ (R0 : NativeZeroValue →ₗᵢ[ℝ] EndZero)
      (R2 : NativeTwoValue →ₗᵢ[ℝ] EndTwo),
      (∀ a : Scalar, R0 (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun α => color (a (fun j => frame (α j))))) →
      (∀ a : TensorTwo, R2 (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun α => color (a (fun j => frame (α j))))) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (Tb Tn : ASDAdjoint.CovariantTensor S.bundle 2)
      (d : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (kappa : ℝ),
      Tn q = Tb q + cutoffTensor d (a q) →
      (∀ i : Fin 4, d (frame i) = if i = 0 then kappa else 0) →
      pointTargetRead sigma R0 R2
        (nativeFirstRows (preferredOrientationSign S.completion q)
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (Tn q))) =
        principalMatrix sigma (fun i j => color (Tb q ![frame i,frame j])) +
          (sigma*kappa) • temporalSignedRead sigma
            (WithLp.toLp 2 (fun i : Fin 4 => color (a q ![frame i]))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro _P q frame sigma color Scalar TensorTwo R0 R2 hR0 hR2 a Tb Tn d kappa hProduct hDrift
  have hRead := the_original_native_first_rows_have_the_same_literal_actual_end_read
    S hGeom hNu side p ht hp anchor R0 R2 hR0 hR2 Tn
  change pointTargetRead sigma R0 R2
      (nativeFirstRows (preferredOrientationSign S.completion q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (Tn q))) =
      principalMatrix sigma (fun i j => color (Tn q ![frame i,frame j])) at hRead
  rw [hRead]
  have hArray : (fun i j : Fin 4 => color (Tn q ![frame i,frame j])) =
      fun i j : Fin 4 => color (Tb q ![frame i,frame j]) +
        (if i = 0 then kappa else 0) • color (a q ![frame j]) := by
    funext i j
    rw [hProduct]
    change color (Tb q ![frame i,frame j] + cutoffTensor d (a q) ![frame i,frame j]) = _
    rw [cutoffTensor_read,map_add,map_smul,hDrift]
  rw [hArray]
  have hSign : sigma = 1 ∨ sigma = -1 := by
    dsimp only [sigma]
    split_ifs <;> simp
  exact same_actual_temporal_weight_tensor_has_the_exact_signed_shift
    sigma kappa hSign (WithLp.toLp 2 (fun i : Fin 4 => color (a q ![frame i])))
      (fun i j => color (Tb q ![frame i,frame j]))

end Pro002V004.OriginalEndLiteralReferenceRead
end

end -- isolated original source unit

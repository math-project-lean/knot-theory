import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualEndHodgeRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFiniteBasisTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
import Pro002V004.OriginalEndPositiveTargetPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Comap
import Pro002V004.OriginalEndFixedSpatialTimeGerms
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Pro002V004.OriginalSignedEndCoefficientAlgebra

/- Actual fixed-strip proof units, with unchanged original public statements. -/

/- Original namespace unit: OriginalEndActualFirstRows -/
noncomputable section
open Set Function Bundle Manifold Matrix
open scoped Manifold BigOperators InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002ActualMetricFrameNorm
open OriginalASDRegularSourcePRO002HigherFiniteBasisTrace
open OriginalASDMeasuredPRO002ActualEndHodgeRows
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

open private native_trace_on_metricFrame from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace Pro002V004.OriginalEndActualFirstRows
universe u

/-- The same vector-valued metric trace is unchanged between two actual
orthonormal bases. This is the original inverse-Gram contraction identity. -/
theorem same_actual_orthonormal_frames_have_the_same_tensor_trace
    {X F : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommGroup F] [Module ℝ F]
    (b c : OrthonormalBasis (Fin 4) ℝ X)
    (T : MultilinearMap ℝ (fun _ : Fin 2 => X) F) :
    (∑ i : Fin 4, T ![b i,b i]) = ∑ i : Fin 4, T ![c i,c i] := by
  classical
  have hGram : Matrix.gram ℝ c.toBasis = 1 := by
    ext i j
    exact c.inner_eq_ite i j
  have h := same_inverse_gram_contracts_to_the_orthonormal_trace b c.toBasis T
  rw [hGram,inv_one] at h
  simpa [Matrix.one_apply] using h

/-- The original positive scalar trace has its literal diagonal sum in the
actual time-first end frame. No orientation or frame measurability premise
is needed for this pointwise equality. -/
theorem same_original_metric_trace_is_the_actual_end_diagonal
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (anchor : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let q := ASDGeometry.endPoint S.completion side p hp
    let frame := actualEndMetricFrame S side p hp anchor
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) F),
      (∑ i : Fin 4, ∑ j : Fin 4,
        (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
          T ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) =
      ∑ i : Fin 4, T ![frame i,frame i] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q frame F _ _ T
  have hON := same_original_full_end_frame_is_orthonormal S hGeom hNu side p ht hp anchor
  obtain ⟨b,hb⟩ := actual_metric_frame_has_its_same_physical_orthonormal_basis
    S.metricData.metric q frame hON
  let c := CFCMetricReadout.originalMetricONB S.metricData.metric q
  let tn := PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q
  let TP : MultilinearMap ℝ
      (fun _ : Fin 2 => PhysicalTangentMetric.PhysicalTangent S.metricData.metric q) F :=
    T.toMultilinearMap.compLinearMap (fun _ => tn.toLinearMap)
  have hc (i : Fin 4) : tn (c i) = CovariantSobolev.metricFrame S.metricData.metric q i := by
    simp [c,tn,CFCMetricReadout.originalMetricONB_full_value]
  have hTP (x y : PhysicalTangentMetric.PhysicalTangent S.metricData.metric q) :
      TP ![x,y] = T ![tn x,tn y] := by
    change T (fun j : Fin 2 => tn (![x,y] j)) = T ![tn x,tn y]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hTrace := native_trace_on_metricFrame S.completion S.metricData.metric q T
  refine hTrace.trans ?_
  have h := same_actual_orthonormal_frames_have_the_same_tensor_trace c b TP
  have hb' (i : Fin 4) : tn (b i) = frame i := hb i
  simpa only [hTP,hc,hb'] using h

/-- The actual four-dimensional trace and self-dual exterior have exactly
the signed cylinder principal rows. The sign is computed from the original
orientation in the actual frame; its equality to endTimeSign is separate. -/
theorem same_actual_trace_and_selfdual_exterior_have_the_end_principal_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (anchor : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let q := ASDGeometry.endPoint S.completion side p hp
    let frame := actualEndMetricFrame S side p hp anchor
    let sigma := if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) F),
      let J := fun i j : Fin 4 => T ![frame i,frame j]
      let A := antisymmetricPart T
      let SD := (1 / 2 : ℝ) •
        (A + ASDGeometry.hodgeAt S.completion S.metricData.metric q A)
      let tr := ∑ i : Fin 4, ∑ j : Fin 4,
        (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
          T ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]
      (WithLp.toLp 2 (Fin.cases tr
        (fun i : Fin 3 => (2*sigma) • SD ![frame 0,frame i.succ])) :
          PiLp 2 (fun _ : Fin 4 => F)) =
      WithLp.toLp 2 (Fin.cases (∑ i : Fin 4, J i i)
        (fun i : Fin 3 => sigma • (J 0 i.succ - J i.succ 0) +
          (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ -
            J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q frame sigma F _ _ T J A SD tr
  obtain ⟨hSign,_hNonzero,hHodge⟩ :=
    same_actual_end_metric_frame_has_its_physical_signed_hodge_rows S hGeom hNu side p ht hp anchor
  have hSquare : sigma * sigma = 1 := by
    rcases hSign with hs | hs <;> change sigma = _ at hs <;> rw [hs] <;> norm_num
  have hStar (i : Fin 3) : ASDGeometry.hodgeAt S.completion S.metricData.metric q A
      ![frame 0,frame i.succ] = sigma •
        A ![frame (SphereIntegration.coneHodgeFirst i).succ,
          frame (SphereIntegration.coneHodgeSecond i).succ] := by
    fin_cases i
    · exact hHodge A 0
    · exact hHodge A 1
    · exact hHodge A 2
  have hFactor : (2*sigma) * (1 / 2) = sigma := by ring
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact same_original_metric_trace_is_the_actual_end_diagonal S hGeom hNu side p ht hp anchor T
  · change (2*sigma) • ((1 / 2 : ℝ) •
      (A ![frame 0,frame j.succ] +
        ASDGeometry.hodgeAt S.completion S.metricData.metric q A ![frame 0,frame j.succ])) = _
    rw [smul_smul,hFactor,hStar,smul_add,smul_smul,hSquare,one_smul]
    change sigma • (antisymmetricPart T ![frame 0,frame j.succ]) +
      antisymmetricPart T
        ![frame (SphereIntegration.coneHodgeFirst j).succ,
          frame (SphereIntegration.coneHodgeSecond j).succ] = _
    rw [antisymmetricPart_read,antisymmetricPart_read]
    rfl

end Pro002V004.OriginalEndActualFirstRows

end -- enclosing noncomputable section for OriginalEndActualFirstRows

/- Original namespace unit: OriginalEndPrincipalNorm -/
noncomputable section
open Set Function Bundle Manifold Matrix
open scoped Manifold BigOperators ContDiff InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherNativeOrientation
open Pro002V004.OriginalEndActualFirstRows
open Pro002V004.OriginalEndPositiveTargetPairing
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
open private preferredOrientationSign nativeHodgeLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private tracePart antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace Pro002V004.OriginalEndPrincipalNorm
universe u

private theorem color_preserves_the_same_principal_rows
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (color : E →L[ℝ] F) (sigma : ℝ) (tr : E)
    (SD J : Fin 4 → Fin 4 → E)
    (hRows : (WithLp.toLp 2 (Fin.cases tr
        (fun i : Fin 3 => (2*sigma) • SD 0 i.succ)) : PiLp 2 (fun _ : Fin 4 => E)) =
      WithLp.toLp 2 (Fin.cases (∑ i : Fin 4, J i i)
        (fun i : Fin 3 => sigma • (J 0 i.succ - J i.succ 0) +
          (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ -
            J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ)))) :
    positiveTargetArrayRead sigma (color tr) (fun i j => color (SD i j)) =
      WithLp.toLp 2 (Fin.cases (∑ i : Fin 4, color (J i i))
        (fun i : Fin 3 => sigma • (color (J 0 i.succ) - color (J i.succ 0)) +
          (color (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ) -
            color (J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ)))) := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := congrArg (fun v : PiLp 2 (fun _ : Fin 4 => E) => color (v 0)) hRows
    simpa only [positiveTargetArrayRead,scalarFlipArray,
      Pro002V004.OriginalEndOrderedTargetPairing.signedTargetArrayRead,
      PiLp.toLp_apply,Fin.cases_zero,neg_neg,map_sum] using h
  · have h := congrArg (fun v : PiLp 2 (fun _ : Fin 4 => E) => color (v j.succ)) hRows
    simpa only [positiveTargetArrayRead,scalarFlipArray,
      Pro002V004.OriginalEndOrderedTargetPairing.signedTargetArrayRead,
      PiLp.toLp_apply,Fin.cases_succ,map_smul,map_add,map_sub] using h

/-- The actual original native first-row norm is exactly the signed
time-first principal-row norm in the original end frame. The proof keeps
the sixteen ordered two-tensor slots, including their actual factor two. -/
theorem the_original_native_first_rows_have_the_exact_actual_end_principal_norm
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
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 2,
      let J := fun i j : Fin 4 => color (T q ![frame i,frame j])
      ‖nativeFirstRows (preferredOrientationSign S.completion q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q))‖ =
      ‖(WithLp.toLp 2 (Fin.cases (∑ i : Fin 4, J i i)
        (fun i : Fin 3 => sigma • (J 0 i.succ - J i.succ 0) +
          (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ -
            J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ))) :
          PiLp 2 (fun _ : Fin 4 => SingularAnalysis.SU2HilbertTrace.HilbertSU2))‖ := by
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
  intro _P q frame sigma color T J
  let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun z =>
    tracePart (CovariantSobolev.tangentFrame z)
      (CovariantSobolev.metricGram S.metricData.metric z)⁻¹ (T z)
  let A : ASDClosedGraph.TwoForm S.bundle := fun z => antisymmetricPart (T z)
  let SD := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric A q
  let H := nativeHodgeLinear S.completion S.metricData.metric q (ASDAdjoint.Fiber S.bundle q)
  have hHH : H (H (A q)) = A q :=
    original_native_hodge_twice S q (ASDAdjoint.Fiber S.bundle q) (A q)
  have hSD : ASDGeometry.hodgeAt S.completion S.metricData.metric q SD = SD := by
    change H ((1 / 2 : ℝ) • (A q + H (A q))) = (1 / 2 : ℝ) • (A q + H (A q))
    rw [map_smul,map_add,hHH,add_comm]
  have hNorm := (same_actual_positive_end_target_read_preserves_its_original_native_pairing
    S hGeom hNu side p ht hp anchor (tr q) SD hSD).1
  have hNative := same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S T q
  refine (congrArg norm hNative).trans ?_
  refine hNorm.symm.trans (congrArg norm ?_)
  have hRows := same_actual_trace_and_selfdual_exterior_have_the_end_principal_rows
    S hGeom hNu side p ht hp anchor (T q)
  have hColored := color_preserves_the_same_principal_rows color sigma
    ((tr q) ![]) (fun i j => SD ![frame i,frame j])
    (fun i j => T q ![frame i,frame j]) (by
      simpa only [tr,tracePart,ContinuousMultilinearMap.constOfIsEmpty_apply,
        SD,ASDClosedGraph.selfDualPart,A,q,frame,sigma] using hRows)
  convert hColored using 1 <;> rfl

end Pro002V004.OriginalEndPrincipalNorm

end -- enclosing noncomputable section for OriginalEndPrincipalNorm

/- Original namespace unit: OriginalHalfLineTimeDefinitions -/
noncomputable section
open Set MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Pro002V004.OriginalHalfLineCutoffWeakTime

abbrev HalfTime := ↥(Set.Ioi (1 : ℝ))

def halfTimeMeasure : Measure HalfTime :=
  Measure.comap (fun t : HalfTime => (t : ℝ)) volume

def halfTimeCurve (t : HalfTime) (r : ℝ) : HalfTime :=
  if h : 1 < r then ⟨r,h⟩ else t

def literalZeroExtension {B E : Type} [Zero E]
    (f : B × HalfTime → E) (p : B × ℝ) : E :=
  if h : 1 < p.2 then f (p.1,⟨p.2,h⟩) else 0

end Pro002V004.OriginalHalfLineCutoffWeakTime

end

/- Original namespace unit: OriginalEndTimeFirstJetRow -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointNativeDirections
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndRankOneFirstJet
open Pro002Resume.OriginalEndFirstDerivativeEnergy
open Pro002V004.OriginalEndFixedSpatialTimeGerms
open scoped Topology Manifold ContDiff Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open private actual_end_section_time_derivative timeCurveAt timeCurveAt_center
  timeCurveAt_smooth_and_derivative endColorProjection from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives

namespace Pro002V004.OriginalEndTimeFirstJetRow
universe u

private def boundaryTimeCurve {K : Representative}
    (y : KnotHolonomy.Family.KnotComplement.Complement K)
    (tm : ↥Completion.PositiveTime) (r : ℝ) :=
  (y,(timeCurveAt (y.val,tm) r).2)

private theorem boundaryTimeCurve_derivative {K : Representative}
    (y : KnotHolonomy.Family.KnotComplement.Complement K)
    (tm : ↥Completion.PositiveTime) :
    ContMDiffAt 𝓘(ℝ,ℝ) Completion.ambientEndModel ∞ (boundaryTimeCurve y tm) tm.val ∧
      boundaryTimeCurve y tm tm.val = (y,tm) ∧
      mfderiv 𝓘(ℝ,ℝ) Completion.ambientEndModel (boundaryTimeCurve y tm) tm.val 1 = (0,1) := by
  have h := timeCurveAt_smooth_and_derivative (y.val,tm) tm.val tm.property
  have hc := contMDiffAt_snd.comp tm.val h.1
  refine ⟨contMDiffAt_const.prodMk hc,?_,?_⟩
  · exact congrArg (fun p => (y,p.2)) (timeCurveAt_center (y.val,tm))
  · have hd : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
        (fun r => (timeCurveAt (y.val,tm) r).2) tm.val (1 : ℝ) = (1 : ℝ) := by
      change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
        (Prod.snd ∘ timeCurveAt (y.val,tm)) tm.val (1 : ℝ) = (1 : ℝ)
      rw [mfderiv_comp_apply tm.val mdifferentiableAt_snd
        (h.1.mdifferentiableAt (by simp)),mfderiv_snd]
      change (mfderiv 𝓘(ℝ,ℝ) Completion.ambientEndModel
        (timeCurveAt (y.val,tm)) tm.val 1).2 = 1
      rw [h.2]
    change (mfderiv 𝓘(ℝ,ℝ) Completion.ambientEndModel
      (fun r : ℝ => (y,(timeCurveAt (y.val,tm) r).2)) tm.val) (1 : ℝ) = (0,1)
    have hProduct := mfderiv_prodMk
      (I := 𝓘(ℝ,ℝ)) (I' := 𝓡 3) (I'' := 𝓘(ℝ,ℝ))
      (f := fun _ : ℝ => y) (g := fun r : ℝ => (timeCurveAt (y.val,tm) r).2)
      mdifferentiableAt_const (hc.mdifferentiableAt (by simp))
    rw [hProduct,mfderiv_const]
    exact Prod.ext rfl hd

private theorem joint_coefficient_has_actual_time_curve_derivative
    {K : Representative} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : KnotHolonomy.Family.KnotComplement.Complement K × ↥Completion.PositiveTime → F)
    (y : KnotHolonomy.Family.KnotComplement.Complement K) (tm : ↥Completion.PositiveTime)
    (hf : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,F) f (y,tm)) :
    HasDerivAt (f ∘ boundaryTimeCurve y tm)
      (mvfderiv Completion.ambientEndModel f (y,tm) (0,1)) tm.val := by
  obtain ⟨hSmooth,hCenter,hDir⟩ := boundaryTimeCurve_derivative y tm
  have hDiff := hSmooth.mdifferentiableAt (by simp)
  have hComp := hf.comp_of_eq tm.val hDiff hCenter
  have hDerivative := mvfderiv_comp_apply_of_eq tm.val hf hDiff hCenter (1 : ℝ)
  rw [hDir] at hDerivative
  rw [mvfderiv_eq_fderiv] at hDerivative
  change deriv (f ∘ boundaryTimeCurve y tm) tm.val =
    mvfderiv Completion.ambientEndModel f (y,tm) (0,1) at hDerivative
  exact hComp.differentiableAt.hasDerivAt.congr_deriv hDerivative

/-- The same actual joint coefficient has its literal one-dimensional
derivative along the original halfline subtype curve. This supplies the
pointwise derivative premise of the full-cylinder weak-time construction. -/
theorem original_joint_rank_one_coefficients_have_their_literal_halfline_time_derivative
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      ∀ (y : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side))
        (tm : Pro002V004.OriginalHalfLineCutoffWeakTime.HalfTime),
        let pos := fun t : Pro002V004.OriginalHalfLineCutoffWeakTime.HalfTime =>
          (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ :
            ↥Completion.PositiveTime)
        HasDerivAt (fun r => actualEndRankOneCoefficients E side nu z₀ a
          (y,pos (Pro002V004.OriginalHalfLineCutoffWeakTime.halfTimeCurve tm r)))
          (Pro002V004.OriginalEndJointCoefficientDerivatives.actualEndRankOneDirectionalDerivative
            E side nu z₀ a 0 (y,pos tm)) tm.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a ha y tm pos
  let c := actualEndRankOneCoefficients E side nu z₀ a
  have hc := original_rank_one_end_coefficients_are_jointly_smooth E J side hnu z₀ a ha
  have hVector := joint_coefficient_has_actual_time_curve_derivative c y (pos tm)
    ((hc (y,pos tm)).mdifferentiableAt (by simp))
  have hGerm : (fun r => c
      (y,pos (Pro002V004.OriginalHalfLineCutoffWeakTime.halfTimeCurve tm r))) =ᶠ[𝓝 tm.val]
      (c ∘ boundaryTimeCurve y (pos tm)) := by
    filter_upwards [isOpen_Ioi.mem_nhds tm.property] with r hr
    have hr' : 1 < r := hr
    have hr0 : 0 < r := lt_trans (by norm_num) hr
    change c (y,pos (Pro002V004.OriginalHalfLineCutoffWeakTime.halfTimeCurve tm r)) =
      c (boundaryTimeCurve y (pos tm) r)
    simp only [Pro002V004.OriginalHalfLineCutoffWeakTime.halfTimeCurve,
      boundaryTimeCurve,timeCurveAt,dite_eq_left hr',dite_eq_left hr0,pos]
  exact hVector.congr_of_eventuallyEq hGerm

/-- The temporal derivative of every actual rank-one end coefficient is
exactly the temporal-first slot of the same native covariant first tensor.
The original product LC calculation removes the tangent correction, and
the original native end connection supplies the literal color derivative. -/
theorem original_all_four_time_derivatives_are_the_same_native_first_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : (ν : ℝ) ≠ 0) :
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
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime), 1 < tm.val →
      ∀ (y : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side)) (i : Fin 4),
        let q := actualEndSlice S.completion side tm y
        let c := actualEndRankOneCoefficients S.bundle side (ν : ℝ) z₀ a
        (mvfderiv Completion.ambientEndModel c (y,tm) (0,1)) i =
          AdjointModelIdentification.modelIdentification.val
            (originalActualAdjointEndCoefficientLinear S.bundle side q
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val a 1 q
                ![ASDGeometry.endVector S.completion side (y.val,tm)
                    (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1),
                  ASDGeometry.endVector S.completion side (y.val,tm)
                    (actual_boundary_cylinder_is_off_surface S.completion side (y,tm))
                    (actualBoundaryCylinderDirection side (ν : ℝ) z₀ (y,tm) i)])) := by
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
  intro _P a ha side z₀ tm ht y i q c
  obtain ⟨X,Y,hX,hY,hXq,hYgerm,hLC⟩ :=
    original_actual_end_directions_have_global_time_parallel_germs
      S hGeom side z₀ tm ht y i
  let σ : ASDAdjoint.Section S.bundle := fun p => a p (fun _ => Y p)
  have hσ : ASDAdjoint.SmoothSection S.bundle S.adjoint σ :=
    original_smooth_one_form_evaluated_on_global_vector S.bundle S.adjoint a ha Y hY
  have hYq := hYgerm.self_of_nhds
  let R := fun z : ASDAdjoint.Fiber S.bundle q =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side q z)
  let L : TangentSpace (𝓡 4) q →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((originalActualAdjointEndCoefficientLinear S.bundle side q).comp
        ((ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) q)
          (ASDAdjoint.Fiber S.bundle q) (0 : Fin 1)).symm (a q)))
  have hCorrection : R (a q (fun _ =>
      CovariantSobolev.leviCivitaFormula S.metricData.metric Y X q)) = 0 := by
    change L (CovariantSobolev.leviCivitaFormula S.metricData.metric Y X q) = 0
    rw [hLC,map_zero]
  have hJet := (actual_rank_one_first_jet_has_its_same_end_covariant_formula
    S hGeom a ha X Y hX hY side (y.val,tm) ht
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1) hXq).1
  change R (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val a 1 q ![X q,Y q]) =
    boundaryCovariantRead S side σ (y.val,tm)
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1) -
    R (a q (fun _ => CovariantSobolev.leviCivitaFormula S.metricData.metric Y X q)) at hJet
  rw [hCorrection,sub_zero,hXq,hYq] at hJet
  have hNative :=
    OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection.the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
      S hGeom side σ hσ (y.val,tm) ht
        (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1)
  have hSection := actual_end_section_time_derivative S hGeom side σ hσ
    (y.val,tm) tm.val ht (y.val,tm) (timeCurveAt_center (y.val,tm))
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm))
  have hJetDerivative := hSection.2.2.congr_deriv (hNative.2.trans hJet.symm)
  have hCurve := boundaryTimeCurve_derivative y tm
  have hCurveSnd : Tendsto (fun r => (timeCurveAt (y.val,tm) r).2)
      (𝓝 tm.val) (𝓝 tm) := by
    have hc := (contMDiffAt_snd.comp tm.val
      (timeCurveAt_smooth_and_derivative (y.val,tm) tm.val tm.property).1).continuousAt.tendsto
    have hCenter : (timeCurveAt (y.val,tm) tm.val).2 = tm :=
      congrArg Prod.snd (timeCurveAt_center (y.val,tm))
    change Tendsto (fun r : ℝ => (timeCurveAt (y.val,tm) r).2)
      (𝓝 tm.val) (𝓝 ((timeCurveAt (y.val,tm) tm.val).2)) at hc
    rw [hCenter] at hc
    exact hc
  have hGerm : (fun r => c (boundaryTimeCurve y tm r) i) =ᶠ[𝓝 tm.val]
      (fun r => endColorProjection
        (originalActualAdjointEndSection S.bundle side σ (timeCurveAt (y.val,tm) r))) := by
    filter_upwards [hCurveSnd.eventually hYgerm,
      isOpen_Ioi.mem_nhds ht] with r hr hrt
    have hrt0 : 0 < r := lt_trans (by norm_num) hrt
    let t : ↥Completion.PositiveTime := ⟨r,hrt0⟩
    have hCurveEq : timeCurveAt (y.val,tm) r = (y.val,t) := by
      simp only [timeCurveAt,dite_eq_left hrt0]
      rfl
    have hCurveSndEq : (timeCurveAt (y.val,tm) r).2 = t := congrArg Prod.snd hCurveEq
    have hs := actual_end_section_time_derivative S hGeom side σ hσ
      (y.val,tm) r hrt (y.val,t) hCurveEq
        (actual_boundary_cylinder_is_off_surface S.completion side (y,t))
    have hYt : Y (actualEndSlice S.completion side t y) =
        ASDGeometry.endVector S.completion side (y.val,t)
          (actual_boundary_cylinder_is_off_surface S.completion side (y,t))
          (actualBoundaryCylinderDirection side (ν : ℝ) z₀ (y,t) i) := by
      exact (congrArg (fun s : ↥Completion.PositiveTime =>
        Y (actualEndSlice S.completion side s y) =
          ASDGeometry.endVector S.completion side (y.val,s)
            (actual_boundary_cylinder_is_off_surface S.completion side (y,s))
            (actualBoundaryCylinderDirection side (ν : ℝ) z₀ (y,s) i)) hCurveSndEq).mp hr
    have hsValue := hs.2.1
    dsimp only at hsValue
    rw [hsValue]
    change c (y,(timeCurveAt (y.val,tm) r).2) i = _
    rw [hCurveEq]
    change c (y,t) i = AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficient S.bundle side (actualEndSlice S.completion side t y)
        (a (actualEndSlice S.completion side t y) (fun _ => Y (actualEndSlice S.completion side t y))))
    rw [hYt]
    rfl
  have hPhysical := hJetDerivative.congr_of_eventuallyEq hGerm
  have hc := original_rank_one_end_coefficients_are_jointly_smooth
    S.bundle S.adjoint side hν z₀ a ha
  have hVector := joint_coefficient_has_actual_time_curve_derivative c y tm
    ((hc (y,tm)).mdifferentiableAt (by simp))
  have hCoordinate := (PiLp.hasFDerivAt_apply 2 (c (boundaryTimeCurve y tm tm.val)) i).comp_hasDerivAt tm.val hVector
  exact hCoordinate.unique hPhysical

end Pro002V004.OriginalEndTimeFirstJetRow

end -- noncomputable section for OriginalEndTimeFirstJetRow


/- Original namespace unit: OriginalFixedStripNativeTimeRow -/
noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalEndJointCoefficientDerivatives
open Pro002V004.OriginalEndTimeFirstJetRow
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalFixedStripNativeTimeRow

/-- For a literal fixed-strip lift, the existing actual end directional
derivative is exactly the derivative of its one fixed time cutoff. This is
the temporal coefficient used by the already proved native first-jet row;
no coordinate or domain is replaced. -/
theorem a_literal_fixed_strip_lift_has_the_same_cutoff_time_derivative
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) {nu : ℝ} (hNu : nu ≠ 0) (anchor : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let B := KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)
    ∀ (a : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (f : B → SU2OneForm.RealForm) (eta : ℝ → ℝ), ContDiff ℝ ∞ eta →
    ∀ (sigma : ℝ),
      (∀ (p : B × ↥Completion.PositiveTime), 1 < p.2.val →
        actualEndRankOneCoefficients E side nu anchor a p =
          eta p.2.val • temporalSignedRead sigma (f p.1)) →
    ∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
      actualEndRankOneDirectionalDerivative E side nu anchor a 0 (y,tm) =
        deriv eta tm.val • temporalSignedRead sigma (f y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro B a ha f eta hEta sigma hRead y tm ht
  let t : HalfTime := ⟨tm.val,ht⟩
  let pos := fun s : HalfTime =>
    (⟨s.val,lt_trans (show (0 : ℝ) < 1 by norm_num) s.property⟩ :
      ↥Completion.PositiveTime)
  have hActual := original_joint_rank_one_coefficients_have_their_literal_halfline_time_derivative
    E J side hNu anchor a ha y t
  have hGerm :
      (fun r => actualEndRankOneCoefficients E side nu anchor a
        (y,pos (halfTimeCurve t r))) =ᶠ[𝓝 tm.val]
      (fun r => eta r • temporalSignedRead sigma (f y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
    have hr' : 1 < r := hr
    rw [hRead (y,pos (halfTimeCurve t r)) (halfTimeCurve t r).property]
    simp only [halfTimeCurve,dite_eq_left hr',pos]
  have hEtaDerivative : HasDerivAt
      (fun r => eta r • temporalSignedRead sigma (f y))
      (deriv eta tm.val • temporalSignedRead sigma (f y)) tm.val :=
    ((hEta.differentiable (by simp)).differentiableAt.hasDerivAt).smul_const
      (temporalSignedRead sigma (f y))
  have hSame := (hActual.congr_of_eventuallyEq hGerm.symm).unique hEtaDerivative
  exact hSame

/-- The same literal cutoff derivative is the temporal row of the same
native first jet. The actual physical end frame is kept unchanged. -/
theorem a_literal_fixed_strip_lift_has_the_same_native_temporal_first_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : (nu : ℝ) ≠ 0) :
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
    ∀ (side : Bool) (anchor : Circle),
      let B := KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side)
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (f : B → SU2OneForm.RealForm) (eta : ℝ → ℝ), ContDiff ℝ ∞ eta →
    ∀ (sigma : ℝ),
      (∀ (p : B × ↥Completion.PositiveTime), 1 < p.2.val →
        actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor a p =
          eta p.2.val • temporalSignedRead sigma (f p.1)) →
    ∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
      let q := actualEndMap S.completion side (y,tm)
      let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
      let frame := actualEndMetricFrame S side (y.val,tm) hp anchor
      let color := fun z : ASDAdjoint.Fiber S.bundle q =>
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear S.bundle side q z)
      let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val a 1 q
      (WithLp.toLp 2 (fun i : Fin 4 => color (J ![frame 0,frame i])) :
        SU2OneForm.RealForm) = deriv eta tm.val • temporalSignedRead sigma (f y) := by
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
  intro _P side anchor B a ha f eta hEta sigma hRead y tm ht q hp frame color J
  have hTime := a_literal_fixed_strip_lift_has_the_same_cutoff_time_derivative
    S.bundle S.adjoint side hNu anchor a ha f eta hEta sigma hRead y tm ht
  change mvfderiv Completion.ambientEndModel
    (actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor a) (y,tm) (0,1) =
      deriv eta tm.val • temporalSignedRead sigma (f y) at hTime
  have hFrame (i : Fin 4) : frame i =
      ASDGeometry.endVector S.completion side (y.val,tm) hp
        (actualBoundaryCylinderDirection side (nu : ℝ) anchor (y,tm) i) := by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  apply PiLp.ext
  intro i
  have h := original_all_four_time_derivatives_are_the_same_native_first_jet
    S hGeom hNu a ha side anchor tm ht y i
  have hNative : color (J ![frame 0,frame i]) =
      (mvfderiv Completion.ambientEndModel
        (actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor a) (y,tm) (0,1)) i := by
    rw [hFrame 0,hFrame i]
    exact h.symm
  change color (J ![frame 0,frame i]) = _
  rw [hNative,hTime]

end Pro002V004.OriginalFixedStripNativeTimeRow

end -- enclosing noncomputable section for OriginalFixedStripNativeTimeRow

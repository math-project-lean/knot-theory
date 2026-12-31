import Pro002V004.EndTimeSplit20261204V001.U20PhysicalProjectionTransport
import Pro002V004.EndTimeSplit20261204V001.U06ActualTimeCoefficientTransport
import Pro002V004.EndTimeSplit20261204V001.U18AllRankCompletedTimeTransport
import Pro002V004.OriginalEndAuxiliaryFrameTools
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedPhysicalRows

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 4103--4738; declarations and proofs below are unchanged. -/
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open OriginalASDMeasuredPRO002AllRankCompletedTimeChart
open OriginalASDMeasuredPRO002AllRankCompletedTimeTransport
open OriginalASDLinearizationToNativeFredholm
open Pro002V004.OriginalEndActualLogWeight
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open Pro002V004.OriginalEndPhysicalProjectionTransport
open Pro002V004.OriginalEndActualTimeCoefficientTransport
open private tracePart antisymmetricPart cutoffTensor cutoffTensor_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private pointTensorOfReadout readout_pointTensor pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Pro002V004.OriginalEndNativeReferenceTimeRows
universe u

/-- The actual all-rank tensor time pullback preserves the complete native
trace and self-dual exterior row. The input may be any physical two tensor;
no self-duality or prior native-space membership is needed for this
pointwise identity. The literal coefficient identities are supplied by the
same geometric time-map theorem. -/
theorem same_literal_end_time_pullback_keeps_the_original_native_principal_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (side : Bool)
    (p p' : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (ht : 1 < p.2.val) (ht' : 1 < p'.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk))
    (hp' : ASDGeometry.openEndMap (K := K) (d := disk) side p' ∉
      Set.range (Completion.surfaceMap disk)) (anchor : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    let q := ASDGeometry.endPoint S.completion side p hp
    let q' := ASDGeometry.endPoint S.completion side p' hp'
    let frame := actualEndMetricFrame S side p hp anchor
    let frame' := actualEndMetricFrame S side p' hp' anchor
    let val := fun (r : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle r) (z : P) =>
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric z ASDDomains.coefficientBasis (T z)
    ∀ (f : P → P), f q=q' →
      (∀ (r : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle r) (alpha : Fin r → Fin 4),
        originalActualAdjointEndCoefficient S.bundle side q
          (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := r) T q
            (fun j => frame (alpha j))) =
        originalActualAdjointEndCoefficient S.bundle side q'
          (T q' (fun j => frame' (alpha j)))) →
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 2,
      nativeFirstRows (preferredOrientationSign S.completion q)
        (val 2 (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 2) T) q) =
      WithLp.toLp 2
        (sameActualNativePointTimeRead S side f 0 q
          (WithLp.ofLp (nativeFirstRows (preferredOrientationSign S.completion q') (val 2 T q'))).1,
         sameActualNativePointTimeRead S side f 2 q
          (WithLp.ofLp (nativeFirstRows (preferredOrientationSign S.completion q') (val 2 T q'))).2) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P q q' frame frame' val f hPoint hTimeRead T
  let Tpull := originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 2) T
  let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun z =>
    tracePart (CovariantSobolev.tangentFrame z)
      (CovariantSobolev.metricGram S.metricData.metric z)⁻¹ (T z)
  let trPull : ASDAdjoint.CovariantTensor S.bundle 0 := fun z =>
    tracePart (CovariantSobolev.tangentFrame z)
      (CovariantSobolev.metricGram S.metricData.metric z)⁻¹ (Tpull z)
  let SD : ASDAdjoint.CovariantTensor S.bundle 2 := fun z =>
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
      (fun w => antisymmetricPart (T w)) z).toContinuousMultilinearMap
  let SDPull : ASDAdjoint.CovariantTensor S.bundle 2 := fun z =>
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
      (fun w => antisymmetricPart (Tpull w)) z).toContinuousMultilinearMap
  let c := originalActualAdjointEndCoefficientLinear S.bundle side q
  let c' := originalActualAdjointEndCoefficientLinear S.bundle side q'
  have hVec (e : Fin 4 → Model 4) (i j : Fin 4) :
      (fun l : Fin 2 => e (![i,j] l))= ![e i,e j] := by
    funext l
    fin_cases l <;> rfl
  have hJ (i j : Fin 4) : c (Tpull q ![frame i,frame j])=
      c' (T q' ![frame' i,frame' j]) := by
    have h := hTimeRead 2 T ![i,j]
    change c (Tpull q (fun l : Fin 2 => frame (![i,j] l)))=
      c' (T q' (fun l : Fin 2 => frame' (![i,j] l))) at h
    simpa only [hVec] using h
  have hProjection :=
    same_actual_end_coefficients_keep_the_entire_trace_and_selfdual_exterior
      S hGeom hNu side p p' ht ht' hp hp' anchor c c' (Tpull q) (T q') hJ
  have hTrCode : val 0 trPull q=
      val 0 (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 0) tr) q := by
    apply same_actual_end_coefficients_determine_the_original_CFC_value
      S hGeom hNu side p ht hp anchor 0 trPull
        (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 0) tr)
    intro alpha
    have hTr : originalActualAdjointEndCoefficient S.bundle side q
        (trPull q (fun j => frame (alpha j)))=
      originalActualAdjointEndCoefficient S.bundle side q'
        (tr q' (fun j => frame' (alpha j))) := by
      have h := hProjection.1
      change originalActualAdjointEndCoefficient S.bundle side q
        (trPull q (fun j => frame (alpha j)))=
        originalActualAdjointEndCoefficient S.bundle side q'
          (tr q' (fun j => frame' (alpha j))) at h
      exact h
    exact hTr.trans (hTimeRead 0 tr alpha).symm
  have hSDCode : val 2 SDPull q=
      val 2 (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 2) SD) q := by
    apply same_actual_end_coefficients_determine_the_original_CFC_value
      S hGeom hNu side p ht hp anchor 2 SDPull
        (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 2) SD)
    intro alpha
    have hTuple (e : Fin 4 → Model 4) :
        (fun j : Fin 2 => e (alpha j))= ![e (alpha 0),e (alpha 1)] := by
      funext j
      fin_cases j <;> rfl
    have hSD : originalActualAdjointEndCoefficient S.bundle side q
        (SDPull q (fun j => frame (alpha j)))=
      originalActualAdjointEndCoefficient S.bundle side q'
        (SD q' (fun j => frame' (alpha j))) := by
      have h := hProjection.2 (alpha 0) (alpha 1)
      change originalActualAdjointEndCoefficient S.bundle side q
        (SDPull q ![frame (alpha 0),frame (alpha 1)])=
        originalActualAdjointEndCoefficient S.bundle side q'
          (SD q' ![frame' (alpha 0),frame' (alpha 1)]) at h
      simpa only [hTuple] using h
    exact hSD.trans (hTimeRead 2 SD alpha).symm
  have hTrTime : sameActualNativePointTimeRead S side f 0 q (val 0 tr q')=
      val 0 (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 0) tr) q := by
    have hLiteral := same_actual_native_point_time_read_has_its_literal_tensor_value
      S side f 0 tr q
    have hPointCode := congrArg (val 0 tr) hPoint
    exact (congrArg (sameActualNativePointTimeRead S side f 0 q) hPointCode).symm.trans hLiteral
  have hSDTime : sameActualNativePointTimeRead S side f 2 q (val 2 SD q')=
      val 2 (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 2) SD) q := by
    have hLiteral := same_actual_native_point_time_read_has_its_literal_tensor_value
      S side f 2 SD q
    have hPointCode := congrArg (val 2 SD) hPoint
    exact (congrArg (sameActualNativePointTimeRead S side f 2 q) hPointCode).symm.trans hLiteral
  have hNative := same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S Tpull q
  have hNative' := same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S T q'
  change nativeFirstRows (preferredOrientationSign S.completion q) (val 2 Tpull q)=
    WithLp.toLp 2 (val 0 trPull q,val 2 SDPull q) at hNative
  change nativeFirstRows (preferredOrientationSign S.completion q') (val 2 T q')=
    WithLp.toLp 2 (val 0 tr q',val 2 SD q') at hNative'
  refine hNative.trans ?_
  have hPairEq :
      ((val 0 trPull q,val 2 SDPull q) : NativeCoordinate 0 × NativeCoordinate 2)=
        (sameActualNativePointTimeRead S side f 0 q (val 0 tr q'),
          sameActualNativePointTimeRead S side f 2 q (val 2 SD q')) :=
    Prod.ext (hTrCode.trans hTrTime.symm) (hSDCode.trans hSDTime.symm)
  have hPair := congrArg (fun z : NativeCoordinate 0 × NativeCoordinate 2 => WithLp.toLp 2 z)
    hPairEq
  exact hPair.trans (congrArg (fun z : NativePointRows => WithLp.toLp 2
    (sameActualNativePointTimeRead S side f 0 q (WithLp.ofLp z).1,
      sameActualNativePointTimeRead S side f 2 q (WithLp.ofLp z).2)) hNative').symm

/-- The preceding complete principal-row identity is supplied by the
actual time map itself, on every original native point code. In particular,
the caller does not supply a covariance identity or a self-dual range
assumption. -/
theorem same_actual_end_time_map_transports_the_entire_native_principal_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (side : Bool) (shift : ℝ) (hShift : 0 ≤ shift) (f : P → P) (U : Set P),
      IsOpen U → (∀ q∈U,ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q) →
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint S.completion side z hz ∈ U →
        f (ASDGeometry.endPoint S.completion side z hz)=
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement
              S.completion side z hz shift hShift)) →
    ∀ (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
        Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint S.completion side p hp ∈ U → ∀ anchor : Circle,
      let q := ASDGeometry.endPoint S.completion side p hp
      let p' := originalCylinderTimeShift shift hShift p
      let hp' := original_actual_end_time_shift_preserves_complement
        S.completion side p hp shift hShift
      let q' := ASDGeometry.endPoint S.completion side p' hp'
      ∀ v : NativeCoordinate 2,
        nativeFirstRows (preferredOrientationSign S.completion q)
          (sameActualNativePointTimeRead S side f 2 q v)=
        WithLp.toLp 2
          (sameActualNativePointTimeRead S side f 0 q
            (WithLp.ofLp (nativeFirstRows (preferredOrientationSign S.completion q') v)).1,
           sameActualNativePointTimeRead S side f 2 q
            (WithLp.ofLp (nativeFirstRows (preferredOrientationSign S.completion q') v)).2) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P side shift hShift f U hOpen hSmooth hTime p ht hp hU anchor q p' hp' q' v
  have ht' : 1 < p'.2.val := by
    change 1 < p.2.val+shift
    linarith
  have hPoint : f q=q' := hTime p hp hU
  let T : ASDAdjoint.CovariantTensor S.bundle 2 := sameOriginalPointTensorFieldLinear S 2 v
  let val := fun (r : ℕ) (V : ASDAdjoint.CovariantTensor S.bundle r) (z : P) =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric z ASDDomains.coefficientBasis (V z)
  have hValue (z : P) : val 2 T z=v := by
    change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric z ASDDomains.coefficientBasis
        (pointTensorOfReadout S.bundle S.adjoint S.metricData.metric z 2 v)=v
    exact readout_pointTensor S.bundle S.adjoint S.metricData.metric z 2 v
  have hLiteral := same_actual_native_point_time_read_has_its_literal_tensor_value
    S side f 2 T q
  have hPull : sameActualNativePointTimeRead S side f 2 q v=
      val 2 (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 2) T) q :=
    (congrArg (sameActualNativePointTimeRead S side f 2 q) (hValue (f q))).symm.trans hLiteral
  have hNative := same_literal_end_time_pullback_keeps_the_original_native_principal_rows
    S hGeom hNu side p p' ht ht' hp hp' anchor f hPoint
    (fun r V alpha => same_actual_time_tensor_pullback_keeps_every_original_end_coefficient
      S side shift hShift f U hOpen hSmooth hTime p hp hU anchor r V alpha) T
  exact (congrArg (nativeFirstRows (preferredOrientationSign S.completion q)) hPull).trans
    (hNative.trans (congrArg (fun z : NativeCoordinate 2 => WithLp.toLp 2
      (sameActualNativePointTimeRead S side f 0 q
        (WithLp.ofLp (nativeFirstRows (preferredOrientationSign S.completion q') z)).1,
       sameActualNativePointTimeRead S side f 2 q
        (WithLp.ofLp (nativeFirstRows (preferredOrientationSign S.completion q') z)).2)) (hValue q')))

/-- The literal rank-zero/rank-two target transport, retaining every native
component. This only packages the two already supplied point maps. -/
def sameNativeTargetPairTimeRead
    (R0 : NativeCoordinate 0 →L[ℝ] NativeCoordinate 0)
    (R2 : NativeCoordinate 2 →L[ℝ] NativeCoordinate 2) :
    NativePointRows →L[ℝ] NativePointRows :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (NativeCoordinate 0 × NativeCoordinate 2)).symm.toLinearMap.comp
      ((R0.toLinearMap.prodMap R2.toLinearMap).comp
        (WithLp.linearEquiv 2 ℝ (NativeCoordinate 0 × NativeCoordinate 2)).toLinearMap))

/-- The original regular logarithmic weight has the same actual time
component at two translated end points. Consequently its complete native
cutoff-symbol row commutes with the original time pullback. -/
theorem same_actual_end_time_map_transports_the_original_logarithmic_weight_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (isR : Bool → Prop)
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    let d : ∀ q : P,TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q
    ∀ (side : Bool) (shift : ℝ) (hShift : 0 ≤ shift) (f : P → P) (U : Set P),
      IsOpen U → (∀ q∈U,ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q) →
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint S.completion side z hz ∈ U →
        f (ASDGeometry.endPoint S.completion side z hz)=
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement
              S.completion side z hz shift hShift)) →
    ∀ (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
        Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint S.completion side p hp ∈ U → ∀ anchor : Circle,
      let q := ASDGeometry.endPoint S.completion side p hp
      let p' := originalCylinderTimeShift shift hShift p
      let hp' := original_actual_end_time_shift_preserves_complement
        S.completion side p hp shift hShift
      let q' := ASDGeometry.endPoint S.completion side p' hp'
      ∀ v : NativeCoordinate 1,
        actualOriginalCutoffRows (preferredOrientationSign S.completion q)
          (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
            (sameActualNativePointTimeRead S side f 1 q v)=
        sameNativeTargetPairTimeRead (sameActualNativePointTimeRead S side f 0 q)
          (sameActualNativePointTimeRead S side f 2 q)
            (actualOriginalCutoffRows (preferredOrientationSign S.completion q')
              (fun i => d q' (CovariantSobolev.metricFrame S.metricData.metric q' i)) v) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P d side shift hShift f U hOpen hSmooth hTime p ht hp hU anchor q p' hp' q' v
  let frame := actualEndMetricFrame S side p hp anchor
  let frame' := actualEndMetricFrame S side p' hp' anchor
  let kappa := if isR side then -S.delta side else 0
  have ht' : 1 < p'.2.val := by
    change 1 < p.2.val+shift
    linarith
  have hPoint : f q=q' := hTime p hp hU
  have hDrift (i : Fin 4) : d q (frame i)=(if i=0 then kappa else 0) := by
    exact same_original_regular_weight_has_its_literal_actual_end_frame_drift
      S isR hRegular side
      (ASDGeometry.endBoundaryPoint S.completion side p hp,p.2) ht anchor i
  have hDrift' (i : Fin 4) : d q' (frame' i)=(if i=0 then kappa else 0) := by
    exact same_original_regular_weight_has_its_literal_actual_end_frame_drift
      S isR hRegular side
      (ASDGeometry.endBoundaryPoint S.completion side p' hp',p'.2) ht' anchor i
  let B : ASDAdjoint.CovariantTensor S.bundle 1 := sameOriginalPointTensorFieldLinear S 1 v
  let Bpull := originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 1) B
  let C : ASDAdjoint.CovariantTensor S.bundle 2 := fun z => cutoffTensor (d z) (B z)
  let Cpull : ASDAdjoint.CovariantTensor S.bundle 2 := fun z => cutoffTensor (d z) (Bpull z)
  let val := fun (r : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle r) (z : P) =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric z ASDDomains.coefficientBasis (T z)
  have hValue (z : P) : val 1 B z=v := by
    change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric z ASDDomains.coefficientBasis
        (pointTensorOfReadout S.bundle S.adjoint S.metricData.metric z 1 v)=v
    exact readout_pointTensor S.bundle S.adjoint S.metricData.metric z 1 v
  have hBpull : val 1 Bpull q=sameActualNativePointTimeRead S side f 1 q v := by
    have h := same_actual_native_point_time_read_has_its_literal_tensor_value S side f 1 B q
    exact h.symm.trans (congrArg (sameActualNativePointTimeRead S side f 1 q) (hValue (f q)))
  have hTimeRead (r : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle r) (alpha : Fin r → Fin 4) :=
    same_actual_time_tensor_pullback_keeps_every_original_end_coefficient
      S side shift hShift f U hOpen hSmooth hTime p hp hU anchor r T alpha
  have hCCode : val 2 Cpull q=
      val 2 (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 2) C) q := by
    apply same_actual_end_coefficients_determine_the_original_CFC_value
      S hGeom hNu side p ht hp anchor 2 Cpull
        (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := 2) C)
    intro alpha
    have hB := hTimeRead 1 B ![alpha 1]
    have hTuple (v0 : Fin 4 → Model 4) :
        (fun j : Fin 2 => v0 (alpha j))= ![v0 (alpha 0),v0 (alpha 1)] := by
      funext j
      fin_cases j <;> rfl
    have hOne (v0 : Fin 4 → Model 4) :
        (fun j : Fin 1 => v0 (![alpha 1] j))= ![v0 (alpha 1)] := by
      funext j
      fin_cases j <;> rfl
    have hB' :
        originalActualAdjointEndCoefficientLinear S.bundle side q
          (Bpull q ![frame (alpha 1)])=
        originalActualAdjointEndCoefficientLinear S.bundle side q'
          (B q' ![frame' (alpha 1)]) := by
      change originalActualAdjointEndCoefficientLinear S.bundle side q
        (Bpull q (fun j : Fin 1 => frame (![alpha 1] j)))=
        originalActualAdjointEndCoefficientLinear S.bundle side q'
          (B q' (fun j : Fin 1 => frame' (![alpha 1] j))) at hB
      simpa only [hOne] using hB
    have hC :
        originalActualAdjointEndCoefficient S.bundle side q
          (Cpull q (fun j => frame (alpha j)))=
        originalActualAdjointEndCoefficient S.bundle side q'
          (C q' (fun j => frame' (alpha j))) := by
      simp only [C,Cpull,hTuple,cutoffTensor_read]
      change originalActualAdjointEndCoefficientLinear S.bundle side q
        (d q (frame (alpha 0)) • Bpull q ![frame (alpha 1)])=
        originalActualAdjointEndCoefficientLinear S.bundle side q'
          (d q' (frame' (alpha 0)) • B q' ![frame' (alpha 1)])
      rw [map_smul,map_smul,hDrift,hDrift',hB']
    exact hC.trans (hTimeRead 2 C alpha).symm
  have hCTime : val 2 Cpull q=
      sameActualNativePointTimeRead S side f 2 q (val 2 C q') := by
    have hLiteral := same_actual_native_point_time_read_has_its_literal_tensor_value
      S side f 2 C q
    have hAt := congrArg (sameActualNativePointTimeRead S side f 2 q)
      (congrArg (val 2 C) hPoint)
    exact hCCode.trans (hLiteral.symm.trans hAt)
  have hRow := same_first_rows_of_the_actual_product_tensor S d Bpull q
  have hRow' := same_first_rows_of_the_actual_product_tensor S d B q'
  have hPrincipal := same_actual_end_time_map_transports_the_entire_native_principal_row
    S hGeom hNu side shift hShift f U hOpen hSmooth hTime p ht hp hU anchor (val 2 C q')
  let rowMap : NativePointRows →L[ℝ] NativePointRows :=
    sameNativeTargetPairTimeRead (sameActualNativePointTimeRead S side f 0 q)
      (sameActualNativePointTimeRead S side f 2 q)
  change nativeFirstRows (preferredOrientationSign S.completion q)
      (sameActualNativePointTimeRead S side f 2 q (val 2 C q'))=
    rowMap (nativeFirstRows (preferredOrientationSign S.completion q') (val 2 C q')) at hPrincipal
  have hLeft : nativeFirstRows (preferredOrientationSign S.completion q) (val 2 Cpull q)=
      actualOriginalCutoffRows (preferredOrientationSign S.completion q)
        (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
          (sameActualNativePointTimeRead S side f 1 q v) :=
    hRow.trans (congrArg (actualOriginalCutoffRows (preferredOrientationSign S.completion q)
      (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))) hBpull)
  have hRight : nativeFirstRows (preferredOrientationSign S.completion q') (val 2 C q')=
      actualOriginalCutoffRows (preferredOrientationSign S.completion q')
        (fun i => d q' (CovariantSobolev.metricFrame S.metricData.metric q' i)) v :=
    hRow'.trans (congrArg (actualOriginalCutoffRows (preferredOrientationSign S.completion q')
      (fun i => d q' (CovariantSobolev.metricFrame S.metricData.metric q' i))) (hValue q'))
  exact hLeft.symm.trans
    ((congrArg (nativeFirstRows (preferredOrientationSign S.completion q)) hCTime).trans
      (hPrincipal.trans (congrArg rowMap hRight)))

/-- The exact original reference point row consists of the actual native
first row and the actual logarithmic-weight row. Both parts commute with
the same all-rank time pullback, with every target component retained. -/
theorem same_actual_end_time_map_transports_the_complete_original_reference_point_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (isR : Bool → Prop)
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    let d : ∀ q : P,TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q
    let row := fun q : P => fun (v0 : NativeCoordinate 1) (v1 : NativeCoordinate 2) =>
      nativeFirstRows (preferredOrientationSign S.completion q) v1+
        actualOriginalCutoffRows (preferredOrientationSign S.completion q)
          (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) v0
    ∀ (side : Bool) (shift : ℝ) (hShift : 0 ≤ shift) (f : P → P) (U : Set P),
      IsOpen U → (∀ q∈U,ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q) →
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint S.completion side z hz ∈ U →
        f (ASDGeometry.endPoint S.completion side z hz)=
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement
              S.completion side z hz shift hShift)) →
    ∀ (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
        Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint S.completion side p hp ∈ U → ∀ anchor : Circle,
      let q := ASDGeometry.endPoint S.completion side p hp
      let p' := originalCylinderTimeShift shift hShift p
      let hp' := original_actual_end_time_shift_preserves_complement
        S.completion side p hp shift hShift
      let q' := ASDGeometry.endPoint S.completion side p' hp'
      ∀ (v0 : NativeCoordinate 1) (v1 : NativeCoordinate 2),
        row q (sameActualNativePointTimeRead S side f 1 q v0)
          (sameActualNativePointTimeRead S side f 2 q v1)=
        sameNativeTargetPairTimeRead (sameActualNativePointTimeRead S side f 0 q)
          (sameActualNativePointTimeRead S side f 2 q) (row q' v0 v1) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P d row side shift hShift f U hOpen hSmooth hTime p ht hp hU anchor q p' hp' q' v0 v1
  let rowMap : NativePointRows →L[ℝ] NativePointRows :=
    sameNativeTargetPairTimeRead (sameActualNativePointTimeRead S side f 0 q)
      (sameActualNativePointTimeRead S side f 2 q)
  have hFirst := same_actual_end_time_map_transports_the_entire_native_principal_row
    S hGeom hNu side shift hShift f U hOpen hSmooth hTime p ht hp hU anchor v1
  change nativeFirstRows (preferredOrientationSign S.completion q)
      (sameActualNativePointTimeRead S side f 2 q v1)=
    rowMap (nativeFirstRows (preferredOrientationSign S.completion q') v1) at hFirst
  have hWeight := same_actual_end_time_map_transports_the_original_logarithmic_weight_row
    S hGeom hNu isR hRegular side shift hShift f U hOpen hSmooth hTime p ht hp hU anchor v0
  exact (congrArg₂ (fun a b : NativePointRows => a+b) hFirst hWeight).trans
    (rowMap.map_add _ _).symm

/-- Genuine fixed-window native carriers of the actual translated old
solution and its two forcing tensors obey the same original reference
operator on that window. Their zero matches are the only carrier data:
first-jet matching follows from original completed Green uniqueness,
and the reference row follows from the full physical time covariance. -/
theorem same_actual_time_native_carriers_satisfy_the_original_local_reference_equation
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let XT := ASDLinearization.SourceSpace S.measure 1
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let Native := fun p k => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P), (∀ e,IsOpen (endRegion e)) →
      (∀ e q,q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (K := K) (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz=q) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hTY : (TY : Set YT)=ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ g : Y,(fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY g : YT)).1 0 q,(WithLp.ofLp (IY g : YT)).2 0 q)) =ᵐ[S.measure]
          fun q => targetFrame q (g q)) →
    ∀ (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (side : Bool) (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
      f.source=endRegion side → MapsTo f (endRegion side) (endRegion side) →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q∈f.source,∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w=S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (_ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint G side z hz)=
          ASDGeometry.endPoint G side (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement G side z hz shift hShift)) →
    ∀ (U : Set P),IsOpen U → U ⊆ endRegion side →
    ∀ (k : ℕ) (hk : 1 ≤ k) (old pulled : Native 1 k) (x pulledX : SX),
      x.val=actualOriginalJetRestriction S 1 1 k hk old.val →
      pulledX.val=actualOriginalJetRestriction S 1 1 k hk pulled.val →
    ∀ (f0 pulled0 : Native 0 k) (f2 pulled2 : Native 2 k),
      (Pref x).val=WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
      ((fun q => pulled.val 0 q) =ᵐ[S.measure.restrict U]
        fun q => sameActualNativePointTimeRead S side f 1 q (old.val 0 (f q))) →
      ((fun q => pulled0.val 0 q) =ᵐ[S.measure.restrict U]
        fun q => sameActualNativePointTimeRead S side f 0 q (f0.val 0 (f q))) →
      ((fun q => pulled2.val 0 q) =ᵐ[S.measure.restrict U]
        fun q => sameActualNativePointTimeRead S side f 2 q (f2.val 0 (f q))) →
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (Pref pulledX : YT)).1 0 q,(WithLp.ofLp (Pref pulledX : YT)).2 0 q))
          =ᵐ[S.measure.restrict U] fun q => WithLp.toLp 2 (pulled0.val 0 q,pulled2.val 0 q) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro XT YT Y Native isR hRegular endRegion hOpen hRegion SX TY hTY IY targetFrame
    hTargetRead Pref hPref side shift hShift f hSource hMap hf hfinv hMetric hTime
    U hU hURegion k hk old pulled x pulledX hLow hLowPull f0 pulled0 f2 pulled2
    hForcing hZero hZero0 hZero2
  let d : ∀ q : P,TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    fun q => (S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q
  let row := fun q : P => fun (v0 : NativeCoordinate 1) (v1 : NativeCoordinate 2) =>
    nativeFirstRows (preferredOrientationSign G q) v1+
      actualOriginalCutoffRows (preferredOrientationSign G q)
        (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) v0
  let rowMap := fun q : P => sameNativeTargetPairTimeRead
    (sameActualNativePointTimeRead S side f 0 q) (sameActualNativePointTimeRead S side f 2 q)
  let targetZero := fun (y : TY) (q : P) => WithLp.toLp 2
    ((WithLp.ofLp (y : YT)).1 0 q,(WithLp.ofLp (y : YT)).2 0 q)
  have hTwo (z : SX) : targetZero (Pref z) =ᵐ[S.measure]
      fun q => row q (z.val (0 : Fin 2) q) (z.val (1 : Fin 2) q) := by
    have h := same_original_realized_low_solution_has_its_actual_native_three_term_rows
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hTY IY targetFrame hTargetRead
        (0 : ASDAdjoint.CovariantTensor S.bundle 1) Pref hPref z
    filter_upwards [h] with q hq
    simpa only [Pi.zero_apply,map_zero,ContinuousLinearMap.zero_apply,add_zero] using hq
  let j1 : Fin (k+1) := ⟨1,by omega⟩
  have hX0 (q : P) : x.val (0 : Fin 2) q=old.val 0 q :=
    congrArg (fun z : XT => z (0 : Fin 2) q) hLow
  have hX1 (q : P) : x.val (1 : Fin 2) q=old.val j1 q :=
    congrArg (fun z : XT => z (1 : Fin 2) q) hLow
  have hPullX0 (q : P) : pulledX.val (0 : Fin 2) q=pulled.val 0 q :=
    congrArg (fun z : XT => z (0 : Fin 2) q) hLowPull
  have hPullX1 (q : P) : pulledX.val (1 : Fin 2) q=pulled.val j1 q :=
    congrArg (fun z : XT => z (1 : Fin 2) q) hLowPull
  have hOriginal : (fun q => row q (old.val 0 q) (old.val j1 q)) =ᵐ[S.measure]
      fun q => WithLp.toLp 2 (f0.val 0 q,f2.val 0 q) := by
    filter_upwards [hTwo x] with q hq
    have hEq : targetZero (Pref x) q=WithLp.toLp 2 (f0.val 0 q,f2.val 0 q) :=
      congrArg (fun y : YT => WithLp.toLp 2
        ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)) hForcing
    exact ((congrArg₂ (row q) (hX0 q) (hX1 q)).symm.trans hq.symm).trans hEq
  have hPullRow : targetZero (Pref pulledX) =ᵐ[S.measure]
      fun q => row q (pulled.val 0 q) (pulled.val j1 q) := by
    filter_upwards [hTwo pulledX] with q hq
    exact hq.trans (congrArg₂ (row q) (hPullX0 q) (hPullX1 q))
  have hJets := (same_actual_time_map_transports_every_original_completed_native_tensor_slot
    S hGeom side (endRegion side) (hOpen side) (hRegion side) shift hShift f
      hSource hMap hf hfinv hMetric hTime 1 k U hU hURegion pulled old hZero).1
  have hFirst : (fun q => pulled.val j1 q) =ᵐ[S.measure.restrict U]
      fun q => sameActualNativePointTimeRead S side f 2 q (old.val j1 (f q)) := hJets j1
  have hUSource : U ⊆ f.source := by simpa only [hSource] using hURegion
  obtain ⟨g,hg,hgf⟩ := same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
    S hGeom f hf hMetric U hU hUSource
  have hOriginalPull := hg.quasiMeasurePreserving.ae (ae_restrict_of_ae hOriginal)
  have hSmoothAt (q : P) (hq : q∈U) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q :=
    (hf q (hUSource hq)).contMDiffAt (f.open_source.mem_nhds (hUSource hq))
  have hLiteral (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
        Set.range (Completion.surfaceMap disk))
      (hzu : ASDGeometry.endPoint G side z hz ∈ U) :=
    hTime z ((original_actual_end_region_membership_reads_exact_time
      G side (endRegion side) (hRegion side) z hz).mp (hURegion hzu)) hz
  have hPointRow (q : P) (hq : q∈U) (v0 : NativeCoordinate 1) (v1 : NativeCoordinate 2) :
      row q (sameActualNativePointTimeRead S side f 1 q v0)
        (sameActualNativePointTimeRead S side f 2 q v1)=rowMap q (row (f q) v0 v1) := by
    obtain ⟨z,hz,ht,hzq⟩ := (hRegion side q).mp (hURegion hq)
    have hzU : ASDGeometry.endPoint G side z hz ∈ U := hzq.symm ▸ hq
    have hPoint := hTime z ht hz
    have hCov := same_actual_end_time_map_transports_the_complete_original_reference_point_row
      S hGeom hNu isR hRegular side shift hShift f U hU hSmoothAt hLiteral
        z ht hz hzU (1 : Circle) v0 v1
    have hCov' :
        row (ASDGeometry.endPoint G side z hz)
          (sameActualNativePointTimeRead S side f 1 (ASDGeometry.endPoint G side z hz) v0)
          (sameActualNativePointTimeRead S side f 2 (ASDGeometry.endPoint G side z hz) v1)=
        rowMap (ASDGeometry.endPoint G side z hz)
          (row (f (ASDGeometry.endPoint G side z hz)) v0 v1) := by
      simpa only [hPoint] using hCov
    simpa only [hzq] using hCov'
  filter_upwards [ae_restrict_of_ae hPullRow,hOriginalPull,hgf,hZero,hFirst,hZero0,hZero2,
    ae_restrict_mem hU.measurableSet] with q hRowq hOriginalq hgfq hZeroq hFirstq hZero0q hZero2q hqU
  have hOriginalq' : row (f q) (old.val 0 (f q)) (old.val j1 (f q))=
      WithLp.toLp 2 (f0.val 0 (f q),f2.val 0 (f q)) := by
    simpa only [hgfq] using hOriginalq
  calc
    targetZero (Pref pulledX) q=row q (pulled.val 0 q) (pulled.val j1 q) := hRowq
    _=row q (sameActualNativePointTimeRead S side f 1 q (old.val 0 (f q)))
        (sameActualNativePointTimeRead S side f 2 q (old.val j1 (f q))) :=
      congrArg₂ (row q) hZeroq hFirstq
    _=rowMap q (row (f q) (old.val 0 (f q)) (old.val j1 (f q))) :=
      hPointRow q hqU _ _
    _=rowMap q (WithLp.toLp 2 (f0.val 0 (f q),f2.val 0 (f q))) :=
      congrArg (rowMap q) hOriginalq'
    _=WithLp.toLp 2 (pulled0.val 0 q,pulled2.val 0 q) :=
      congrArg (fun z : NativeCoordinate 0 × NativeCoordinate 2 => WithLp.toLp 2 z)
        (Prod.ext hZero0q.symm hZero2q.symm)

end Pro002V004.OriginalEndNativeReferenceTimeRows
end

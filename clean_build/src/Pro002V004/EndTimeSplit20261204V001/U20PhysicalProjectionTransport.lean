import Pro002V004.OriginalFixedStripNativeFirstRowsAssembly
import Pro002V004.OriginalEndActualOrientationAssembly

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 3877--4098; declarations and proofs below are unchanged. -/
noncomputable section
open Set Function Manifold Bundle
open scoped Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDMeasuredPRO002ActualEndHodgeRows
open OriginalASDMeasuredPRO002ActualEndOrientationSign
open Pro002V004.OriginalEndActualFirstRows
open Pro002V004.OriginalEndNativeCoordinateRead
open private antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Pro002V004.OriginalEndPhysicalProjectionTransport
universe u

/-- The six actual ordered pairs determine all sixteen coefficients of an
alternating two tensor. This retains the entire tensor, before the compressed
three-component self-dual read. -/
theorem same_six_actual_pairs_determine_every_alternating_coefficient
    {H : Type*} [AddCommGroup H] (a b : Fin 4 → Fin 4 → H)
    (ha0 : ∀ i,a i i=0) (hb0 : ∀ i,b i i=0)
    (haSwap : ∀ i j,a i j= -a j i) (hbSwap : ∀ i j,b i j= -b j i)
    (hPairs : ∀ l : Fin 6,
      a (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)=
        b (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)) : a=b := by
  have h01 : a 0 1=b 0 1 := hPairs 0
  have h02 : a 0 2=b 0 2 := hPairs 1
  have h03 : a 0 3=b 0 3 := hPairs 2
  have h23 : a 2 3=b 2 3 := hPairs 3
  have h31 : a 3 1=b 3 1 := hPairs 4
  have h12 : a 1 2=b 1 2 := hPairs 5
  have hReverse (i j : Fin 4) (h : a i j=b i j) : a j i=b j i := by
    rw [haSwap j i,hbSwap j i,h]
  have h10 := hReverse 0 1 h01
  have h20 := hReverse 0 2 h02
  have h30 := hReverse 0 3 h03
  have h32 := hReverse 2 3 h23
  have h13 := hReverse 3 1 h31
  have h21 := hReverse 1 2 h12
  have h00 : a 0 0=b 0 0 := (ha0 0).trans (hb0 0).symm
  have h11 : a 1 1=b 1 1 := (ha0 1).trans (hb0 1).symm
  have h22 : a 2 2=b 2 2 := (ha0 2).trans (hb0 2).symm
  have h33 : a 3 3=b 3 3 := (ha0 3).trans (hb0 3).symm
  funext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- Applying a genuine linear coefficient map to an alternating two form
preserves its diagonal and swap identities. -/
theorem same_actual_linear_coefficient_read_keeps_alternation
    {V E H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (b : V [⋀^Fin 2]→L[ℝ] E) (c : E →L[ℝ] H) (frame : Fin 4 → V) :
    (∀ i,c (b ![frame i,frame i])=0) ∧
      ∀ i j,c (b ![frame i,frame j])= -c (b ![frame j,frame i]) := by
  constructor
  · intro i
    rw [b.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide),map_zero]
  · intro i j
    have hSwap := b.toAlternatingMap.map_swap ![frame j,frame i]
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hVec : ![frame j,frame i] ∘ Equiv.swap (0 : Fin 2) 1=
        ![frame i,frame j] := by
      funext l
      fin_cases l <;> simp
    rw [hVec] at hSwap
    exact (congrArg c hSwap).trans (map_neg c _)

/-- The full physical trace and self-dual exterior commute with matching
coefficients in two actual end frames. Their orientation signs are derived
from the same original end, and no self-duality premise is imposed on the
input tensors. -/
theorem same_actual_end_coefficients_keep_the_entire_trace_and_selfdual_exterior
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
    let q := ASDGeometry.endPoint S.completion side p hp
    let q' := ASDGeometry.endPoint S.completion side p' hp'
    let frame := actualEndMetricFrame S side p hp anchor
    let frame' := actualEndMetricFrame S side p' hp' anchor
    ∀ {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup H] [NormedSpace ℝ H]
      (c : E →L[ℝ] H) (c' : F →L[ℝ] H)
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) E)
      (T' : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q') F),
      (∀ i j,c (T ![frame i,frame j])=c' (T' ![frame' i,frame' j])) →
      let A := antisymmetricPart T
      let A' := antisymmetricPart T'
      let SD := (1/2 : ℝ) • (A+ASDGeometry.hodgeAt S.completion S.metricData.metric q A)
      let SD' := (1/2 : ℝ) • (A'+ASDGeometry.hodgeAt S.completion S.metricData.metric q' A')
      c (∑ i : Fin 4,∑ j : Fin 4,
        (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
          T ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) =
      c' (∑ i : Fin 4,∑ j : Fin 4,
        (CovariantSobolev.metricGram S.metricData.metric q')⁻¹ i j •
          T' ![CovariantSobolev.tangentFrame q' i,CovariantSobolev.tangentFrame q' j]) ∧
      ∀ i j,c (SD ![frame i,frame j])=c' (SD' ![frame' i,frame' j]) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q q' frame frame' E F H _ _ _ _ _ _ c c' T T' hCoefficients A A' SD SD'
  let sigma := ASDGeometry.endTimeSign side
  obtain ⟨_hSign,_hNonzero,hStar⟩ :=
    same_actual_end_metric_frame_has_its_physical_signed_hodge_rows
      S hGeom hNu side p ht hp anchor
  obtain ⟨_hSign',_hNonzero',hStar'⟩ :=
    same_actual_end_metric_frame_has_its_physical_signed_hodge_rows
      S hGeom hNu side p' ht' hp' anchor
  have hSign := same_actual_end_metric_frame_has_the_original_end_time_orientation
    S hNu side p hp anchor
  have hSign' := same_actual_end_metric_frame_has_the_original_end_time_orientation
    S hNu side p' hp' anchor
  have hExterior (i j : Fin 4) :
      c (A ![frame i,frame j])=c' (A' ![frame' i,frame' j]) := by
    change c (antisymmetricPart T ![frame i,frame j])=
      c' (antisymmetricPart T' ![frame' i,frame' j])
    rw [antisymmetricPart_read,antisymmetricPart_read,map_sub,map_sub,
      hCoefficients i j,hCoefficients j i]
  have hHodge (l : Fin 6) :
      ASDGeometry.hodgeAt S.completion S.metricData.metric q A
          ![frame (ASDGeometry.pairFirst l),frame (ASDGeometry.pairSecond l)]=
        sigma • A ![frame (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
          frame (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))] := by
    simpa only [hSign] using hStar A l
  have hHodge' (l : Fin 6) :
      ASDGeometry.hodgeAt S.completion S.metricData.metric q' A'
          ![frame' (ASDGeometry.pairFirst l),frame' (ASDGeometry.pairSecond l)]=
        sigma • A' ![frame' (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
          frame' (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))] := by
    simpa only [hSign'] using hStar' A' l
  have hPairs (l : Fin 6) :
      c (SD ![frame (ASDGeometry.pairFirst l),frame (ASDGeometry.pairSecond l)])=
        c' (SD' ![frame' (ASDGeometry.pairFirst l),frame' (ASDGeometry.pairSecond l)]) := by
    change c ((1/2 : ℝ) •
      (A ![frame (ASDGeometry.pairFirst l),frame (ASDGeometry.pairSecond l)]+
        ASDGeometry.hodgeAt S.completion S.metricData.metric q A
          ![frame (ASDGeometry.pairFirst l),frame (ASDGeometry.pairSecond l)]))=
      c' ((1/2 : ℝ) •
        (A' ![frame' (ASDGeometry.pairFirst l),frame' (ASDGeometry.pairSecond l)]+
          ASDGeometry.hodgeAt S.completion S.metricData.metric q' A'
            ![frame' (ASDGeometry.pairFirst l),frame' (ASDGeometry.pairSecond l)]))
    rw [hHodge l,hHodge' l,map_smul,map_smul,map_add,map_add,map_smul,map_smul,
      hExterior,hExterior]
  obtain ⟨hDiag,hSwap⟩ := same_actual_linear_coefficient_read_keeps_alternation SD c frame
  obtain ⟨hDiag',hSwap'⟩ := same_actual_linear_coefficient_read_keeps_alternation SD' c' frame'
  have hAll := same_six_actual_pairs_determine_every_alternating_coefficient
    (fun i j => c (SD ![frame i,frame j]))
    (fun i j => c' (SD' ![frame' i,frame' j])) hDiag hDiag' hSwap hSwap' hPairs
  constructor
  · rw [same_original_metric_trace_is_the_actual_end_diagonal S hGeom hNu side p ht hp anchor T,
      same_original_metric_trace_is_the_actual_end_diagonal S hGeom hNu side p' ht' hp' anchor T',
      map_sum,map_sum]
    exact Finset.sum_congr rfl (fun i _ => hCoefficients i i)
  · intro i j
    exact congrFun (congrFun hAll i) j

/-- Equality of every coefficient in the actual end frame determines the
same original CFC tensor code. The actual all-rank frame isometry supplies
injectivity; no new measurable or algebraic frame is selected. -/
theorem same_actual_end_coefficients_determine_the_original_CFC_value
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
    let q := ASDGeometry.endPoint S.completion side p hp
    let frame := actualEndMetricFrame S side p hp anchor
    ∀ (r : ℕ) (T U : ASDAdjoint.CovariantTensor S.bundle r),
      (∀ alpha : Fin r → Fin 4,
        originalActualAdjointEndCoefficient S.bundle side q
          (T q (fun j => frame (alpha j))) =
        originalActualAdjointEndCoefficient S.bundle side q
          (U q (fun j => frame (alpha j)))) →
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q) =
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (U q) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro q frame r T U hCoefficients
  obtain ⟨read,hRead,_hBound⟩ :=
    same_actual_end_frame_reads_every_original_tensor_slot_isometrically
      S hGeom hNu side p ht hp anchor r
  apply read.injective
  rw [hRead (T q),hRead (U q)]
  apply PiLp.ext
  intro alpha
  exact congrArg AdjointModelIdentification.modelIdentification.val (hCoefficients alpha)

end Pro002V004.OriginalEndPhysicalProjectionTransport
end

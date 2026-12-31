import Pro002V004.OriginalEndNativeCoordinateRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualEndHodgeRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open Set Function Bundle Manifold Matrix
open scoped Manifold BigOperators ContDiff InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open OriginalASDMeasuredPRO002ActualEndHodgeRows
open Pro002V004.OriginalEndNativeCoordinateRead
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndOrderedTargetPairing
universe u

def signedTargetArrayRead {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sigma : ℝ) (s : E) (b : Fin 4 → Fin 4 → E) : PiLp 2 (fun _ : Fin 4 => E) :=
  WithLp.toLp 2 (Fin.cases (-s) (fun i : Fin 3 => (2*sigma) • b 0 i.succ))

/-- The sixteen ordered tensor slots, including both orders of every
alternating pair, give exactly the cylinder inner product after the actual
factor two in the time-spatial self-dual read. -/
theorem same_ordered_self_dual_array_has_the_exact_signed_target_pairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1)
    (s t : E) (b c : Fin 4 → Fin 4 → E)
    (hb0 : ∀ i, b i i = 0) (hc0 : ∀ i, c i i = 0)
    (hbskew : ∀ i j, b i j = -b j i) (hcskew : ∀ i j, c i j = -c j i)
    (hb1 : b 2 3 = sigma • b 0 1) (hc1 : c 2 3 = sigma • c 0 1)
    (hb2 : b 3 1 = sigma • b 0 2) (hc2 : c 3 1 = sigma • c 0 2)
    (hb3 : b 1 2 = sigma • b 0 3) (hc3 : c 1 2 = sigma • c 0 3) :
    inner ℝ (signedTargetArrayRead sigma s b) (signedTargetArrayRead sigma t c) =
      inner ℝ s t + ∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (b i j) (c i j) := by
  rcases hSign with rfl | rfl <;>
    simp [signedTargetArrayRead,PiLp.inner_apply,Fin.sum_univ_succ,hb0,hc0,
      hbskew 1 0,hbskew 2 0,hbskew 3 0,hbskew 1 3,hbskew 2 1,hbskew 3 2,
      hcskew 1 0,hcskew 2 0,hcskew 3 0,hcskew 1 3,hcskew 2 1,hcskew 3 2,
      hb1,hb2,hb3,hc1,hc2,hc3,real_inner_smul_left,real_inner_smul_right] <;> ring

/-- In the actual original end metric frame the scalar plus self-dual tensor
read is isometric for the native target norm. This is the ordered rank-two
CFC norm of the original TargetSpace, not the auxiliary six-pair norm.
The sign is the actual orientation sign supplied by the same geometry. -/
theorem same_actual_end_target_read_preserves_its_original_native_pairing
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (z₀ : Circle) :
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
    let frame := actualEndMetricFrame S side p hp z₀
    let I := AdjointModelIdentification.modelIdentification.val
    let color := I.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear S.bundle side q)
    let sigma := if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1
    let Scalar := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q)
    let Two := TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q
    let read := fun (a : Scalar) (b : Two) => signedTargetArrayRead sigma (color (a ![]))
      (fun i j => color (b ![frame i,frame j]))
    let native := fun (a : Scalar) (b : Two) =>
      (WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis a,
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis b.toContinuousMultilinearMap) :
            OriginalLowTargetValue)
    ∀ (a : Scalar) (b : Two), ASDGeometry.hodgeAt S.completion S.metricData.metric q b = b →
      ‖read a b‖ = ‖native a b‖ ∧
      ∀ (a' : Scalar) (b' : Two), ASDGeometry.hodgeAt S.completion S.metricData.metric q b' = b' →
        inner ℝ (read a b) (read a' b') = inner ℝ (native a b) (native a' b') := by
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
  intro _P q frame I color sigma Scalar Two read native
  obtain ⟨hSign,_hOrient,hHodge⟩ :=
    same_actual_end_metric_frame_has_its_physical_signed_hodge_rows
      S hGeom hν side p ht hp z₀
  obtain ⟨R0,hR0,_h0⟩ :=
    same_actual_end_frame_reads_every_original_tensor_slot_isometrically
      S hGeom hν side p ht hp z₀ 0
  obtain ⟨R2,hR2,_h2⟩ :=
    same_actual_end_frame_reads_every_original_tensor_slot_isometrically
      S hGeom hν side p ht hp z₀ 2
  let scalarRead := fun a : Scalar => color (a ![])
  let beta := fun (b : Two) (i j : Fin 4) => color (b ![frame i,frame j])
  have hScalar (a a' : Scalar) :
      inner ℝ (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis a') =
      inner ℝ (scalarRead a) (scalarRead a') := by
    rw [← R0.inner_map_map,hR0 a,hR0 a',PiLp.inner_apply]
    change (∑ f : Fin 0 → Fin 4,
      inner ℝ (color (a (fun j => frame (f j)))) (color (a' (fun j => frame (f j))))) = _
    have hEmpty (f : Fin 0 → Fin 4) : (fun j => frame (f j)) = (![] : Fin 0 → Model 4) := by
      funext j
      exact Fin.elim0 j
    simp only [PiLp.toLp_apply,hEmpty,Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
    rfl
  have hTwo (b b' : Two) :
      inner ℝ (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis b.toContinuousMultilinearMap)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis b'.toContinuousMultilinearMap) =
      ∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (beta b i j) (beta b' i j) := by
    rw [← R2.inner_map_map,hR2 b.toContinuousMultilinearMap,
      hR2 b'.toContinuousMultilinearMap,PiLp.inner_apply]
    change (∑ f : Fin 2 → Fin 4,
      inner ℝ (color (b (fun j => frame (f j)))) (color (b' (fun j => frame (f j))))) = _
    have hVec (f : Fin 2 → Fin 4) :
        (fun j => frame (f j)) = ![frame (f 0),frame (f 1)] := by
      funext j
      fin_cases j <;> rfl
    simp only [PiLp.toLp_apply,hVec]
    have hSum := (piFinTwoEquiv (fun _ : Fin 2 => Fin 4)).sum_comp
      (fun z : Fin 4 × Fin 4 => inner ℝ (beta b z.1 z.2) (beta b' z.1 z.2))
    have hSum' : (∑ f : Fin 2 → Fin 4, inner ℝ (beta b (f 0) (f 1))
        (beta b' (f 0) (f 1))) =
        ∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (beta b i j) (beta b' i j) := by
      simpa only [piFinTwoEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type] using hSum
    exact hSum' 
  have hProps (b : Two) (hb : ASDGeometry.hodgeAt S.completion S.metricData.metric q b = b) :
      (∀ i, beta b i i = 0) ∧ (∀ i j, beta b i j = -beta b j i) ∧
      beta b 2 3 = sigma • beta b 0 1 ∧
      beta b 3 1 = sigma • beta b 0 2 ∧ beta b 1 2 = sigma • beta b 0 3 := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i
      change color (b ![frame i,frame i]) = 0
      rw [b.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide),map_zero]
    · intro i j
      have hSwap := b.toAlternatingMap.map_swap ![frame j,frame i]
        (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
      have hVec : ![frame j,frame i] ∘ Equiv.swap (0 : Fin 2) 1 = ![frame i,frame j] := by
        funext k
        fin_cases k <;> simp
      rw [hVec] at hSwap
      change color (b ![frame i,frame j]) = -color (b ![frame j,frame i])
      exact (congrArg color hSwap).trans (map_neg color _)
    · have h := congrArg color (hHodge b (3 : Fin 6))
      rw [hb] at h
      change color (b ![frame 2,frame 3]) = color (sigma • b ![frame 0,frame 1]) at h
      exact h.trans (map_smul color sigma _)
    · have h := congrArg color (hHodge b (4 : Fin 6))
      rw [hb] at h
      change color (b ![frame 3,frame 1]) = color (sigma • b ![frame 0,frame 2]) at h
      exact h.trans (map_smul color sigma _)
    · have h := congrArg color (hHodge b (5 : Fin 6))
      rw [hb] at h
      change color (b ![frame 1,frame 2]) = color (sigma • b ![frame 0,frame 3]) at h
      exact h.trans (map_smul color sigma _)
  have hPair (a : Scalar) (b : Two)
      (hb : ASDGeometry.hodgeAt S.completion S.metricData.metric q b = b)
      (a' : Scalar) (b' : Two)
      (hb' : ASDGeometry.hodgeAt S.completion S.metricData.metric q b' = b') :
      inner ℝ (read a b) (read a' b') = inner ℝ (native a b) (native a' b') := by
    obtain ⟨hb0,hbSkew,hb1,hb2,hb3⟩ := hProps b hb
    obtain ⟨hc0,hcSkew,hc1,hc2,hc3⟩ := hProps b' hb'
    change inner ℝ (signedTargetArrayRead sigma (scalarRead a) (beta b))
      (signedTargetArrayRead sigma (scalarRead a') (beta b')) = _
    rw [same_ordered_self_dual_array_has_the_exact_signed_target_pairing sigma hSign
      (scalarRead a) (scalarRead a') (beta b) (beta b') hb0 hc0 hbSkew hcSkew
        hb1 hc1 hb2 hc2 hb3 hc3]
    change _ = inner ℝ (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis a)
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a') +
      inner ℝ (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis b.toContinuousMultilinearMap)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis b'.toContinuousMultilinearMap)
    rw [hScalar,hTwo]
  intro a b hb
  refine ⟨?_,fun a' b' hb' => hPair a b hb a' b' hb'⟩
  have h := hPair a b hb a b hb
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Pro002V004.OriginalEndOrderedTargetPairing

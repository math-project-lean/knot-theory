import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionWeakTime
import KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeOriginalFiber

set_option maxRecDepth 8192

/-! The SAME signed boundary suspension has its actual weak covariant
time derivative in the original physical metric measure. The derivative
of a test is the literal first-jet contraction with the original outward
time field. The rough original H value is not differentiated spatially.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalTime
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndTranslation
open NativeEndParameterGeometry NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeFirstJetCurvature NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open ActualEndSmoothTestReadout ActualEndCompactTestExtension ActualEndTestTransposeFirstJet
open ActualEndSignedL2Readback ActualSupportedEndSuspension ActualEndSuspensionTensor
open ActualEndSuspensionL2 ActualEndSuspensionPairing ActualEndSignedPhysicalPairing
open ActualPhysicalEndIntegral ActualBoundarySuspensionWeakTime

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Literal contraction of the SAME test's first covariant tensor slot
with the original outward-time field. No reconstructed derivative is used. -/
def actualPhysicalCovariantTimeTest (a : CovariantTensor S.bundle 1) :
    CovariantTensor S.bundle 1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro q
  let J := actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis a q
  exact
    { toMultilinearMap := J.toMultilinearMap.curryLeft (actualParallelEndFrame S.completion nu z0 side anchor 0 q)
      cont := J.cont.comp (continuous_const.finCons continuous_id) }

theorem actualPhysicalCovariantTimeTest_apply (a : CovariantTensor S.bundle 1)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ v, actualPhysicalCovariantTimeTest S z0 side anchor a q (fun _ : Fin 1 => v) =
      actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis a q
        ![actualParallelEndFrame S.completion nu z0 side anchor 0 q,v] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro v
  change actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis a q
    (Fin.cons (actualParallelEndFrame S.completion nu z0 side anchor 0 q) (fun _ : Fin 1 => v)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Exact readout of that literal tensor, with the original scalar sign. -/
theorem actualPhysicalCovariantTimeTest_readout (c : ℝ) (a : CovariantTensor S.bundle 1)
    (p : NativeEndProduct K side) :
    actualEndSignedTestReadout S.bundle nu z0 c side
      (actualPhysicalCovariantTimeTest S z0 side anchor a) p =
      actualEndTimeJetReadout S.bundle S.adjoint nu S.metricData S.reference S.nativeAdjoint
        z0 c side a p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change c • nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) _
      (oneFormLinear (actualPhysicalCovariantTimeTest S z0 side anchor a)
        (nativeProductEndPoint S.completion side p)
        (actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) _ 0)) = _
    rw [oneFormLinear_apply,actualPhysicalCovariantTimeTest_apply,
      actualParallelEndFrame_atPoint]
    rfl
  · change nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) _
      (oneFormLinear (actualPhysicalCovariantTimeTest S z0 side anchor a)
        (nativeProductEndPoint S.completion side p)
        (actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) _ j.succ)) = _
    rw [oneFormLinear_apply,actualPhysicalCovariantTimeTest_apply,
      actualParallelEndFrame_atPoint]
    rfl

/-- The original physical metric pairing of the actual signed suspension
and an arbitrary same-fiber one-tensor. -/
def actualBoundarySuspensionMetricPairing
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (a : CovariantTensor S.bundle 1) (q : ASDGeometry.Complement S.completion) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact inner ℝ
    (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualSignedBoundarySuspension S (if side then 1 else -1) z0 side anchor u chi) q)
    (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) a q)

include hS in
theorem actualBoundarySuspensionMetricPairing_atPoint
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (a : CovariantTensor S.bundle 1) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualBoundarySuspensionMetricPairing S z0 side anchor u chi a
      (nativeProductEndPoint S.completion side p) =
      inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
        (actualEndSignedTestReadout S.bundle nu z0 (if side then 1 else -1) side a p) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hc : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  unfold actualBoundarySuspensionMetricPairing actualSignedBoundarySuspension
  rw [actualEndTailZeroExtension_coefficients,Set.indicator_of_mem (show
    nativeProductEndPoint S.completion side p ∈ actualPhysicalTailSet S side from ⟨p,ht,rfl⟩),
    ← actualEndSignedReadout_coefficients S hS (if side then 1 else -1) hc
      z0 side anchor a p ht,
    actualEndReconstructedTensor_coefficients,
    actualEndReconstructionCoefficients_atPoint,actualEndReconstructionCoefficients_atPoint,
    actualEndBorelOneFormCoordinates_inner S hS z0 side anchor p ht,
    actualScalarSignCoordinates_inner (if side then 1 else -1) hc]
  rfl

theorem actualBoundarySuspensionMetricPairing_zero_off_tail
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (a : CovariantTensor S.bundle 1) (q : ASDGeometry.Complement S.completion)
    (hq : q ∉ actualPhysicalTailSet S side) :
    actualBoundarySuspensionMetricPairing S z0 side anchor u chi a q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  unfold actualBoundarySuspensionMetricPairing actualSignedBoundarySuspension
  rw [actualEndTailZeroExtension_coefficients,Set.indicator_of_notMem hq,inner_zero_left]

include z0 in
private theorem tail_ae : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
    p ∈ nativeProductEndTail K side := by
  rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z0]
  exact ae_restrict_mem (nativeProductEndTail_measurable K side)

include hS in
/-- The SAME physical signed suspension has weak covariant time
derivative equal to the SAME suspension with chiTime. Both literal
physical metric pairings are absolutely L1 in the original S.measure. -/
theorem actualBoundarySuspension_physical_weak_covariant_time
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    Integrable (actualBoundarySuspensionMetricPairing S z0 side anchor u chiTime a) S.measure ∧
    Integrable (actualBoundarySuspensionMetricPairing S z0 side anchor u chi
      (actualPhysicalCovariantTimeTest S z0 side anchor a)) S.measure ∧
      (∫ q, actualBoundarySuspensionMetricPairing S z0 side anchor u chiTime a q ∂S.measure) =
        -(∫ q, actualBoundarySuspensionMetricPairing S z0 side anchor u chi
          (actualPhysicalCovariantTimeTest S z0 side anchor a) q ∂S.measure) := by
  have hprod := actualBoundarySuspension_physicalTest_weakTime S hS z0 side anchor
    a ha C hC hCend hsupp u chi chiTime hchi hchiTime hcchi hs
  let f := actualBoundarySuspensionMetricPairing S z0 side anchor u chiTime a
  let g := actualBoundarySuspensionMetricPairing S z0 side anchor u chi
    (actualPhysicalCovariantTimeTest S z0 side anchor a)
  have hf : (fun p => f (nativeProductEndPoint S.completion side p)) =ᵐ[
      nativeProductEndTailMeasure K (nu : ℝ) side]
      (fun p : NativeEndProduct K side => inner ℝ
        (actualConeProductField _ u chiTime (p.1,p.2.val))
        (actualEndSignedTestReadout S.bundle nu z0 (if side then 1 else -1) side a p)) := by
    filter_upwards [tail_ae (K := K) (nu := nu) z0 side] with p hp
    exact actualBoundarySuspensionMetricPairing_atPoint S hS z0 side anchor u chiTime a p hp
  have hg : (fun p => g (nativeProductEndPoint S.completion side p)) =ᵐ[
      nativeProductEndTailMeasure K (nu : ℝ) side]
      (fun p : NativeEndProduct K side => inner ℝ
        (actualConeProductField _ u chi (p.1,p.2.val))
        (actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
          (actualEndRealTimeTest S.bundle nu z0 (if side then 1 else -1) side a) (p.1,p.2.val))) := by
    filter_upwards [tail_ae (K := K) (nu := nu) z0 side] with p hp
    rw [show g (nativeProductEndPoint S.completion side p) = _ from
      actualBoundarySuspensionMetricPairing_atPoint S hS z0 side anchor u chi
        (actualPhysicalCovariantTimeTest S z0 side anchor a) p hp,
      actualPhysicalCovariantTimeTest_readout,
      actualEndTestTimeDerivative_eq_firstJet S.bundle S.adjoint nu S.metricData hS.metric
        S.reference S.nativeAdjoint S.boundary hS.ends z0 (if side then 1 else -1)
        side anchor a ha C hC hCend hsupp p hp]
  have hfi : IntegrableOn f (actualPhysicalTailSet S side) S.measure :=
    (actualPhysicalTail_integrable_iff S hS z0 side f).mpr (hprod.1.congr hf.symm)
  have hgi : IntegrableOn g (actualPhysicalTailSet S side) S.measure :=
    (actualPhysicalTail_integrable_iff S hS z0 side g).mpr (hprod.2.1.congr hg.symm)
  have hfzero (q) (hq : q ∉ actualPhysicalTailSet S side) : f q = 0 :=
    actualBoundarySuspensionMetricPairing_zero_off_tail S z0 side anchor u chiTime a q hq
  have hgzero (q) (hq : q ∉ actualPhysicalTailSet S side) : g q = 0 :=
    actualBoundarySuspensionMetricPairing_zero_off_tail S z0 side anchor u chi
      (actualPhysicalCovariantTimeTest S z0 side anchor a) q hq
  refine ⟨hfi.integrable_of_forall_notMem_eq_zero hfzero,
    hgi.integrable_of_forall_notMem_eq_zero hgzero,?_⟩
  change (∫ q, f q ∂S.measure) = -(∫ q, g q ∂S.measure)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hfzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hgzero,
    actualPhysicalTailSet,actualPhysicalTail_integral S hS z0 side,
    actualPhysicalTail_integral S hS z0 side,
    integral_congr_ae hf,integral_congr_ae hg]
  exact hprod.2.2

#print axioms actualPhysicalCovariantTimeTest_readout
#print axioms actualBoundarySuspensionMetricPairing_atPoint
#print axioms actualBoundarySuspension_physical_weak_covariant_time
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalTime
end

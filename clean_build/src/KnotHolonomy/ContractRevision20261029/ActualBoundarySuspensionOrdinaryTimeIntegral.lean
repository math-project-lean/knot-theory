import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionOrdinaryTimeReadout

/-! Original physical weak time in the actual ordinary chart volume.
The common chart patch is fixed before every compact test, original H
value and true time cutoff. No regularity of the rough value is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionOrdinaryTimeIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry NativeFixedChartTensorAssembly
open ActualOrdinaryChartCoefficients ActualOrdinaryRankTwoGreen ActualOrdinaryGreenLowerCoefficients
open ActualOrdinaryWeakGreenData ActualOrdinaryTimeGreen ActualOrdinaryCompactIntegral ActualOrdinaryPhysicalEndTests
open ActualSupportedEndSuspension ActualCompactEndChartTests ActualBoundarySuspensionPhysicalTime
open ActualBoundarySuspensionNormalTimeIntegral ActualBoundarySuspensionOrdinaryTimeReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

include hS in
theorem actualBoundarySuspension_ordinaryChart_weakTime
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : P ⊆ (extChartAt (𝓡 4) q).target)
    (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ x, x ∉ C → a x=0)
    (himage : C = (extChartAt (𝓡 4) q).symm '' P)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    let F := actualBoundarySuspensionMetricPairing S circle0 side anchor u chiTime a
    let G := actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
      (actualPhysicalCovariantTimeTest S circle0 side anchor a)
    IntegrableOn (fun z => ordinaryVolumeDensity S.metricData.metric q z*F ((extChartAt (𝓡 4) q).symm z)) P ∧
    IntegrableOn (fun z => ordinaryVolumeDensity S.metricData.metric q z*G ((extChartAt (𝓡 4) q).symm z)) P ∧
      (∫ z in P, ordinaryVolumeDensity S.metricData.metric q z*F ((extChartAt (𝓡 4) q).symm z)) =
        -(∫ z in P, ordinaryVolumeDensity S.metricData.metric q z*G ((extChartAt (𝓡 4) q).symm z)) := by
  dsimp only
  have hw := actualBoundarySuspension_physical_weak_covariant_time S hS circle0 side anchor
    a ha C hC hCend hsupp u chi chiTime hchi hchiTime hcchi hs
  have hF := hw.1.integrableOn (s := C)
  have hG := hw.2.1.integrableOn (s := C)
  rw [himage] at hF hG
  refine ⟨(actualOrdinaryChart_compact_integrable_iff S.completion S.metricData.metric S.measure
      hS.volume q P hP hPQ _).mp hF,
    (actualOrdinaryChart_compact_integrable_iff S.completion S.metricData.metric S.measure
      hS.volume q P hP hPQ _).mp hG,?_⟩
  have hFi := actualOrdinaryChart_compact_integral S.completion S.metricData.metric S.measure
    hS.volume q P hP hPQ (actualBoundarySuspensionMetricPairing S circle0 side anchor u chiTime a)
  have hGi := actualOrdinaryChart_compact_integral S.completion S.metricData.metric S.measure
    hS.volume q P hP hPQ (actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
      (actualPhysicalCovariantTimeTest S circle0 side anchor a))
  rw [← himage,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    (actualBoundarySuspension_time_pairings_zero_outside S hS circle0 side anchor
      a ha C hC hCend hsupp u chi chiTime x hx).1)] at hFi
  rw [← himage,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    (actualBoundarySuspension_time_pairings_zero_outside S hS circle0 side anchor
      a ha C hC hCend hsupp u chi chiTime x hx).2)] at hGi
  exact hFi.symm.trans (hw.2.2.trans (congrArg (fun r : ℝ => -r) hGi))

def actualOrdinarySuspensionTimeValueIntegrand (q : ASDGeometry.Complement S.completion)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chiTime : ℝ → ℝ)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) (z : Model 4) : ℝ :=
  let beta := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime
  ∑ b : Fin 4, ∑ d : Fin 4, ordinaryScalarGreenWeight S.metricData.metric q b d z *
    inner ℝ (actualOrdinaryOneValue S q beta b z) (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d))

def actualOrdinarySuspensionTimeTestIntegrand (q : ASDGeometry.Complement S.completion)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) (z : Model 4) : ℝ :=
  let alpha := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  ∑ b : Fin 4, ∑ d : Fin 4, ordinaryScalarGreenWeight S.metricData.metric q b d z *
    inner ℝ (actualOrdinaryOneValue S q alpha b z) (actualOrdinaryModelTimeDerivative S circle0 side anchor q T d z)

include hS in
theorem exists_actualBoundarySuspension_ordinary_weakTime
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ U : Set (Model 4), IsOpen U ∧ extChartAt (𝓡 4) q q ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∀ (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
          (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
          tsupport chi ⊆ Ioi (1 : ℝ) →
          Integrable (actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T) ∧
          Integrable (actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T) ∧
            (∫ z, actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T z) =
              -(∫ z, actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T z) := by
  obtain ⟨U,hU,hqU,hUQ,hUtail,hreal⟩ := exists_actualOrdinaryPhysicalEndTests S side q hqtail
  refine ⟨U,hU,hqU,hUQ,hUtail,?_⟩
  intro T hT hTc hTs
  obtain ⟨a,ha,C,hC,hCtail,hsupp,himage,hmodel⟩ := hreal 1 T hT hTc hTs
  intro u chi chiTime hchi hchiTime hcchi hs
  have hCend := hCtail.trans (actualPhysicalTailSet_subset_end S side)
  have hw := actualBoundarySuspension_ordinaryChart_weakTime S hS circle0 side anchor q
    (tsupport T) hTc (fun z hz => (hUQ (hTs hz)).1) a ha C hC hCend hsupp himage
    u chi chiTime hchi hchiTime hcchi hs
  have heF : (fun z => ordinaryVolumeDensity S.metricData.metric q z*
      actualBoundarySuspensionMetricPairing S circle0 side anchor u chiTime a ((extChartAt (𝓡 4) q).symm z)) =ᵐ[
        volume.restrict (tsupport T)] actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T := by
    filter_upwards [ae_restrict_mem (isClosed_tsupport T).measurableSet] with z hz
    have hval (d : Fin 4) : ordinaryTensorCoefficient S q a (fun _ => d) z =
        T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d) :=
      congrArg (fun L => L (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d)) (hmodel z (hTs hz))
    rw [actualBoundarySuspensionMetricPairing_ordinary S circle0 side anchor hS q z
      (hUQ (hTs hz)) (hUtail z (hTs hz))]
    simp only [hval,actualOrdinarySuspensionTimeValueIntegrand,ordinaryScalarGreenWeight,Finset.mul_sum,mul_assoc]
  have heG : (fun z => ordinaryVolumeDensity S.metricData.metric q z*
      actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
        (actualPhysicalCovariantTimeTest S circle0 side anchor a) ((extChartAt (𝓡 4) q).symm z)) =ᵐ[
        volume.restrict (tsupport T)] actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T := by
    filter_upwards [ae_restrict_mem (isClosed_tsupport T).measurableSet] with z hz
    have hgerm : (fun y => nativeFixedChartModelTensor AdjointModel q a ((extChartAt (𝓡 4) q).symm y)) =ᶠ[𝓝 z] T :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds (hTs hz)) (fun y hy => hmodel y hy)
    rw [actualBoundarySuspensionTimePairing_ordinary_model_germ S circle0 side anchor hS q z
      (hUQ (hTs hz)) (hUtail z (hTs hz)) u chi a ha T hgerm]
    simp only [actualOrdinarySuspensionTimeTestIntegrand,ordinaryScalarGreenWeight,Finset.mul_sum,mul_assoc]
  have hF : IntegrableOn (actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T)
      (tsupport T) := hw.1.congr heF
  have hG : IntegrableOn (actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T)
      (tsupport T) := hw.2.1.congr heG
  have hFzero (z) (hz : z ∉ tsupport T) :
      actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T z=0 := by
    simp only [actualOrdinarySuspensionTimeValueIntegrand,image_eq_zero_of_notMem_tsupport hz,
      ContinuousMultilinearMap.zero_apply,inner_zero_right,mul_zero,Finset.sum_const_zero]
  have hGzero (z) (hz : z ∉ tsupport T) :
      actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T z=0 := by
    simp only [actualOrdinarySuspensionTimeTestIntegrand,
      actualOrdinaryModelTimeDerivative_zero_of_notMem_tsupport S circle0 side anchor q T z hz,
      inner_zero_right,mul_zero,Finset.sum_const_zero]
  refine ⟨hF.integrable_of_forall_notMem_eq_zero hFzero,
    hG.integrable_of_forall_notMem_eq_zero hGzero,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hGzero]
  exact (integral_congr_ae heF).symm.trans (hw.2.2.trans
    (congrArg (fun r : ℝ => -r) (integral_congr_ae heG)))

#print axioms actualBoundarySuspension_ordinaryChart_weakTime
#print axioms exists_actualBoundarySuspension_ordinary_weakTime
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionOrdinaryTimeIntegral
end

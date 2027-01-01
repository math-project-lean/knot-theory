import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionNormalTimeReadout
import KnotHolonomy.ContractRevision20261029.ActualNormalCovariantMaximalWeak
import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCompactSupport

/-! The genuine weak time equation in the original normal nu*rho volume.
Geometry chooses the actual injective sheet before all tests, original
boundary H values and cutoffs. The actual variable time lift and full
reference/Levi-Civita derivative of the SAME test remain in the equation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionNormalTimeIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndTranslation NativeEndParameterGeometry
open NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor NativeNormalCoverMetricGram
open NativeNormalChartVolume NativeOrbifoldBaseDifferential
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open ActualEndSmoothTestReadout ActualEndCompactTestExtension ActualEndTestTransposeFirstJet
open ActualSupportedEndSuspension ActualBoundarySuspensionPhysicalTime
open ActualPhysicalMaximalPairingSupport ActualNormalSheetIntegral ActualNormalVolumeMaximalWeak
open ActualNormalCovariantMaximalWeak ActualNormalPhysicalTestJets ActualNormalTransposeCompactSupport
open ActualBoundarySuspensionNormalTimeReadout ActualNormalTransposeCovariantPairing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualBoundarySuspension_time_pairings_zero_outside
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∉ C) :
    actualBoundarySuspensionMetricPairing S z0 side anchor u chiTime a q = 0 ∧
    actualBoundarySuspensionMetricPairing S z0 side anchor u chi
      (actualPhysicalCovariantTimeTest S z0 side anchor a) q = 0 := by
  by_cases ht : q ∈ actualPhysicalTailSet S side
  · obtain ⟨p,hp,rfl⟩ := ht
    constructor
    · rw [actualBoundarySuspensionMetricPairing_atPoint S hS z0 side anchor u chiTime a p hp,
        actualEndSignedTestReadout_zero S.bundle nu z0 (if side then 1 else -1) side a p (hsupp _ hq)]
      simp
    · rw [actualBoundarySuspensionMetricPairing_atPoint S hS z0 side anchor u chi _ p hp,
        actualPhysicalCovariantTimeTest_readout,
        ← actualEndTestTimeDerivative_eq_firstJet S.bundle S.adjoint nu S.metricData hS.metric
          S.reference S.nativeAdjoint S.boundary hS.ends z0 (if side then 1 else -1)
          side anchor a ha C hC hCend hsupp p hp]
      have hn := actualEndRealTimeTest_notMem_tsupport S z0 side anchor a C hC hCend hsupp
        (if side then 1 else -1) p hq
      have hz := image_eq_zero_of_notMem_tsupport (fun h => hn
        (actualProductTestTimeDerivative_tsupport _ _ h))
      rw [hz,inner_zero_right]
  · exact ⟨actualBoundarySuspensionMetricPairing_zero_off_tail S z0 side anchor u chiTime a q ht,
      actualBoundarySuspensionMetricPairing_zero_off_tail S z0 side anchor u chi
        (actualPhysicalCovariantTimeTest S z0 side anchor a) q ht⟩

include hS in
theorem actualBoundarySuspension_normalSheet_weakTime
    (s : Completion.Surface disk) (q0 : ASDGeometry.Complement S.completion)
    (P : Set (Model 4)) (hP : MeasurableSet P)
    (hPoff : P ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) P)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (himage : C = coverBaseExtension S.bundle (S.atlas.charts s) q0 '' P)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    let F := actualBoundarySuspensionMetricPairing S z0 side anchor u chiTime a
    let G := actualBoundarySuspensionMetricPairing S z0 side anchor u chi
      (actualPhysicalCovariantTimeTest S z0 side anchor a)
    IntegrableOn (actualNormalSheetPairing S s q0 F) P ∧
    IntegrableOn (actualNormalSheetPairing S s q0 G) P ∧
      (∫ z in P, actualNormalSheetPairing S s q0 F z) =
        -(∫ z in P, actualNormalSheetPairing S s q0 G z) := by
  dsimp only
  have hw := actualBoundarySuspension_physical_weak_covariant_time S hS z0 side anchor
    a ha C hC hCend hsupp u chi chiTime hchi hchiTime hcchi hs
  have hF := hw.1.integrableOn (s := C)
  have hG := hw.2.1.integrableOn (s := C)
  rw [himage] at hF hG
  refine ⟨(actualAtlasNormalSheet_integrable_iff S hS s q0 P hP hPoff hinj _).mp hF,
    (actualAtlasNormalSheet_integrable_iff S hS s q0 P hP hPoff hinj _).mp hG,?_⟩
  have hFi := actualAtlasNormalSheet_integral S hS s q0 P hP hPoff hinj
    (actualBoundarySuspensionMetricPairing S z0 side anchor u chiTime a)
  have hGi := actualAtlasNormalSheet_integral S hS s q0 P hP hPoff hinj
    (actualBoundarySuspensionMetricPairing S z0 side anchor u chi
      (actualPhysicalCovariantTimeTest S z0 side anchor a))
  rw [← himage,setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq =>
    (actualBoundarySuspension_time_pairings_zero_outside S hS z0 side anchor
      a ha C hC hCend hsupp u chi chiTime q hq).1)] at hFi
  rw [← himage,setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq =>
    (actualBoundarySuspension_time_pairings_zero_outside S hS z0 side anchor
      a ha C hC hCend hsupp u chi chiTime q hq).2)] at hGi
  exact hFi.symm.trans (hw.2.2.trans (congrArg (fun r : ℝ => -r) hGi))

def actualNormalSuspensionTimeValueIntegrand (s : Completion.Surface disk)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chiTime : ℝ → ℝ)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹
  let beta := nativeNormalTensorPullback S s
    (actualSignedBoundarySuspension S (if side then 1 else -1) z0 side anchor u chiTime)
  (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z*
    (∑ i : Fin 4, ∑ j : Fin 4, H i j * inner ℝ
      (beta z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
      (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)))

def actualNormalSuspensionTimeTestIntegrand (s : Completion.Surface disk)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹
  let alpha := nativeNormalTensorPullback S s
    (actualSignedBoundarySuspension S (if side then 1 else -1) z0 side anchor u chi)
  let X := actualNormalEndFrameExtension S hS s z0 side anchor z 0
  (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z*
    (∑ i : Fin 4, ∑ j : Fin 4, H i j * inner ℝ
      (alpha z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
      (actualReferenceCoverCovariantTensor S hS s T z ![X,EuclideanSpace.basisFun (Fin 4) ℝ j]))

/-- Original geometry selects the sheet before every test and boundary
value. On it the SAME actual time lift, original metric density and full
test covariant derivative give the genuine normal weak time equation. -/
theorem exists_actualBoundarySuspension_normal_weakTime
    (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ z.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∀ (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
          (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
          tsupport chi ⊆ Ioi (1 : ℝ) →
          Integrable (actualNormalSuspensionTimeValueIntegrand S z0 side anchor s u chiTime T) ∧
          Integrable (actualNormalSuspensionTimeTestIntegrand S hS z0 side anchor s u chi T) ∧
            (∫ y, actualNormalSuspensionTimeValueIntegrand S z0 side anchor s u chiTime T y) =
              -(∫ y, actualNormalSuspensionTimeTestIntegrand S hS z0 side anchor s u chi T y) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨U,hU,hzU,hUoff,hinj,hreal⟩ :=
    exists_actualNormalVolumeMaximalWeak S hS s side z hztail z0 anchor
  refine ⟨U,hU,hzU,hUoff,?_⟩
  intro T hT hTc hTs
  obtain ⟨a,ha,C,hC,hCend,hsupp,hCtail,himage,hjets,_⟩ := hreal T hT hTc hTs
  intro u chi chiTime hchi hchiTime hcchi hs
  let q0 := coverPoint nu (S.atlas.charts s).chart z
  have hw := actualBoundarySuspension_normalSheet_weakTime S hS z0 side anchor s q0
    (tsupport T) (isClosed_tsupport T).measurableSet (hTs.trans hUoff) (hinj.mono hTs)
    a ha C hC hCend hsupp himage u chi chiTime hchi hchiTime hcchi hs
  have hpoint (y : Model 4) (hy : y ∈ tsupport T) :
      coverPoint nu (S.atlas.charts s).chart ⟨y,hUoff (hTs hy)⟩ ∈ actualPhysicalTailSet S side := by
    apply hCtail
    rw [himage]
    exact ⟨y,hy,coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 ⟨y,hUoff (hTs hy)⟩⟩
  have heF : actualNormalSheetPairing S s q0
      (actualBoundarySuspensionMetricPairing S z0 side anchor u chiTime a) =ᵐ[
        volume.restrict (tsupport T)]
      actualNormalSuspensionTimeValueIntegrand S z0 side anchor s u chiTime T := by
    filter_upwards [ae_restrict_mem (isClosed_tsupport T).measurableSet] with y hy
    let yy : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y,hUoff (hTs hy)⟩
    unfold actualNormalSheetPairing actualNormalSuspensionTimeValueIntegrand
    rw [coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 yy,
      actualBoundarySuspensionMetricPairing_normal S hS z0 side anchor s u chiTime a yy (hpoint y hy),
      (hjets yy (hTs hy)).1]
  have heG : actualNormalSheetPairing S s q0
      (actualBoundarySuspensionMetricPairing S z0 side anchor u chi
        (actualPhysicalCovariantTimeTest S z0 side anchor a)) =ᵐ[volume.restrict (tsupport T)]
      actualNormalSuspensionTimeTestIntegrand S hS z0 side anchor s u chi T := by
    filter_upwards [ae_restrict_mem (isClosed_tsupport T).measurableSet] with y hy
    let yy : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y,hUoff (hTs hy)⟩
    have hjet : actualReferenceCoverCovariantTensor S hS s (nativeNormalTensorPullback S s a) y =
        actualReferenceCoverCovariantTensor S hS s T y := by
      apply actualReferenceCoverCovariantTensor_congr_germ
      filter_upwards [hU.mem_nhds (hTs hy)] with t ht
      exact (hjets ⟨t,hUoff ht⟩ ht).1
    unfold actualNormalSheetPairing actualNormalSuspensionTimeTestIntegrand
    rw [coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 yy,
      actualBoundarySuspensionTimePairing_normal S hS z0 side anchor s u chi a ha yy (hpoint y hy),hjet]
    simp only [actualNormalEndFrameExtension,dif_pos (hUoff (hTs hy))]
    rfl
  have hF : IntegrableOn (actualNormalSuspensionTimeValueIntegrand S z0 side anchor s u chiTime T)
      (tsupport T) := hw.1.congr heF
  have hG : IntegrableOn (actualNormalSuspensionTimeTestIntegrand S hS z0 side anchor s u chi T)
      (tsupport T) := hw.2.1.congr heG
  have hFzero (y) (hy : y ∉ tsupport T) :
      actualNormalSuspensionTimeValueIntegrand S z0 side anchor s u chiTime T y = 0 := by
    simp only [actualNormalSuspensionTimeValueIntegrand,image_eq_zero_of_notMem_tsupport hy,
      ContinuousMultilinearMap.zero_apply,inner_zero_right,mul_zero,Finset.sum_const_zero]
  have hGzero (y) (hy : y ∉ tsupport T) :
      actualNormalSuspensionTimeTestIntegrand S hS z0 side anchor s u chi T y = 0 := by
    simp only [actualNormalSuspensionTimeTestIntegrand,
      actualReferenceCoverCovariantTensor_zero_of_notMem_tsupport S hS s T y hy,
      ContinuousMultilinearMap.zero_apply,inner_zero_right,mul_zero,Finset.sum_const_zero]
  refine ⟨hF.integrable_of_forall_notMem_eq_zero hFzero,
    hG.integrable_of_forall_notMem_eq_zero hGzero,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hGzero]
  exact (integral_congr_ae heF).symm.trans
    (hw.2.2.trans (congrArg (fun r : ℝ => -r) (integral_congr_ae heG)))

#print axioms actualBoundarySuspension_normalSheet_weakTime
#print axioms exists_actualBoundarySuspension_normal_weakTime
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionNormalTimeIntegral
end

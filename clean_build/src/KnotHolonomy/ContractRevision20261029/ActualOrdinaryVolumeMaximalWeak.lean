import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalEndTests
import KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalPairingSupport

/-! The original physical maximal equation in an ordinary chart, on the
exact compact carrier of the same realized model test. Both pairings are
absolute L1. Whole-space statements use the actual carrier indicator;
no assertion is made about auxiliary chart-inverse values off its target. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryVolumeMaximalWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeEndParameterGeometry NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualOrdinaryPhysicalEndTests ActualOrdinaryCompactIntegral ActualCompactEndChartTests
open ActualPhysicalMaximalWeakPairing ActualPhysicalMaximalPairingSupport

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualOrdinaryPhysicalPairing (q : ASDGeometry.Complement S.completion)
    (F : ASDGeometry.Complement S.completion → ℝ) (z : Model 4) : ℝ :=
  Real.sqrt (ASDGeometry.chartMetricGram S.completion S.metricData.metric q z).det *
    F ((extChartAt (𝓡 4) q).symm z)

theorem actualMaximalGraph_ordinaryVolume_integral
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : P ⊆ (extChartAt (𝓡 4) q).target)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ x ∉ C, a x = 0)
    (hCtail : C ⊆ actualPhysicalTailSet S side) (himage : C = (extChartAt (𝓡 4) q).symm '' P)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    let F := actualPhysicalTransposePairing S hS circle0 side anchor a ha C hC hCend hsupp u chi
    let G := actualPhysicalSourcePairing S circle0 side anchor a u w chi chiTime
    IntegrableOn (actualOrdinaryPhysicalPairing S q F) P ∧
      IntegrableOn (actualOrdinaryPhysicalPairing S q G) P ∧
      (∫ z in P, actualOrdinaryPhysicalPairing S q F z) =
        ∫ z in P, actualOrdinaryPhysicalPairing S q G z := by
  let F := actualPhysicalTransposePairing S hS circle0 side anchor a ha C hC hCend hsupp u chi
  let G := actualPhysicalSourcePairing S circle0 side anchor a u w chi chiTime
  have hL1 := actualPhysicalMaximal_pairings_integrable S hS circle0 side anchor a ha C hC hCend hsupp
    u w chi chiTime hchi hchiTime hcchi
  have hF : IntegrableOn F ((extChartAt (𝓡 4) q).symm '' P) S.measure := by
    rw [← himage]
    exact hL1.1.mono_set hCtail
  have hG : IntegrableOn G ((extChartAt (𝓡 4) q).symm '' P) S.measure := by
    rw [← himage]
    exact hL1.2.mono_set hCtail
  refine ⟨(actualOrdinaryChart_compact_integrable_iff S.completion S.metricData.metric S.measure
      hS.volume q P hP hPQ F).mp hF,
    (actualOrdinaryChart_compact_integrable_iff S.completion S.metricData.metric S.measure
      hS.volume q P hP hPQ G).mp hG,?_⟩
  have heq := actualMaximalGraph_physicalWeak_compact_integral S hS circle0 side anchor a ha C hC hCend hsupp
    u w chi chiTime hchi hchiTime hcchi hCtail huw hs
  have hTF : (∫ x in C, F x ∂S.measure) = ∫ z in P, actualOrdinaryPhysicalPairing S q F z := by
    rw [himage]
    exact actualOrdinaryChart_compact_integral S.completion S.metricData.metric S.measure hS.volume q P hP hPQ F
  have hTG : (∫ x in C, G x ∂S.measure) = ∫ z in P, actualOrdinaryPhysicalPairing S q G z := by
    rw [himage]
    exact actualOrdinaryChart_compact_integral S.completion S.metricData.metric S.measure hS.volume q P hP hPQ G
  exact hTF.symm.trans (heq.trans hTG)

theorem exists_actualOrdinaryVolumeMaximalWeak
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ U : Set (Model 4), IsOpen U ∧ extChartAt (𝓡 4) q q ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a),
          ∃ (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
            (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ x ∉ C, a x = 0),
            C ⊆ actualPhysicalTailSet S side ∧ C = (extChartAt (𝓡 4) q).symm '' tsupport T ∧
            (∀ z ∈ U, nativeFixedChartModelTensor AdjointModel q a ((extChartAt (𝓡 4) q).symm z) = T z) ∧
            ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
              (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
              (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
                (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
              tsupport chi ⊆ Ioi (1 : ℝ) →
              let F := actualOrdinaryPhysicalPairing S q
                (actualPhysicalTransposePairing S hS circle0 side anchor a ha C hC hCend hsupp u chi)
              let G := actualOrdinaryPhysicalPairing S q
                (actualPhysicalSourcePairing S circle0 side anchor a u w chi chiTime)
              IntegrableOn F (tsupport T) ∧ IntegrableOn G (tsupport T) ∧
                (∫ z in tsupport T, F z) = (∫ z in tsupport T, G z) ∧
                Integrable ((tsupport T).indicator F) ∧ Integrable ((tsupport T).indicator G) ∧
                (∫ z, (tsupport T).indicator F z) = ∫ z, (tsupport T).indicator G z := by
  obtain ⟨U,hU,hqU,hUQ,hUtail,hreal⟩ := exists_actualOrdinaryPhysicalEndTests S side q hqtail
  refine ⟨U,hU,hqU,hUQ,hUtail,?_⟩
  intro T hT hTc hTs
  obtain ⟨a,ha,C,hC,hCtail,hsupp,himage,hmodel⟩ := hreal 1 T hT hTc hTs
  have hCend : C ⊆ physicalEndOpen S.completion side :=
    hCtail.trans (actualPhysicalTailSet_subset_end S side)
  refine ⟨a,ha,C,hC,hCend,hsupp,hCtail,himage,hmodel,?_⟩
  intro u w chi chiTime hchi hchiTime hcchi huw hs
  have hw := actualMaximalGraph_ordinaryVolume_integral S hS q (tsupport T) hTc
    (fun z hz => (hUQ (hTs hz)).1) circle0 side anchor a ha C hC hCend hsupp hCtail himage
    u w chi chiTime hchi hchiTime hcchi huw hs
  refine ⟨hw.1,hw.2.1,hw.2.2,?_,?_,?_⟩
  · exact (integrable_indicator_iff (isClosed_tsupport T).measurableSet).mpr hw.1
  · exact (integrable_indicator_iff (isClosed_tsupport T).measurableSet).mpr hw.2.1
  · rw [integral_indicator (isClosed_tsupport T).measurableSet,
      integral_indicator (isClosed_tsupport T).measurableSet]
    exact hw.2.2

#print axioms actualMaximalGraph_ordinaryVolume_integral
#print axioms exists_actualOrdinaryVolumeMaximalWeak
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryVolumeMaximalWeak
end

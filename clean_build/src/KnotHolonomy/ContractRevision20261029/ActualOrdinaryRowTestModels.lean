import KnotHolonomy.ContractRevision20261029.ActualOrdinaryDualRowTests
import KnotHolonomy.ContractRevision20261029.ActualNormalRowTestModels

set_option synthInstance.maxHeartbeats 1000000

/-! Smooth compact tests for the SAME ordinary-chart four rows. Only
the original chart target is used for metric regularity and positivity.
Outside the compact test support, a zero germ supplies smoothness. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowTestModels
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration
open ActualNormalRowTestModels ActualSelfDualMetricDualPairing ActualPhysicalAlternatingTestProjection

theorem contDiff_of_contDiffOn_tsupport {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → W) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : tsupport f ⊆ U) : ContDiff ℝ ∞ f := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hz)
  · have hzero : z ∉ tsupport f := fun hh => hz (hs hh)
    apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hzero] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualOrdinaryDensityNormalizedTest (q : ASDGeometry.Complement S.completion)
    (psi : Model 4 → AdjointModel) (z : Model 4) : AdjointModel :=
  (ordinaryVolumeDensity S.metricData.metric q z)⁻¹ • psi z

theorem actualOrdinaryDensityNormalizedTest_support (q : ASDGeometry.Complement S.completion)
    (psi : Model 4 → AdjointModel) :
    Function.support (actualOrdinaryDensityNormalizedTest S q psi) ⊆ Function.support psi := by
  intro z hz
  contrapose! hz
  simp only [mem_support,not_ne_iff,actualOrdinaryDensityNormalizedTest] at *
  rw [hz,smul_zero]

theorem actualOrdinaryDensityNormalizedTest_contDiff (q : ASDGeometry.Complement S.completion)
    (psi : Model 4 → AdjointModel) (hpsi : ContDiff ℝ ∞ psi)
    (hs : tsupport psi ⊆ (extChartAt (𝓡 4) q).target) :
    ContDiff ℝ ∞ (actualOrdinaryDensityNormalizedTest S q psi) := by
  apply contDiff_of_contDiffOn_tsupport _ _ (isOpen_extChartAt_target (I := 𝓡 4) q)
  · apply ((ordinaryVolumeDensity_contDiffOn S.metricData.metric q).inv ?_).smul hpsi.contDiffOn
    intro z hz
    exact (Real.sqrt_pos.mpr (actualChartMetric_det_pos S.metricData.metric q z hz)).ne'
  · exact (closure_mono (actualOrdinaryDensityNormalizedTest_support S q psi)).trans hs

def actualOrdinaryMetricDualFrozen (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (i : Fin 4) (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  ∑ a : Fin 4, (∑ b : Fin 4,
      nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 b i *
        chartMetric S.metricData.metric q z b a) •
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.coord a).toContinuousLinearMap

theorem actualOrdinaryMetricDualFrozen_contDiffOn (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (i : Fin 4) :
    ContDiffOn ℝ ∞ (actualOrdinaryMetricDualFrozen S q z0 i) (extChartAt (𝓡 4) q).target := by
  apply ContDiffOn.sum
  intro a _
  have hc : ContDiffOn ℝ ∞ (fun z => ∑ b : Fin 4,
      nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 b i *
        chartMetric S.metricData.metric q z b a) (extChartAt (𝓡 4) q).target := by
    apply ContDiffOn.sum
    intro b _
    exact contDiffOn_const.mul (S.metricData.metric.coefficients_smooth q b a)
  exact hc.smul contDiffOn_const

def actualOrdinaryRowRawTwoModel (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (r : Fin 4) (psi : Model 4 → AdjointModel) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  Fin.cases 0 (fun k => ((realCovectorWedge
    (actualOrdinaryMetricDualFrozen S q z0 (ASDGeometry.pairFirst (fourRowLowIndex k)) z)
    (actualOrdinaryMetricDualFrozen S q z0 (ASDGeometry.pairSecond (fourRowLowIndex k)) z)).smulRight
      (psi z)).toContinuousMultilinearMap) r

theorem actualOrdinaryRowRawTwoModel_support (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (r : Fin 4) (psi : Model 4 → AdjointModel) :
    Function.support (actualOrdinaryRowRawTwoModel S q z0 r psi) ⊆ Function.support psi := by
  intro z hz
  contrapose! hz
  have hz0 : psi z = 0 := notMem_support.mp hz
  apply notMem_support.mpr
  refine Fin.cases rfl (fun k => ?_) r
  apply ContinuousMultilinearMap.ext
  intro v
  change (_ : ℝ) • psi z = 0
  rw [hz0,smul_zero]

theorem actualOrdinaryRowRawTwoModel_contDiffOn (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (r : Fin 4) (psi : Model 4 → AdjointModel) (hpsi : ContDiff ℝ ∞ psi) :
    ContDiffOn ℝ ∞ (actualOrdinaryRowRawTwoModel S q z0 r psi) (extChartAt (𝓡 4) q).target := by
  refine Fin.cases (by exact contDiffOn_const) (fun k => ?_) r
  have hwedge : ContDiffOn ℝ ∞ (fun z => realCovectorWedge
      (actualOrdinaryMetricDualFrozen S q z0 (ASDGeometry.pairFirst (fourRowLowIndex k)) z)
      (actualOrdinaryMetricDualFrozen S q z0 (ASDGeometry.pairSecond (fourRowLowIndex k)) z))
        (extChartAt (𝓡 4) q).target := by
    intro z hz
    exact (realCovectorWedge_contDiffAt _ _ z
      ((actualOrdinaryMetricDualFrozen_contDiffOn S q z0 _).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hz))
      ((actualOrdinaryMetricDualFrozen_contDiffOn S q z0 _).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hz))).contDiffWithinAt
  have hscalar := (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ)
    (E := Model 4) (F := ℝ) (ι := Fin 2)).toContinuousLinearMap.contDiff.comp_contDiffOn hwedge
  exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 => Model 4) AdjointModel).contDiff.comp_contDiffOn
    hscalar).clm_apply hpsi.contDiffOn

theorem actualOrdinaryRowRawTwoModel_contDiff (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (r : Fin 4) (psi : Model 4 → AdjointModel) (hpsi : ContDiff ℝ ∞ psi)
    (hs : tsupport psi ⊆ (extChartAt (𝓡 4) q).target) :
    ContDiff ℝ ∞ (actualOrdinaryRowRawTwoModel S q z0 r psi) :=
  contDiff_of_contDiffOn_tsupport _ _ (isOpen_extChartAt_target (I := 𝓡 4) q)
    (actualOrdinaryRowRawTwoModel_contDiffOn S q z0 r psi hpsi)
    ((closure_mono (actualOrdinaryRowRawTwoModel_support S q z0 r psi)).trans hs)

#print axioms actualOrdinaryDensityNormalizedTest_contDiff
#print axioms actualOrdinaryMetricDualFrozen_contDiffOn
#print axioms actualOrdinaryRowRawTwoModel_contDiff
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowTestModels
end

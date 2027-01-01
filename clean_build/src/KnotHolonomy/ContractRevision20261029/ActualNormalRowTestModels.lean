import KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity
import KnotHolonomy.ContractRevision20261029.ActualNormalDualRowTests
import KnotHolonomy.ContractRevision20261029.ActualPhysicalAlternatingTestProjection

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-! Actual smooth compact normal row-test models. The original nu*rho
is globally positive and smooth; its reciprocal normalizes a compact
test without enlarging its support. The frozen frame is fixed at z0.
No varying preferred orthonormal frame is differentiated. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRowTestModels
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeNormalCoverMetricRegularity
open NativeNormalCoverMetricGram NativeNormalCoverLeviCivita NativeNormalChartVolume
open NativeCanonicalNormalTensor NativeNormalCoverTangentBasis NativeReferenceCoverEnergy
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open ActualNormalCoverDensity ActualNormalPhysicalFourRowDictionary ActualNormalDualRowTests
open ActualSelfDualMetricDualPairing ActualPhysicalAlternatingTestProjection

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalFullDensity (s : Completion.Surface disk) (z : Model 4) : ℝ :=
  (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z

include hS in
theorem actualNormalFullDensity_pos (s : Completion.Surface disk) (z : Model 4) :
    0 < actualNormalFullDensity S s z := by
  rw [actualNormalFullDensity,← actualCoverMetricGram_sqrt_det nu hS.metric.1
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z]
  exact Real.sqrt_pos.mpr (actualCoverMetricGram_det_pos nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z)

include hS in
theorem actualNormalFullDensity_contDiff (s : Completion.Surface disk) :
    ContDiff ℝ ∞ (actualNormalFullDensity S s) := by
  have he : actualNormalFullDensity S s = fun z => Real.sqrt
      (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z).det :=
    funext (fun z => (actualCoverMetricGram_sqrt_det nu hS.metric.1
      (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z).symm)
  rw [he]
  exact (actualCoverMetricGram_det_contDiff nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s)).sqrt
      (fun z => (actualCoverMetricGram_det_pos nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z).ne')

def actualNormalDensityNormalizedTest (s : Completion.Surface disk)
    (psi : Model 4 → AdjointModel) (z : Model 4) : AdjointModel :=
  (actualNormalFullDensity S s z)⁻¹ • psi z

include hS in
theorem actualNormalDensityNormalizedTest_contDiff (s : Completion.Surface disk)
    (psi : Model 4 → AdjointModel) (hpsi : ContDiff ℝ ∞ psi) :
    ContDiff ℝ ∞ (actualNormalDensityNormalizedTest S s psi) :=
  ((actualNormalFullDensity_contDiff S hS s).inv
    (fun z => (actualNormalFullDensity_pos S hS s z).ne')).smul hpsi

theorem actualNormalDensityNormalizedTest_support (s : Completion.Surface disk)
    (psi : Model 4 → AdjointModel) :
    Function.support (actualNormalDensityNormalizedTest S s psi) ⊆ Function.support psi := by
  intro z hz
  contrapose! hz
  simp only [mem_support,not_ne_iff,actualNormalDensityNormalizedTest] at *
  rw [hz,smul_zero]

def actualNormalRowScalarModel (r : Fin 4) (psi : Model 4 → AdjointModel) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel :=
  (continuousMultilinearCurryFin0 ℝ (Model 4) AdjointModel).symm
    (Fin.cases (-psi z) (fun _ => 0) r)

theorem actualNormalRowScalarModel_contDiff (r : Fin 4)
    (psi : Model 4 → AdjointModel) (hpsi : ContDiff ℝ ∞ psi) :
    ContDiff ℝ ∞ (actualNormalRowScalarModel r psi) := by
  refine Fin.cases ?_ (fun k => ?_) r
  · exact (continuousMultilinearCurryFin0 ℝ (Model 4) AdjointModel).symm.toContinuousLinearEquiv.contDiff.comp hpsi.neg
  · change ContDiff ℝ ∞ (fun _ : Model 4 =>
      (continuousMultilinearCurryFin0 ℝ (Model 4) AdjointModel).symm (0 : AdjointModel))
    exact contDiff_const

def actualNormalRowRawTwoModel (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  Fin.cases 0 (fun k => ((realCovectorWedge
    (actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z
      (normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst (fourRowLowIndex k))))
    (actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z
      (normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond (fourRowLowIndex k))))).smulRight (psi z)).toContinuousMultilinearMap) r

include hS in
theorem actualNormalRowRawTwoModel_contDiff (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (hpsi : ContDiff ℝ ∞ psi) :
    ContDiff ℝ ∞ (actualNormalRowRawTwoModel S s z0 r psi) := by
  refine Fin.cases ?_ (fun k => ?_) r
  · change ContDiff ℝ ∞ (fun _ : Model 4 =>
      (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel))
    exact contDiff_const
  have hmetric := actualCoverMetricTensor_contDiff nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s)
  have hwedge : ContDiff ℝ ∞ (fun z : Model 4 => realCovectorWedge
      (actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z
        (normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst (fourRowLowIndex k))))
      (actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z
        (normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond (fourRowLowIndex k))))) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    exact realCovectorWedge_contDiffAt _ _ z
      (hmetric.clm_apply contDiff_const).contDiffAt (hmetric.clm_apply contDiff_const).contDiffAt
  have hscalar := (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ)
    (E := Model 4) (F := ℝ) (ι := Fin 2)).toContinuousLinearMap.contDiff.comp hwedge
  exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 => Model 4) AdjointModel).contDiff.comp
    hscalar).clm_apply hpsi

theorem actualNormalRowScalarModel_support (r : Fin 4) (psi : Model 4 → AdjointModel) :
    Function.support (actualNormalRowScalarModel r psi) ⊆ Function.support psi := by
  intro z hz
  contrapose! hz
  have hz0 : psi z = 0 := notMem_support.mp hz
  apply notMem_support.mpr
  refine Fin.cases ?_ (fun k => ?_) r <;>
    simp only [actualNormalRowScalarModel,Fin.cases_zero,Fin.cases_succ,hz0,neg_zero,map_zero]

theorem actualNormalRowRawTwoModel_support (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (psi : Model 4 → AdjointModel) :
    Function.support (actualNormalRowRawTwoModel S s z0 r psi) ⊆ Function.support psi := by
  intro z hz
  contrapose! hz
  have hz0 : psi z = 0 := notMem_support.mp hz
  apply notMem_support.mpr
  refine Fin.cases rfl (fun k => ?_) r
  apply ContinuousMultilinearMap.ext
  intro v
  change (_ : ℝ) • psi z = 0
  rw [hz0,smul_zero]

#print axioms actualNormalFullDensity_pos
#print axioms actualNormalDensityNormalizedTest_contDiff
#print axioms actualNormalRowRawTwoModel_contDiff
#print axioms actualNormalRowRawTwoModel_support
end KnotHolonomy.ContractRevision20261029.ActualNormalRowTestModels
end

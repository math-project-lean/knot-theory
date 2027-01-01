import KnotHolonomy.ContractRevision20261021.ActualCurvatureChartFourierTwo
import KnotHolonomy.ContractRevision20261021.ActualCurvatureChartBianchiSourceTwo
import KnotHolonomy.ContractRevision20261021.ActualCurvatureChartBianchi
import KnotHolonomy.ContractRevision20261021.ActualSolutionASD
import KnotHolonomy.ContractRevision20261020.NativeActualChartHodgeGain

/-! SOURCE CANDIDATE. The SAME physical E21 curvature gains H3 on every
ordinary chart from its derived H2, the SAME cyclic forcing's derived H2,
its actual ASD equation and genuine weak Bianchi. No old vector Lp,
replacement field, regularity input or choice of continuous null-set
values is used. The generic variable-metric Hodge estimate is reused. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureChartRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualSolutionASD
open KnotHolonomy.ContractRevision20261021.ActualCurvatureChartBianchi
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance actualChartGainMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance actualChartGainBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCurvature_localFourier_three_neighborhood
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) (z₀ : Model 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    z₀ ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q →
    ∃ Q : Set (Model 4), IsOpen Q ∧ z₀ ∈ Q ∧
      Q ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q ∧
      ∀ index : Fin 2 → Fin 4, nativeLocalFourierSobolev Q
        (tensorCoefficient ASDAdjoint.AdjointModel
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) q index out) 3 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hz₀
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  let F := actualCurvature S hS u
  let a := canonicalBackground S hS u.val
  let U : Set (Model 4) := chartDomain (n := 4) ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber S.bundle) q
  let f : Fin 4 → Fin 4 → Model 4 → ℝ := fun i j =>
    tensorCoefficient ASDAdjoint.AdjointModel b
      (fun x => (F x).toContinuousMultilinearMap) q ![i,j] out
  let source : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun i j k =>
    nativeCurvatureBianchiSource S.bundle S.adjoint S.reference S.nativeAdjoint b a F q i j k out
  have hf : ∀ i j, nativeLocalFourierSobolev U (f i j) 2 := fun i j =>
    actualCurvature_coefficient_localFourier_two S hS u q ![i,j] out
  have hs : ∀ i j k, nativeLocalFourierSobolev U (source i j k) 2 := by
    intro i j k
    exact nativeLocalFourierSobolev_neg
      (actualCurvature_lowerCyclic_localFourier_two S hS u q i j k out)
  have hphysical : ∀ᵐ x ∂S.measure,
      KnotHolonomy.FullContracts20261013.ASDClosedGraph.selfDualPart
        S.bundle S.metricData.metric F x = 0 := actualCurvature_asd S hS u
  have hchart := (KnotHolonomy.ContractRevision20261020.NativeMetricVolume.actual_ae_iff_nativeWeakChart_ae
    S.completion S.metricData.metric S.measure ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber S.bundle) hS.volume
      (fun x => KnotHolonomy.FullContracts20261013.ASDClosedGraph.selfDualPart
        S.bundle S.metricData.metric F x = 0)).mp hphysical q
  have hASD : ∀ᵐ z ∂volume, z ∈ U →
      (fun k => f (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) z) +
        nativeCoefficientMatrixAction (nativeChartHodgeCoefficient S.completion S.metricData.metric q z)
          (fun k => f (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) z) = 0 := by
    filter_upwards [hchart] with z hz
    intro hzU
    funext k
    exact nativeASD_chartCoefficient_relation S.completion S.metricData.metric
      S.bundle S.adjoint b F q z hzU (hz hzU) k out
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := nativeActualChartHodge_local_gain_two_to_three
    S.completion S.metricData.metric q z₀ U
    (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
    (fun _ hz => hz.1) hz₀ f source hf hs
    (fun i z hz => nativeTwoForm_tensorCoefficient_diagonal S.bundle S.adjoint b F q z hz i out)
    (fun i j z hz => nativeTwoForm_tensorCoefficient_skew S.bundle S.adjoint b F q z hz i j out)
    hASD
    (fun i j k test ht hc hsub =>
      actualCurvature_chart_bianchi_test_identity S hS u q i j k out test ht hc hsub)
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro index
  have hi : index = ![index 0,index 1] := by
    funext l
    fin_cases l <;> rfl
  rw [hi]
  exact hgain (index 0) (index 1)

#print axioms actualCurvature_localFourier_three_neighborhood
end KnotHolonomy.ContractRevision20261021.ActualCurvatureChartRegularity

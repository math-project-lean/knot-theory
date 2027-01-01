import KnotHolonomy.ContractRevision20261029.ActualOrdinaryFourRowReadout
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryIntrinsicPairing

/-! Exact original physical trace/selfdual rows in an ordinary chart.
The target frame is fixed at z0; it is not declared orthonormal at z.
All original Hodge, exterior-square and factor-two data are retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalFourRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeMetricTraceBasis NativeTensorTraceLast
open NativeWeakCurvatureConstruction NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryIntrinsicPairing ActualOrdinaryFourRowReadout
open ActualFrozenTwoTensorTrace

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def ordinaryFrozenPhysicalFrame (q : ASDGeometry.Complement S.completion) (z0 z : Model 4) (i : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact fixedMatrixFrame (chartFrame q z) (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0) i

def ordinaryPhysicalFormCoefficients (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (F : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) : AdjointModel := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
    (actualTwoFormFrameCoefficient (F ((extChartAt (𝓡 4) q).symm z)) (chartFrame q z) k)

theorem ordinaryTensorCoefficient_two_isometry
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 2) (i j : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ordinaryTensorCoefficient S q T ![i,j] z =
      chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
        (T ((extChartAt (𝓡 4) q).symm z) ![chartFrame q z i,chartFrame q z j]) := by
  simpa only [nativeTrace_twoTuple_map] using ordinaryTensorCoefficient_isometry S q T ![i,j] z hz

theorem actualPhysicalTrace_ordinary
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 2) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let x := (extChartAt (𝓡 4) q).symm z
    chartIsometry S.bundle S.adjoint q x hz.2
      (∑ i : Fin 4, T x ![metricFrame S.metricData.metric x i,metricFrame S.metricData.metric x i]) =
      ∑ a : Fin 4, ∑ b : Fin 4, (chartMetric S.metricData.metric q z)⁻¹ a b •
        ordinaryTensorCoefficient S q T ![a,b] z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have h := actualTwoTensor_metricFrame_trace_in_basis S.metricData.metric
    ((extChartAt (𝓡 4) q).symm z) (actualFixedChartTangentBasis q z hz.1)
    (T ((extChartAt (𝓡 4) q).symm z))
  rw [actualFixedChartTangentBasis_gram] at h
  have hm := congrArg (chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2) h
  simpa only [map_sum,map_smul,actualFixedChartTangentBasis_apply,
    ordinaryTensorCoefficient_two_isometry S q z hz] using hm

theorem actualPhysicalForm_ordinary_frozen
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (F : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
      (F ((extChartAt (𝓡 4) q).symm z)
        ![ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairFirst k),
          ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairSecond k)]) =
      nativeCoefficientMatrixAction
        (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0))
        (ordinaryPhysicalFormCoefficients S q z hz F) k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  change chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
    (F ((extChartAt (𝓡 4) q).symm z)
      ![∑ i : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i
          (ASDGeometry.pairFirst k) • chartFrame q z i,
        ∑ i : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i
          (ASDGeometry.pairSecond k) • chartFrame q z i]) = _
  rw [actualTwoForm_matrix_frame_apply]
  exact congrFun (nativeCoefficientMatrixAction_linear_map
    (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0))
    (actualTwoFormFrameCoefficient (F ((extChartAt (𝓡 4) q).symm z)) (chartFrame q z))
    (chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2).toLinearEquiv.toLinearMap) k

theorem actualPhysicalHodge_ordinary
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (F : ASDClosedGraph.TwoForm S.bundle) :
    ordinaryPhysicalFormCoefficients S q z hz
      (fun x => ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x)) =
      nativeCoefficientMatrixAction (nativeChartHodgeCoefficient S.completion S.metricData.metric q z)
        (ordinaryPhysicalFormCoefficients S q z hz F) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  funext k
  unfold ordinaryPhysicalFormCoefficients
  rw [nativeHodgeAt_chartCoefficients S.completion S.metricData.metric q z hz.1]
  simp only [nativeCoefficientMatrixAction,map_sum,map_smul]

theorem actualPhysicalSelfDual_ordinary_frozen
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (F : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
      ((2 : ℝ) • (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F ((extChartAt (𝓡 4) q).symm z))
        ![ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairFirst k),
          ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairSecond k)]) =
      nativeCoefficientMatrixAction
        (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0))
        (ordinaryPhysicalFormCoefficients S q z hz F +
          nativeCoefficientMatrixAction (nativeChartHodgeCoefficient S.completion S.metricData.metric q z)
            (ordinaryPhysicalFormCoefficients S q z hz F)) k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let x := (extChartAt (𝓡 4) q).symm z
  let v := ![ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairFirst k),
    ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairSecond k)]
  change chartIsometry S.bundle S.adjoint q x hz.2
    ((2 : ℝ) • ((1/2 : ℝ) • (F x v + (ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x)) v))) = _
  rw [smul_smul,show (2 : ℝ)*(1/2)=1 by norm_num,one_smul,map_add]
  rw [actualPhysicalForm_ordinary_frozen S q z0 z hz F k,
    actualPhysicalForm_ordinary_frozen S q z0 z hz
      (fun y => ASDGeometry.hodgeAt S.completion S.metricData.metric y (F y)) k,
    actualPhysicalHodge_ordinary S q z hz F,nativeCoefficientMatrixAction_map_add]
  rfl

theorem actualPhysicalAlternatingCoefficients_ordinary
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 2) :
    ordinaryPhysicalFormCoefficients S q z hz
      (fun x => antisymmetricDerivative (S.bundle.Fiber x) (T x)) =
      alternatingJetCoefficients (fun i j => ordinaryTensorCoefficient S q T ![i,j] z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  funext k
  simp only [ordinaryPhysicalFormCoefficients,actualTwoFormFrameCoefficient,
    antisymmetricDerivative_apply,map_sub,alternatingJetCoefficients,
    ordinaryTensorCoefficient_two_isometry S q z hz]

#print axioms actualPhysicalTrace_ordinary
#print axioms actualPhysicalForm_ordinary_frozen
#print axioms actualPhysicalHodge_ordinary
#print axioms actualPhysicalSelfDual_ordinary_frozen
#print axioms actualPhysicalAlternatingCoefficients_ordinary
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalFourRows
end


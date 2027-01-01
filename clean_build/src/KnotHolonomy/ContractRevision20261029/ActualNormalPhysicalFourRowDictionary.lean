import KnotHolonomy.ContractRevision20261029.ActualFrozenTwoTensorTrace
import KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
import KnotHolonomy.ContractRevision20261020.NativeMetricTraceBasis
import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

/-! The physical scalar and selfdual rows in the SAME normal cover and
ONE frozen inverse-Gram frame. Literal physical tensors are pulled back
by the actual cover differential and fibre isometry. No extra full-axis
smoothness or new operator is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeMetricTraceBasis
open NativeNormalCoverTangentBasis NativeNormalCoverHodge NativeNormalCoverMetricGram
open NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029.ActualFrozenTwoTensorTrace

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def normalFrozenCoverFrame (s : Completion.Surface d) (z₀ : Model 4) (i : Fin 4) : Model 4 :=
  fixedMatrixFrame (EuclideanSpace.basisFun (Fin 4) ℝ) (nativeNormalFrozenFrameMatrix S s z₀) i

def normalFrozenPhysicalFrame (s : Completion.Surface d) (z₀ : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i : Fin 4) :
    TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) :=
  coverTangent nu (S.atlas.charts s).chart z (normalFrozenCoverFrame S s z₀ i)

def normalFrozenTensorArray (s : Completion.Surface d) (z₀ : Model 4)
    (T : CovariantTensor S.bundle 2) (z : Model 4) (i j : Fin 4) : AdjointModel :=
  nativeNormalTensorPullback S s T z ![normalFrozenCoverFrame S s z₀ i,normalFrozenCoverFrame S s z₀ j]

theorem normalFrozenPhysicalFrame_eq (s : Completion.Surface d) (z₀ : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i : Fin 4) :
    normalFrozenPhysicalFrame S s z₀ z i =
      fixedMatrixFrame (fun k => coverTangent nu (S.atlas.charts s).chart z
        (EuclideanSpace.basisFun (Fin 4) ℝ k)) (nativeNormalFrozenFrameMatrix S s z₀) i := by
  simp only [normalFrozenPhysicalFrame,normalFrozenCoverFrame,fixedMatrixFrame,map_sum,map_smul]

theorem normalFrozenTensorArray_physical (s : Completion.Surface d) (z₀ : Model 4)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i j : Fin 4) :
    normalFrozenTensorArray S s z₀ T z.val i j = (S.atlas.charts s).fiberIsometry z
      (T (coverPoint nu (S.atlas.charts s).chart z)
        ![normalFrozenPhysicalFrame S s z₀ z i,normalFrozenPhysicalFrame S s z₀ z j]) := by
  rw [normalFrozenTensorArray,nativeNormalTensorPullback_offAxis,nativeTrace_twoTuple_map]
  rfl

include hS in
theorem actualPhysicalTrace_normal_cover (s : Completion.Surface d)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    (S.atlas.charts s).fiberIsometry z
      (∑ i : Fin 4, T (coverPoint nu (S.atlas.charts s).chart z)
        ![metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i,
          metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i]) =
      ∑ i : Fin 4, ∑ j : Fin 4, (nativeNormalCoverGram S s z.val)⁻¹ i j •
        nativeNormalTensorPullback S s T z.val
          ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have h := actualTwoTensor_metricFrame_trace_in_basis S.metricData.metric
    (coverPoint nu (S.atlas.charts s).chart z) (actualAtlasCoverTangentBasis S hS s z)
    (T (coverPoint nu (S.atlas.charts s).chart z))
  rw [actualAtlasCoverTangentBasis_gram] at h
  have hm := congrArg ((S.atlas.charts s).fiberIsometry z) h
  simpa only [map_sum,map_smul,nativeNormalCoverGram,nativeNormalTensorPullback_offAxis,
    nativeTrace_twoTuple_map,actualAtlasCoverTangentBasis_apply] using hm

include hS in
theorem actualPhysicalTrace_normal_frozen (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    (S.atlas.charts s).fiberIsometry z
      (∑ i : Fin 4, T (coverPoint nu (S.atlas.charts s).chart z)
        ![metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i,
          metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i]) =
      ∑ i : Fin 4, ∑ j : Fin 4, normalFrozenTraceMatrix S s z₀ z.val i j •
        normalFrozenTensorArray S s z₀ T z.val i j := by
  rw [actualPhysicalTrace_normal_cover S hS s T z]
  exact twoTensor_trace_fixed_frame (nativeNormalTensorPullback S s T z.val)
    (EuclideanSpace.basisFun (Fin 4) ℝ) (nativeNormalCoverGram S s z.val)⁻¹
    (nativeNormalFrozenFrameMatrix S s z₀) (nativeNormalFrozenFrameInverse S s z₀)
    (nativeNormalFrozenFrame_matrix_inverse S s z₀ hz₀).1

#print axioms normalFrozenTensorArray_physical
#print axioms actualPhysicalTrace_normal_cover
#print axioms actualPhysicalTrace_normal_frozen
end KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary
end

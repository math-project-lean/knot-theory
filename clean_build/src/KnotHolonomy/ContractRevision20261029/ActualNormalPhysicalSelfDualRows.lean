import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary

/-! The SAME physical selfdual projection in ONE actual frozen normal
frame. The genuine Hodge matrix, both physical tensor slots, original
pair ordering, factor two, and inverse exterior-square matrix are kept. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalSelfDualRows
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
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def normalPhysicalFormCoefficients (s : Completion.Surface d)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (k : Fin 6) : AdjointModel :=
  (S.atlas.charts s).fiberIsometry z
    (actualTwoFormFrameCoefficient (F (coverPoint nu (S.atlas.charts s).chart z))
      (fun i => coverTangent nu (S.atlas.charts s).chart z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) k)

theorem actualPhysicalForm_normal_frozen (s : Completion.Surface d) (z₀ : Model 4)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (k : Fin 6) :
    (S.atlas.charts s).fiberIsometry z
      (F (coverPoint nu (S.atlas.charts s).chart z)
        ![normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairFirst k),
          normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairSecond k)]) =
      nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀))
        (normalPhysicalFormCoefficients S s F z) k := by
  rw [normalFrozenPhysicalFrame_eq,normalFrozenPhysicalFrame_eq]
  change (S.atlas.charts s).fiberIsometry z
    (F (coverPoint nu (S.atlas.charts s).chart z)
      ![∑ i : Fin 4, nativeNormalFrozenFrameMatrix S s z₀ i (ASDGeometry.pairFirst k) •
          coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ i),
        ∑ i : Fin 4, nativeNormalFrozenFrameMatrix S s z₀ i (ASDGeometry.pairSecond k) •
          coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ i)]) = _
  rw [actualTwoForm_matrix_frame_apply]
  exact congrFun (nativeCoefficientMatrixAction_linear_map
    (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀))
    (actualTwoFormFrameCoefficient (F (coverPoint nu (S.atlas.charts s).chart z))
      (fun i => coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ i)))
    ((S.atlas.charts s).fiberIsometry z).toLinearEquiv.toLinearMap) k

include hS in
theorem actualPhysicalHodge_normal_cover (s : Completion.Surface d)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    normalPhysicalFormCoefficients S s
      (fun q => ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) z =
      nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z.val)
        (normalPhysicalFormCoefficients S s F z) := by
  funext k
  unfold normalPhysicalFormCoefficients
  rw [actualHodgeAt_coverCoefficients S hS s z (F (coverPoint nu (S.atlas.charts s).chart z)) k]
  simp only [nativeCoefficientMatrixAction,map_sum,map_smul]

include hS in
theorem actualPhysicalSelfDual_normal_frozen (s : Completion.Surface d) (z₀ : Model 4)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (k : Fin 6) :
    (S.atlas.charts s).fiberIsometry z
      ((2 : ℝ) • (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F
        (coverPoint nu (S.atlas.charts s).chart z))
        ![normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairFirst k),
          normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairSecond k)]) =
      nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀))
        (normalPhysicalFormCoefficients S s F z +
          nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z.val)
            (normalPhysicalFormCoefficients S s F z)) k := by
  let q := coverPoint nu (S.atlas.charts s).chart z
  let v := ![normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairFirst k),
    normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairSecond k)]
  change (S.atlas.charts s).fiberIsometry z
    ((2 : ℝ) • ((1/2 : ℝ) • (F q v + (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) v))) = _
  rw [smul_smul,show (2 : ℝ) * (1/2) = 1 by norm_num,one_smul,map_add]
  rw [actualPhysicalForm_normal_frozen S s z₀ F z k,
    actualPhysicalForm_normal_frozen S s z₀
      (fun p => ASDGeometry.hodgeAt S.completion S.metricData.metric p (F p)) z k,
    actualPhysicalHodge_normal_cover S hS s F z,nativeCoefficientMatrixAction_map_add]
  rfl

theorem actualFrozenAlternatingTensor_coefficients (s : Completion.Surface d) (z₀ : Model 4)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    alternatingJetCoefficients (normalFrozenTensorArray S s z₀ T z.val) =
      nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀))
        (normalPhysicalFormCoefficients S s (fun q => antisymmetricDerivative (S.bundle.Fiber q) (T q)) z) := by
  funext k
  have h := actualPhysicalForm_normal_frozen S s z₀
    (fun q => antisymmetricDerivative (S.bundle.Fiber q) (T q)) z k
  simpa only [alternatingJetCoefficients,normalFrozenTensorArray_physical,
    antisymmetricDerivative_apply,map_sub] using h

theorem actualFrozenAlternatingTensor_inverse (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z₀))
      (alternatingJetCoefficients (normalFrozenTensorArray S s z₀ T z.val)) =
        normalPhysicalFormCoefficients S s (fun q => antisymmetricDerivative (S.bundle.Fiber q) (T q)) z := by
  rw [actualFrozenAlternatingTensor_coefficients,← nativeCoefficientMatrixAction_mul,
    nativeExteriorTwoMatrix_inverse _ _ (nativeNormalFrozenFrame_matrix_inverse S s z₀ hz₀).1,
    nativeCoefficientMatrixAction_one]

include hS in
/-- All FOUR original physical rows use the same actual tensor and the
same frozen frame. This finite identity is not yet a closed-graph theorem. -/
theorem actualPhysicalFourRows_normal_frozen (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    normalFourJetReadout S s z₀ z.val (normalFrozenTensorArray S s z₀ T z.val) =
      Fin.cases
        ((S.atlas.charts s).fiberIsometry z
          (∑ i : Fin 4, T (coverPoint nu (S.atlas.charts s).chart z)
            ![metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i,
              metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i]))
        (fun r => (S.atlas.charts s).fiberIsometry z
          ((2 : ℝ) • (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
            (fun q => antisymmetricDerivative (S.bundle.Fiber q) (T q))
              (coverPoint nu (S.atlas.charts s).chart z))
            ![normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairFirst (fourRowLowIndex r)),
              normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairSecond (fourRowLowIndex r))])) := by
  funext i
  refine Fin.cases ?_ (fun r => ?_) i
  · exact (actualPhysicalTrace_normal_frozen S hS s z₀ hz₀ T z).symm
  · change nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀))
      (nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z₀))
          (alternatingJetCoefficients (normalFrozenTensorArray S s z₀ T z.val)) +
        nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z.val)
          (nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z₀))
            (alternatingJetCoefficients (normalFrozenTensorArray S s z₀ T z.val))))
        (fourRowLowIndex r) = _
    rw [actualFrozenAlternatingTensor_inverse S s z₀ hz₀ T z]
    exact (actualPhysicalSelfDual_normal_frozen S hS s z₀
      (fun q => antisymmetricDerivative (S.bundle.Fiber q) (T q)) z (fourRowLowIndex r)).symm

#print axioms actualPhysicalForm_normal_frozen
#print axioms actualPhysicalHodge_normal_cover
#print axioms actualPhysicalSelfDual_normal_frozen
#print axioms actualFrozenAlternatingTensor_inverse
#print axioms actualPhysicalFourRows_normal_frozen
end KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalSelfDualRows
end

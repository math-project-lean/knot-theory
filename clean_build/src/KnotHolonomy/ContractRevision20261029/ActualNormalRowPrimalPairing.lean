import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicGreen
import KnotHolonomy.ContractRevision20261029.ActualNormalRowSourcePairing

/-! The primal side of the actual normal Green identity reads the SAME
physical first jet through the original four Coulomb rows. The actual
nu*rho density cancels the normalized row test exactly. Only the smooth
comparison one-form is differentiated; no derivative or local H1 of a
rough maximal unknown is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRowPrimalPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeMetricCoordinates
open NativeNormalCoverMetricGram NativeFirstJetCurvature NativeModelCovariantTensor
open NativeProductEndSmoothOneForm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open ActualNormalIntrinsicPairing ActualNormalIntrinsicReadout ActualNormalIntrinsicGreen
open ActualNormalRowSourcePairing ActualNormalDualRowTests ActualNormalRowTestModels
open ActualNormalFirstJetCoordinates ActualNormalPhysicalFourRowDictionary
open ActualNormalCoulombCoefficients ActualScalarTestCovariantReadout ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualNormalTrace_pairing_physical (s : Completion.Surface disk)
    (T : CovariantTensor S.bundle 2) (f : Section S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val)⁻¹ a b *
        inner ℝ (nativeNormalTensorPullback S s T z.val
          ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b])
          (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f) z.val Fin.elim0)) =
      inner ℝ (∑ i : Fin 4, T (coverPoint nu (S.atlas.charts s).chart z)
        ![metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i,
          metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i])
        (f (coverPoint nu (S.atlas.charts s).chart z)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have h := congrArg (fun w => inner ℝ w ((S.atlas.charts s).fiberIsometry z
      (f (coverPoint nu (S.atlas.charts s).chart z))))
    (actualPhysicalTrace_normal_cover S hS s T z)
  have hf : nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f) z.val Fin.elim0 =
      (S.atlas.charts s).fiberIsometry z (f (coverPoint nu (S.atlas.charts s).chart z)) := by
    rw [nativeNormalTensorPullback_offAxis,actualSectionZeroTensor_apply]
  simpa only [hf,LinearIsometryEquiv.inner_map_map,sum_inner,real_inner_smul_left,
    nativeNormalCoverGram] using h.symm

include hS circle0 anchor in
theorem actualNormalIntrinsicPrimalPairing_physical (s : Completion.Surface disk)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let T := actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a
    let q := coverPoint nu (S.atlas.charts s).chart z
    let e := metricFrame S.metricData.metric q
    actualNormalIntrinsicPrimalPairing S hS s (nativeNormalTensorPullback S s a)
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z.val =
      inner ℝ (∑ i : Fin 4, T q ![e i,e i]) (f q) +
        2 * (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T q ![e i,e j]) (F q ![e i,e j])) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let T := actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a
  have hnormal := actualEndFrame_twoform_pairing_normal S hS circle0 side anchor s z hztail
    T (fun q => (F q).toContinuousMultilinearMap)
  have hmetric := actualEndFrame_twoform_pairing_metric S hS circle0 side anchor _ hztail
    (T (coverPoint nu (S.atlas.charts s).chart z)) (F (coverPoint nu (S.atlas.charts s).chart z)).toContinuousMultilinearMap
  dsimp only at hnormal hmetric ⊢
  unfold actualNormalIntrinsicPrimalPairing
  dsimp only
  rw [← actualFirstJet_normal_model_covariant S hS s a ha z]
  rw [actualNormalTrace_pairing_physical S hS s]
  congr 1
  congr 1
  calc
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ((actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val)⁻¹ a c *
          (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val)⁻¹ b d) *
          inner ℝ (nativeNormalTensorPullback S s T z.val
            ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b])
            (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap) z.val
              ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d]) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := hnormal.symm.trans hmetric

include hS circle0 anchor in
theorem actualNormalIntrinsicPrimalPairing_row (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (r : Fin 4) (xi : AdjointModel)
    (hf : f (coverPoint nu (S.atlas.charts s).chart z) = actualNormalRowScalarTest S s z r xi)
    (hF : F (coverPoint nu (S.atlas.charts s).chart z) = actualNormalRowTwoTest S s z0 z r xi) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    actualNormalIntrinsicPrimalPairing S hS s (nativeNormalTensorPullback S s a)
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z.val =
      inner ℝ (actualCoulombTargetSign r • normalFourJetReadout S s z0 z.val
        (normalFrozenTensorArray S s z0
          (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a) z.val) r) xi := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualNormalIntrinsicPrimalPairing_physical S hS circle0 side anchor s a ha f F z hztail]
  rw [hf,hF]
  exact actualNormalRowTest_jet_pairing S hS s z0 hz0 _ z r xi

include hS circle0 anchor in
theorem actualNormalIntrinsicPrimalPairing_normalized_row (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (r : Fin 4) (psi : Model 4 → AdjointModel)
    (hf : f (coverPoint nu (S.atlas.charts s).chart z) =
      actualNormalRowScalarTest S s z r (actualNormalDensityNormalizedTest S s psi z.val))
    (hF : F (coverPoint nu (S.atlas.charts s).chart z) =
      actualNormalRowTwoTest S s z0 z r (actualNormalDensityNormalizedTest S s psi z.val)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    actualNormalFullDensity S s z.val * actualNormalIntrinsicPrimalPairing S hS s (nativeNormalTensorPullback S s a)
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z.val =
      inner ℝ (actualCoulombTargetSign r • normalFourJetReadout S s z0 z.val
        (normalFrozenTensorArray S s z0
          (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a) z.val) r) (psi z.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualNormalIntrinsicPrimalPairing_row S hS circle0 side anchor s z0 hz0 a ha f F z hztail
    r (actualNormalDensityNormalizedTest S s psi z.val) hf hF]
  unfold actualNormalDensityNormalizedTest
  rw [real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (actualNormalFullDensity_pos S hS s z.val).ne',one_mul]

#print axioms actualNormalTrace_pairing_physical
#print axioms actualNormalIntrinsicPrimalPairing_physical
#print axioms actualNormalIntrinsicPrimalPairing_row
#print axioms actualNormalIntrinsicPrimalPairing_normalized_row
end KnotHolonomy.ContractRevision20261029.ActualNormalRowPrimalPairing
end

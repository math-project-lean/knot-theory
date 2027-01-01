import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalSelfDualRows
import KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
import KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet

/-! SAME original smooth test first jet: actual normal pullback equals
its genuine model covariant derivative, whose retained coefficients are
fderiv + original referenceCoverCoefficients - original LC corrections.
Both slots use ONE constant inverse-Gram frame. Smoothness is required
only of the original smooth test, never of a rough solution or axis lift. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalFirstJetCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeMetricTraceBasis
open NativeNormalCoverTangentBasis NativeNormalCoverHodge NativeNormalCoverMetricGram
open NativeWeakCurvatureConstruction NativeFirstJetCurvature NativeModelCovariantTensor
open NativeReferenceCurvatureFromSolution
open NativeNormalCoverLeviCivita NativeNormalCoverCovariantTensor NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open KnotHolonomy.ContractRevision20261029.ActualFrozenTwoTensorTrace
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalSelfDualRows

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- This is a theorem about the literal physical first jet, not an
assumed coordinate-derivative witness for a rough field. -/
theorem actualFirstJet_normal_model_covariant (s : Completion.Surface d)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    nativeNormalTensorPullback S s
      (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a) z.val =
      actualReferenceCoverCovariantTensor S hS s (nativeNormalTensorPullback S s a) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualFirstJetTensor_eq_nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis a ha]
  exact (nativeNormalTensorPullback_covariant S hS s a ha z).symm

theorem actualFirstJet_normal_basis (s : Completion.Surface d)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i j : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    nativeNormalTensorPullback S s
      (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a)
      z.val ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j] =
      actualModelCovariantCoefficient (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) (nativeNormalTensorPullback S s a) z.val ![i,j] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualFirstJet_normal_model_covariant S hS s a ha z]
  exact actualModelCovariantTensor_basis (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s) (nativeNormalTensorPullback S s a) z.val ![i,j]

/-- The actual frozen array M used by normalFourJetReadout is the
explicit finite transform of the SAME fderiv/reference/LC coefficients. -/
theorem actualFirstJet_normal_frozen_coefficients (s : Completion.Surface d) (z₀ : Model 4)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i j : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    normalFrozenTensorArray S s z₀
      (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a)
      z.val i j =
      ∑ k : Fin 4, ∑ l : Fin 4,
        (nativeNormalFrozenFrameMatrix S s z₀ k i * nativeNormalFrozenFrameMatrix S s z₀ l j) •
          actualModelCovariantCoefficient (actualAtlasCoverSmoothMetric S hS s)
            (referenceCoverCoefficients S hS s) (nativeNormalTensorPullback S s a) z.val ![k,l] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  unfold normalFrozenTensorArray normalFrozenCoverFrame
  rw [twoTensor_fixed_coordinates]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  rw [actualFirstJet_normal_basis S hS s a ha z k l]

include hS in
/-- Physical smooth-test scalar + twice-selfdual exterior derivative,
read through the SAME original covariant first jet and one frozen frame. -/
theorem actualSmoothFirstJet_fourRows_normal (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let T := actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a
    normalFourJetReadout S s z₀ z.val (normalFrozenTensorArray S s z₀ T z.val) =
      Fin.cases
        ((S.atlas.charts s).fiberIsometry z
          (∑ i : Fin 4, T (coverPoint nu (S.atlas.charts s).chart z)
            ![metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i,
              metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i]))
        (fun r => (S.atlas.charts s).fiberIsometry z
          ((2 : ℝ) • (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
            (nativeCartanForm S.bundle S.adjoint S.reference S.nativeAdjoint a ha)
              (coverPoint nu (S.atlas.charts s).chart z))
            ![normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairFirst (fourRowLowIndex r)),
              normalFrozenPhysicalFrame S s z₀ z (ASDGeometry.pairSecond (fourRowLowIndex r))])) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  rw [nativeCartanForm_eq_firstJet_antisymmetric S.bundle S.adjoint S.reference S.nativeAdjoint
    S.metricData.metric a ha]
  exact actualPhysicalFourRows_normal_frozen S hS s z₀ hz₀ _ z

#print axioms actualFirstJet_normal_model_covariant
#print axioms actualFirstJet_normal_basis
#print axioms actualFirstJet_normal_frozen_coefficients
#print axioms actualSmoothFirstJet_fourRows_normal
end KnotHolonomy.ContractRevision20261029.ActualNormalFirstJetCoordinates
end

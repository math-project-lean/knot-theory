import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalEndTests
import KnotHolonomy.ContractRevision20261029.ActualNormalFirstJetCoordinates

/-! The constructed physical tests retain their literal first derivatives.
Equality on the constructed open patch is used as a germ, so the derivative
identity follows for the SAME test. No derivative of the rough unknown is
introduced. The reference and Levi-Civita lower terms remain present. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTestJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeModelCovariantTensor
open NativeWeakCurvatureConstruction NativeFirstJetCurvature NativeReferenceCurvatureFromSolution
open NativeNormalCoverCovariantTensor NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open NativeModelTensorCoefficients NativeOrbifoldBaseDifferential
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open ActualSupportedEndSuspension ActualNormalPhysicalEndTests ActualNormalFirstJetCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actualReferenceCoverCovariantTensor_congr_germ {p : ℕ}
    (s : Completion.Surface d)
    (F T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (z : Model 4) (hFT : F =ᶠ[𝓝 z] T) :
    actualReferenceCoverCovariantTensor S hS s F z =
      actualReferenceCoverCovariantTensor S hS s T z := by
  unfold actualReferenceCoverCovariantTensor actualModelCovariantTensor
  congr 1
  funext index
  unfold actualModelCovariantCoefficient
  rw [hFT.fderiv_eq,hFT.eq_of_nhds]

theorem actualNormalPhysicalTest_covariant {p : ℕ}
    (s : Completion.Surface d) (U : Set (Model 4)) (hU : IsOpen U)
    (hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (a : CovariantTensor S.bundle p)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (heq : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → nativeNormalTensorPullback S s a z.val = T z.val)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (hz : z.val ∈ U) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    nativeNormalTensorPullback S s
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val a ha) z.val =
      actualReferenceCoverCovariantTensor S hS s T z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [← nativeNormalTensorPullback_covariant S hS s a ha z]
  apply actualReferenceCoverCovariantTensor_congr_germ
  filter_upwards [hU.mem_nhds hz] with y hy
  exact heq ⟨y,hUoff hy⟩ hy

include hS in
/-- Actual compact physical tests and their actual covariant derivative
are supplied together, for every degree, from the original geometry. -/
theorem exists_actualNormalPhysicalEndTestJets (s : Completion.Surface d) (side : Bool)
    (z₀ : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hz₀tail : coverPoint nu (S.atlas.charts s).chart z₀ ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ z₀.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      ∀ (p : ℕ) (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ (a : CovariantTensor S.bundle p) (ha : SmoothTensor AdjointModel a),
          ∃ L : Set (ASDGeometry.Complement S.completion), IsCompact L ∧
            L ⊆ actualPhysicalTailSet S side ∧ (∀ x, x ∉ L → a x = 0) ∧
            L = (coverBaseExtension S.bundle (S.atlas.charts s)
              (coverPoint nu (S.atlas.charts s).chart z₀)) '' tsupport T ∧
            ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ U →
              nativeNormalTensorPullback S s a z.val = T z.val ∧
              nativeNormalTensorPullback S s
                (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val a ha) z.val =
                actualReferenceCoverCovariantTensor S hS s T z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨U,hU,hzU,hUoff,hreal⟩ := exists_actualNormalPhysicalEndTests S hS s side z₀ hz₀tail
  refine ⟨U,hU,hzU,hUoff,?_⟩
  intro p T hT hTc hTs
  obtain ⟨a,ha,L,hL,hLtail,hzero,hLimage,heq⟩ := hreal p T hT hTc hTs
  refine ⟨a,ha,L,hL,hLtail,hzero,hLimage,?_⟩
  intro z hz
  exact ⟨heq z hz,actualNormalPhysicalTest_covariant S hS s U hU hUoff a ha T heq z hz⟩

/-- Rank-one caller for the SAME original physical first-jet tensor used
by the scalar and selfdual rows. The entire original B/LC expression is
retained on the right. -/
theorem actualNormalPhysicalTest_firstJet_basis
    (s : Completion.Surface d) (U : Set (Model 4)) (hU : IsOpen U)
    (hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (heq : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → nativeNormalTensorPullback S s a z.val = T z.val)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (hz : z.val ∈ U)
    (i j : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    nativeNormalTensorPullback S s
      (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a)
      z.val ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j] =
      actualModelCovariantCoefficient (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) T z.val ![i,j] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualFirstJet_normal_model_covariant S hS s a ha z]
  have hg : nativeNormalTensorPullback S s a =ᶠ[𝓝 z.val] T := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact heq ⟨y,hUoff hy⟩ hy
  rw [actualReferenceCoverCovariantTensor_congr_germ S hS s _ T z.val hg]
  exact actualModelCovariantTensor_basis _ _ T z.val ![i,j]

#print axioms exists_actualNormalPhysicalEndTestJets
#print axioms actualNormalPhysicalTest_firstJet_basis
end KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTestJets
end

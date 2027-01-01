import KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
import KnotHolonomy.ContractRevision20261029.ActualNormalTestPushforward

/-! Assemble the transported SAME tensor model into an actual physical
smooth test in the original bundle. Finite coordinates are reconstructed
exactly; no abstract replacement of the test fiber is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualFixedChartModelTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeModelTensorCoefficients
open NativeContinuousTensorNormalLift NativeCoverCoordinateDifferential NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly

def actualModelTestCoefficients {p : ℕ}
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (index : Fin p → Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr
    (F z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) out

theorem actualModelTestCoefficients_contDiff {p : ℕ}
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hF : ContDiff ℝ ∞ F) (index : Fin p → Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ContDiff ℝ ∞ (actualModelTestCoefficients F index out) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedSpace
  exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.contDiff.comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model 4) AdjointModel
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))).contDiff.comp hF)

theorem actualModelTestCoefficients_reconstruct {p : ℕ}
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (z : Model 4) :
    nativeScalarChartModel AdjointModel ASDDomains.coefficientBasis
      (actualModelTestCoefficients F) z = F z := by
  apply actualModelTensor_ext_basis
  intro index
  rw [nativeScalarChartModel,actualModelTensorFromCoefficients_basis]
  exact ASDDomains.coefficientBasis.sum_repr _

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def actualFixedChartModelTest (q : ASDGeometry.Complement S.completion) {p : ℕ}
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (psi : ASDGeometry.Complement S.completion → ℝ) : CovariantTensor S.bundle p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact cutoffFixedChartScalarTensor AdjointModel (V := Fiber S.bundle)
    ASDDomains.coefficientBasis q (actualModelTestCoefficients F) psi

theorem actualFixedChartModelTest_smooth (q : ASDGeometry.Complement S.completion) {p : ℕ}
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hF : ContDiff ℝ ∞ F) (psi : ASDGeometry.Complement S.completion → ℝ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi →
    tsupport psi ⊆ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q →
    SmoothTensor AdjointModel (actualFixedChartModelTest S q F psi) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hpsi hs
  exact cutoffFixedChartScalarTensor_smooth AdjointModel ASDDomains.coefficientBasis
    q (actualModelTestCoefficients F) (actualModelTestCoefficients_contDiff F hF) psi hpsi hs

theorem actualFixedChartModelTest_model (q x : ASDGeometry.Complement S.completion) {p : ℕ}
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (psi : ASDGeometry.Complement S.completion → ℝ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    x ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q →
    nativeFixedChartModelTensor AdjointModel q (actualFixedChartModelTest S q F psi) x =
      psi x • F (extChartAt (𝓡 4) q x) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hx
  have h := cutoffFixedChartScalarTensor_model AdjointModel ASDDomains.coefficientBasis
    q (actualModelTestCoefficients F) psi (extChartAt (𝓡 4) q x)
    (nativeTensorChartBase_chart_mem AdjointModel q x hx)
  rw [(extChartAt (𝓡 4) q).left_inv hx.1,actualModelTestCoefficients_reconstruct] at h
  exact h

theorem actualFixedChartModelTest_zero (q x : ASDGeometry.Complement S.completion) {p : ℕ}
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (psi : ASDGeometry.Complement S.completion → ℝ) (hx : x ∉ tsupport psi) :
    actualFixedChartModelTest S q F psi x = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact cutoffFixedChartScalarTensor_zero_of_notMem_tsupport AdjointModel
    ASDDomains.coefficientBasis q x (actualModelTestCoefficients F) psi hx

theorem actualFixedChartModelTest_normal (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion) {p : ℕ}
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (psi : ASDGeometry.Complement S.completion → ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    coverPoint nu (S.atlas.charts s).chart z ∈
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q →
    psi (coverPoint nu (S.atlas.charts s).chart z) = 1 →
    nativeNormalTensorPullback S s (actualFixedChartModelTest S q F psi) z.val =
      actualNormalTensorModelComposition
        (NativeOrbifoldFiberChartContinuity.actualOrbifoldFiberChartMap
          S.bundle S.adjoint (S.atlas.charts s) q z)
        (F (coverCoordinates S.bundle (S.atlas.charts s) q z.val))
        (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hz hpsi
  rw [← actualTensorLift_fixedChart S.bundle S.adjoint (S.atlas.charts s)
    (actualFixedChartModelTest S q F psi) _
    (nativeNormalTensorPullback_offAxis S s (actualFixedChartModelTest S q F psi)) q z hz]
  rw [actualFixedChartModelTest_model S q _ F psi hz,hpsi]
  congr 1
  apply ContinuousMultilinearMap.ext
  intro v
  change (1 : ℝ) • F (extChartAt (𝓡 4) q (coverPoint nu (S.atlas.charts s).chart z)) v =
    F (coverCoordinates S.bundle (S.atlas.charts s) q z.val) v
  rw [one_smul]
  simp only [coverCoordinates,Function.comp_apply,NativeOrbifoldBaseDifferential.coverBaseExtension_apply]

#print axioms actualModelTestCoefficients_contDiff
#print axioms actualFixedChartModelTest_smooth
#print axioms actualFixedChartModelTest_normal
end KnotHolonomy.ContractRevision20261029.ActualFixedChartModelTests
end

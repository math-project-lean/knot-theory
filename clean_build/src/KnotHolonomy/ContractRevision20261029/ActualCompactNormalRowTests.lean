import KnotHolonomy.ContractRevision20261029.ActualIntrinsicNormalTestPatch
import KnotHolonomy.ContractRevision20261029.ActualNormalRowTestReadback

/-! Every compact smooth normal row test is realized by actual smooth
scalar/selfdual physical tests on ONE geometry-chosen injective sheet.
The exact same nu*rho normalization, fixed P0 frame and physical support
image are retained. Geometry precedes all tests and rough maximal pairs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualCompactNormalRowTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeOrbifoldBaseDifferential NativeEndParameterGeometry
open NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualSupportedEndSuspension ActualIntrinsicNormalTestPatch ActualNormalRowTestModels
open ActualNormalDualRowTests ActualNormalRowTestReadback ActualPhysicalAlternatingTestProjection

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem exists_actualCompactNormalRowTests
    (s : Completion.Surface disk) (z0 : Model 4) (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let q0 := coverPoint nu (S.atlas.charts s).chart z
    let b := coverBaseExtension S.bundle (S.atlas.charts s) q0
    ∃ Z : ASDConfiguration.VectorField (G := S.completion),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Z q⟩ : TangentBundle (𝓡 4) _)) ∧
    ∃ U : Set (Model 4), IsOpen U ∧ z.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      InjOn (ASDGeometry.normalUniformizingCoordinates nu) U ∧
      (∀ y ∈ U, b y ∈ actualPhysicalTailSet S side) ∧
      (∀ y ∈ U, Z =ᶠ[𝓝 (b y)] actualParallelEndFrame S.completion nu circle0 side anchor 0) ∧
      (∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a),
          ∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart, y.val ∈ U →
            nativeNormalTensorPullback S s a y.val = T y.val ∧
            nativeNormalTensorPullback S s
              (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val a ha) y.val =
                actualReferenceCoverCovariantTensor S hS s T y.val) ∧
      ∀ (r : Fin 4) (psi : Model 4 → AdjointModel),
        ContDiff ℝ ∞ psi → HasCompactSupport psi → tsupport psi ⊆ U →
        ∃ f : Section S.bundle, SmoothSection S.bundle S.adjoint f ∧
        ∃ F : ASDClosedGraph.TwoForm S.bundle,
          SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap) ∧
          (∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q) ∧
        ∃ C : Set (ASDGeometry.Complement S.completion), IsCompact C ∧
          C ⊆ actualPhysicalTailSet S side ∧
          (∀ q ∉ C, f q = 0) ∧ (∀ q ∉ C, F q = 0) ∧
          C = b '' tsupport psi ∧
          ∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart, y.val ∈ U →
            f (coverPoint nu (S.atlas.charts s).chart y) =
              actualNormalRowScalarTest S s y r (actualNormalDensityNormalizedTest S s psi y.val) ∧
            F (coverPoint nu (S.atlas.charts s).chart y) =
              actualNormalRowTwoTest S s z0 y r (actualNormalDensityNormalizedTest S s psi y.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q0 := coverPoint nu (S.atlas.charts s).chart z
  let b := coverBaseExtension S.bundle (S.atlas.charts s) q0
  obtain ⟨Z,hZ,U,hU,hzU,hUoff,hinj,hUtail,hZgerm,hreal⟩ :=
    exists_actualIntrinsicNormalTestPatch S hS s circle0 side anchor z hztail
  refine ⟨Z,hZ,U,hU,hzU,hUoff,hinj,hUtail,hZgerm,?_,?_⟩
  · intro T hT hc hs
    obtain ⟨a,ha,C,hC,hCtail,haC,hCimage,hread⟩ := hreal 1 T hT hc hs
    exact ⟨a,ha,hread⟩
  intro r psi hpsi hc hs
  let phi := actualNormalDensityNormalizedTest S s psi
  have hphi : ContDiff ℝ ∞ phi := actualNormalDensityNormalizedTest_contDiff S hS s psi hpsi
  let T0 := actualNormalRowScalarModel r phi
  let T2 := actualNormalRowRawTwoModel S s z0 r phi
  have hT0 : ContDiff ℝ ∞ T0 := actualNormalRowScalarModel_contDiff r phi hphi
  have hT2 : ContDiff ℝ ∞ T2 := actualNormalRowRawTwoModel_contDiff S hS s z0 r phi hphi
  have hsp0 : Function.support T0 ⊆ Function.support psi :=
    (actualNormalRowScalarModel_support r phi).trans (actualNormalDensityNormalizedTest_support S s psi)
  have hsp2 : Function.support T2 ⊆ Function.support psi :=
    (actualNormalRowRawTwoModel_support S s z0 r phi).trans (actualNormalDensityNormalizedTest_support S s psi)
  have hts0 : tsupport T0 ⊆ tsupport psi := closure_mono hsp0
  have hts2 : tsupport T2 ⊆ tsupport psi := closure_mono hsp2
  obtain ⟨a0,ha0,C0,hC0,hC0tail,ha0C,hC0image,hread0⟩ :=
    hreal 0 T0 hT0 (hc.mono hsp0) (hts0.trans hs)
  obtain ⟨a2,ha2,C2,hC2,hC2tail,ha2C,hC2image,hread2⟩ :=
    hreal 2 T2 hT2 (hc.mono hsp2) (hts2.trans hs)
  let f := actualTensorZeroSection S.bundle a0
  let F := actualPhysicalSelfDualTest S.bundle S.metricData.metric a2
  let C := b '' tsupport psi
  have hC0sub : C0 ⊆ C := by rw [hC0image]; exact image_mono hts0
  have hC2sub : C2 ⊆ C := by rw [hC2image]; exact image_mono hts2
  have hb : ContinuousOn b U := by
    intro y hy
    exact (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q0 ⟨y,hUoff hy⟩).continuousAt.continuousWithinAt
  have hC : IsCompact C := hc.isCompact.image_of_continuousOn (hb.mono hs)
  have hCtail : C ⊆ actualPhysicalTailSet S side := by
    rintro q ⟨y,hy,rfl⟩
    exact hUtail y (hs hy)
  have hfC : ∀ q ∉ C, f q = 0 := by
    intro q hq
    exact actualTensorZeroSection_support S.bundle a0 C0 ha0C q (fun hh => hq (hC0sub hh))
  have hFC : ∀ q ∉ C, F q = 0 := by
    intro q hq
    exact actualPhysicalSelfDualTest_support S.bundle S.metricData.metric a2 C2 ha2C q (fun hh => hq (hC2sub hh))
  refine ⟨f,actualTensorZeroSection_smooth S.bundle S.adjoint a0 ha0,F,
    actualPhysicalSelfDualTest_smooth S.bundle S.adjoint S.metricData.metric a2 ha2,
    actualPhysicalSelfDualTest_isSelfDual S.bundle S.metricData.metric a2,
    C,hC,hCtail,hfC,hFC,rfl,?_⟩
  intro y hy
  exact ⟨actualTensorZeroSection_normalRow_readback S s y r phi a0 (hread0 y hy).1,
    actualPhysicalSelfDualTest_normalRow_readback S hS s z0 y r phi a2 (hread2 y hy).1⟩

#print axioms exists_actualCompactNormalRowTests
end KnotHolonomy.ContractRevision20261029.ActualCompactNormalRowTests
end

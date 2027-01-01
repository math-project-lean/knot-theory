import KnotHolonomy.ContractRevision20261029.ActualNormalRowTestModels

/-! Actual physical readback of the smooth normal row-test models.
The original tangent differential is bijective on the actual sheet and
the original fiber map is an isometry. Thus normal readback determines
the SAME physical scalar and metric-dual wedge test, before integration. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRowTestReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverTangentBasis NativeReferenceCoverEnergy
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open ActualNormalRowTestModels ActualNormalDualRowTests ActualNormalPhysicalFourRowDictionary
open ActualSelfDualMetricDualPairing ActualPhysicalAlternatingTestProjection

universe u
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

def actualTensorZeroSection (T : CovariantTensor E 0) : Section E := fun q => T q Fin.elim0

theorem actualTensorZeroSection_smooth (T : CovariantTensor E 0)
    (hT : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel T) : SmoothSection E J (actualTensorZeroSection E T) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro q
  let X : Fin 0 → ASDConfiguration.VectorField (G := G) := Fin.elim0
  have hh := smoothTensor_contraction_contMDiffAt AdjointModel T hT q X (fun i => Fin.elim0 i)
  have he (x : ASDGeometry.Complement G) : (fun i : Fin 0 => X i x) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [actualTensorZeroSection,he] using hh

theorem actualTensorZeroSection_support (T : CovariantTensor E 0)
    (C : Set (ASDGeometry.Complement G)) (hTC : ∀ q ∉ C, T q = 0) :
    ∀ q ∉ C, actualTensorZeroSection E T q = 0 := by
  intro q hq
  rw [actualTensorZeroSection,hTC q hq]
  rfl

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def actualNormalRowRawTwoTest (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : AdjointModel) :
    TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z) :=
  Fin.cases 0 (fun k => actualMetricDualWedge S.completion S.metricData.metric
    (coverPoint nu (S.atlas.charts s).chart z)
    (normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairFirst (fourRowLowIndex k)))
    (normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairSecond (fourRowLowIndex k)))
    (((S.atlas.charts s).fiberIsometry z).symm psi)) r

include hS in
theorem actualNormalRowRawTwoTest_pullback (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (v : Fin 2 → Model 4) :
    (S.atlas.charts s).fiberIsometry z
      (actualNormalRowRawTwoTest S s z0 z r (psi z.val)
        (fun i => coverTangent nu (S.atlas.charts s).chart z (v i))) =
      actualNormalRowRawTwoModel S s z0 r psi z.val v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  refine Fin.cases ?_ (fun k => ?_) r
  · change (S.atlas.charts s).fiberIsometry z 0 = 0
    exact map_zero _
  · change (S.atlas.charts s).fiberIsometry z
      (((realCovectorWedge
        (S.metricData.metric.tensor _ (normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairFirst (fourRowLowIndex k))))
        (S.metricData.metric.tensor _ (normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairSecond (fourRowLowIndex k))))).smulRight
        (((S.atlas.charts s).fiberIsometry z).symm (psi z.val)))
        (fun i => coverTangent nu (S.atlas.charts s).chart z (v i))) = _
    simp only [ContinuousAlternatingMap.smulRight_apply,realCovectorWedge_apply,map_smul,
      LinearIsometryEquiv.apply_symm_apply,normalFrozenPhysicalFrame,actualAtlasCover_metric S hS]
    simp only [actualNormalRowRawTwoModel,Fin.cases_succ,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap,ContinuousAlternatingMap.smulRight_apply,
      realCovectorWedge_apply]

include hS in
theorem actualNormalRowRawTwoModel_readback (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (T : CovariantTensor S.bundle 2)
    (hT : nativeNormalTensorPullback S s T z.val = actualNormalRowRawTwoModel S s z0 r psi z.val) :
    T (coverPoint nu (S.atlas.charts s).chart z) =
      (actualNormalRowRawTwoTest S s z0 z r (psi z.val)).toContinuousMultilinearMap := by
  apply ContinuousMultilinearMap.ext
  intro v
  choose w hw using fun i : Fin 2 => (actualAtlasCoverTangent_bijective S hS s z).surjective (v i)
  have hv : (fun i => coverTangent nu (S.atlas.charts s).chart z (w i)) = v := funext hw
  apply ((S.atlas.charts s).fiberIsometry z).injective
  have ht := congrArg (fun A => A w) hT
  rw [nativeNormalTensorPullback_offAxis] at ht
  rw [← actualNormalRowRawTwoTest_pullback S hS s z0 z r psi w] at ht
  simpa only [hv,ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using ht

include hS in
theorem actualPhysicalSelfDualTest_normalRow_readback
    (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (T : CovariantTensor S.bundle 2)
    (hT : nativeNormalTensorPullback S s T z.val = actualNormalRowRawTwoModel S s z0 r psi z.val) :
    actualPhysicalSelfDualTest S.bundle S.metricData.metric T (coverPoint nu (S.atlas.charts s).chart z) =
      actualNormalRowTwoTest S s z0 z r (psi z.val) := by
  rw [actualPhysicalSelfDualTest,actualPhysicalAlternatingTest,
    actualNormalRowRawTwoModel_readback S hS s z0 z r psi T hT,
    actualTensorTwoAlternatingPart_of_alternating]
  refine Fin.cases ?_ (fun k => rfl) r
  simp only [actualNormalRowRawTwoTest,actualNormalRowTwoTest,Fin.cases_zero,nativeHodgeAt_zero,add_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.smul_apply]
  change (1/2 : ℝ) • (0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) = 0
  exact smul_zero _

theorem actualTensorZeroSection_normalRow_readback
    (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (T : CovariantTensor S.bundle 0)
    (hT : nativeNormalTensorPullback S s T z.val = actualNormalRowScalarModel r psi z.val) :
    actualTensorZeroSection S.bundle T (coverPoint nu (S.atlas.charts s).chart z) =
      actualNormalRowScalarTest S s z r (psi z.val) := by
  apply ((S.atlas.charts s).fiberIsometry z).injective
  have ht := congrArg (fun A => A Fin.elim0) hT
  rw [nativeNormalTensorPullback_offAxis] at ht
  have he : (fun i : Fin 0 => coverTangent nu (S.atlas.charts s).chart z (Fin.elim0 i)) =
      (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)) :=
    Subsingleton.elim _ _
  rw [he] at ht
  simp only [actualNormalRowScalarModel,continuousMultilinearCurryFin0_symm_apply_apply] at ht
  cases r using Fin.cases <;>
    simpa only [actualTensorZeroSection,actualNormalRowScalarTest,Fin.cases_zero,Fin.cases_succ,
      map_neg,map_zero,LinearIsometryEquiv.apply_symm_apply] using ht

#print axioms actualTensorZeroSection_smooth
#print axioms actualNormalRowRawTwoTest_pullback
#print axioms actualPhysicalSelfDualTest_normalRow_readback
#print axioms actualTensorZeroSection_normalRow_readback
end KnotHolonomy.ContractRevision20261029.ActualNormalRowTestReadback
end

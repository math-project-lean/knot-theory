import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalSelfDualRows
import KnotHolonomy.ContractRevision20261029.ActualSelfDualContractionInjectivity

/-! Pointwise inverse of the literal off-axis normal tensor pullback,
and the actual frozen physical basis.  These algebraic inverses use the
original cover differential and fibre isometry; they introduce no new
field, regularity assumption, or choice of metric frame. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTensorInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverTangentBasis
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open ActualFrozenTwoTensorTrace ActualNormalPhysicalFourRowDictionary ActualNormalPhysicalSelfDualRows
open ActualSelfDualContractionInjectivity

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def actualNormalCoverTangentEquiv (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact (LinearEquiv.ofBijective (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    (actualAtlasCoverTangent_bijective S hS s z)).toContinuousLinearEquiv

theorem actualNormalCoverTangentEquiv_apply (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4) :
    actualNormalCoverTangentEquiv S hS s z v = coverTangent nu (S.atlas.charts s).chart z v := rfl

def actualNormalPointTensor {p : ℕ} (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    ContinuousMultilinearMap ℝ
      (fun _ : Fin p => TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z))
      (Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) :=
  ((S.atlas.charts s).fiberIsometry z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (D.compContinuousLinearMap (fun _ => (actualNormalCoverTangentEquiv S hS s z).symm.toContinuousLinearMap))

theorem actualNormalPointTensor_apply {p : ℕ} (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (v : Fin p → Model 4) :
    (S.atlas.charts s).fiberIsometry z
      (actualNormalPointTensor S hS s z D
        (fun i => coverTangent nu (S.atlas.charts s).chart z (v i))) = D v := by
  change (S.atlas.charts s).fiberIsometry z
    (((S.atlas.charts s).fiberIsometry z).symm
      (D (fun i => (actualNormalCoverTangentEquiv S hS s z).symm
        (coverTangent nu (S.atlas.charts s).chart z (v i))))) = D v
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply congrArg D
  funext i
  exact (actualNormalCoverTangentEquiv S hS s z).symm_apply_apply (v i)

def actualNormalFrozenCoverBasis (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    Module.Basis (Fin 4) ℝ (Model 4) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (nativeNormalFrozenFrameMatrix S s z0)
      ((Matrix.isUnit_iff_isUnit_det _).mp (nativeNormalMetricSqrt_posDef S s z0 hz0).inv.isUnit))

theorem actualNormalFrozenCoverBasis_apply (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) (i : Fin 4) :
    actualNormalFrozenCoverBasis S s z0 hz0 i = normalFrozenCoverFrame S s z0 i := by
  change (Matrix.toLin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (nativeNormalFrozenFrameMatrix S s z0))
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) = _
  rw [Matrix.toLin_self]
  rfl

def actualNormalFrozenPhysicalBasis (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)) :=
  (actualNormalFrozenCoverBasis S s z0 hz0).map (actualNormalCoverTangentEquiv S hS s z).toLinearEquiv

theorem actualNormalFrozenPhysicalBasis_apply (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i : Fin 4) :
    actualNormalFrozenPhysicalBasis S hS s z0 hz0 z i = normalFrozenPhysicalFrame S s z0 z i := by
  simp only [actualNormalFrozenPhysicalBasis,Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv,actualNormalCoverTangentEquiv_apply,
    actualNormalFrozenCoverBasis_apply,normalFrozenPhysicalFrame]

include hS in
theorem actualNormalSelfDual_eq_of_three_rows (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ] W)
    (hA : ASDGeometry.hodgeAt S.completion S.metricData.metric _ A = A)
    (hB : ASDGeometry.hodgeAt S.completion S.metricData.metric _ B = B)
    (h : ∀ r : Fin 3,
      A ![normalFrozenPhysicalFrame S s z0 z 0,normalFrozenPhysicalFrame S s z0 z r.succ] =
        B ![normalFrozenPhysicalFrame S s z0 z 0,normalFrozenPhysicalFrame S s z0 z r.succ]) : A=B := by
  let b := actualNormalFrozenPhysicalBasis S hS s z0 hz0 z
  have hrow (i : Fin 4) : A ![b 0,b i] = B ![b 0,b i] := by
    refine Fin.cases ?_ (fun r => ?_) i
    · rw [actualTwoForm_same,actualTwoForm_same]
    · simpa only [b,actualNormalFrozenPhysicalBasis_apply] using h r
  apply actualSelfDual_eq_of_contraction S.completion S.metricData.metric _ A B hA hB (b 0) (b.ne_zero 0)
  intro w
  rw [← b.sum_repr w]
  change A.toContinuousMultilinearMap.toMultilinearMap ![b 0,∑ i, b.repr w i • b i] =
    B.toContinuousMultilinearMap.toMultilinearMap ![b 0,∑ i, b.repr w i • b i]
  rw [← NativeTwoSlotAlgebra.twoSlotLinear_apply,← NativeTwoSlotAlgebra.twoSlotLinear_apply]
  simp only [map_sum,map_smul,NativeTwoSlotAlgebra.twoSlotLinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t : W => b.repr w i • t) (hrow i)

#print axioms actualNormalPointTensor_apply
#print axioms actualNormalFrozenPhysicalBasis_apply
#print axioms actualNormalSelfDual_eq_of_three_rows
end KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTensorInverse
end

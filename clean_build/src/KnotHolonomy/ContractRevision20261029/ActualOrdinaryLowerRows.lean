import KnotHolonomy.ContractRevision20261029.ActualOrdinaryReadoutNaturality
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryNativeCovariant

/-! The complete original ordinary reference/Levi-Civita lower rows.
Their scalar matrix in the SAME frozen frame and original coefficient
basis is smooth on the original common chart. No term or row is dropped. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryLowerRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryFourRowReadout ActualOrdinaryReferenceCoefficients ActualOrdinaryRankTwoIntegration
open ActualFrozenTwoTensorTrace

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem ordinaryFourJetReadout_contDiffOn (q : ASDGeometry.Complement G) (z0 : Model 4)
    (U : Set (Model 4)) (hU : U ⊆ (extChartAt (𝓡 4) q).target)
    (M : Model 4 → Fin 4 → Fin 4 → W)
    (hM : ∀ a b, ContDiffOn ℝ ∞ (fun z => M z a b) U) (r : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => ordinaryFourJetReadout G g q z0 z (M z) r) U := by
  refine Fin.cases ?_ (fun k => ?_) r
  · apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro b _
    exact ((nativeInverseChartMetricCoefficient_contDiffOn g q a b).mono hU).smul (hM a b)
  · change ContDiffOn ℝ ∞ (fun z => ∑ l : Fin 6,
      nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g q z0) (Fin.castLE (by decide : 3 ≤ 6) k) l •
        (alternatingJetCoefficients (M z) l + ∑ t : Fin 6,
          nativeChartHodgeCoefficient G g q z l t • alternatingJetCoefficients (M z) t)) U
    apply ContDiffOn.sum
    intro l _
    apply ContDiffOn.const_smul
    apply ((hM _ _).sub (hM _ _)).add
    apply ContDiffOn.sum
    intro t _
    exact ((nativeChartHodgeCoefficient_contDiffOn G g q l t).mono hU).smul
      ((hM _ _).sub (hM _ _))

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryFrozenArray (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v : Fin 4 → AdjointModel) (j : Fin 4) : AdjointModel :=
  fixedMatrixFrame v (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0) j

def actualOrdinaryFrozenArrayUnit (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) : Fin 4 → AdjointModel := fun b =>
  nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b • ASDDomains.coefficientBasis input

theorem actualOrdinaryArray_frozen_expansion (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (v : Fin 4 → AdjointModel) :
    v = ∑ j : Fin 4, ∑ input : Fin ASDDomains.coefficientDimension,
      ASDDomains.coefficientBasis.repr (actualOrdinaryFrozenArray S q z0 v j) input •
        actualOrdinaryFrozenArrayUnit S q z0 j input := by
  funext b
  have hcoord := fixedMatrixFrame_inverse v
    (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrame_matrix_inverse S.completion S.metricData.metric q z0 hz0).1 b
  rw [← hcoord]
  simp only [Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b •
        (∑ input : Fin ASDDomains.coefficientDimension,
          ASDDomains.coefficientBasis.repr (actualOrdinaryFrozenArray S q z0 v j) input •
            ASDDomains.coefficientBasis input) :=
      congrArg (fun w => nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b • w)
        (ASDDomains.coefficientBasis.sum_repr (actualOrdinaryFrozenArray S q z0 v j)).symm
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro input _
      exact smul_comm _ _ _

def actualOrdinaryRemainderLinear (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (a b : Fin 4) : (Fin 4 → AdjointModel) →ₗ[ℝ] AdjointModel :=
  (actualOrdinaryReferenceCoefficients S q z (EuclideanSpace.basisFun (Fin 4) ℝ a)).toLinearMap.comp
      (LinearMap.proj b) - ∑ c : Fin 4, christoffel S.metricData.metric q z c a b • LinearMap.proj c

theorem actualOrdinaryRemainderLinear_apply (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (a b : Fin 4) (v : Fin 4 → AdjointModel) :
    actualOrdinaryRemainderLinear S q z a b v =
      actualOrdinaryReferenceCoefficients S q z (EuclideanSpace.basisFun (Fin 4) ℝ a) (v b) -
        ∑ c : Fin 4, christoffel S.metricData.metric q z c a b • v c := by
  simp [actualOrdinaryRemainderLinear]

def actualOrdinaryLowerRowLinear (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (r : Fin 4) : (Fin 4 → AdjointModel) →ₗ[ℝ] AdjointModel :=
  (ordinaryFourJetReadoutLinear S.completion S.metricData.metric q z0 z r).comp
    (LinearMap.pi (fun a => LinearMap.pi (fun b => actualOrdinaryRemainderLinear S q z a b)))

theorem actualOrdinaryLowerRowLinear_apply (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (r : Fin 4) (v : Fin 4 → AdjointModel) :
    actualOrdinaryLowerRowLinear S q z0 z r v =
      ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => actualOrdinaryReferenceCoefficients S q z (EuclideanSpace.basisFun (Fin 4) ℝ a) (v b) -
          ∑ c : Fin 4, christoffel S.metricData.metric q z c a b • v c) r := by
  change ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
    (fun a b => actualOrdinaryRemainderLinear S q z a b v) r = _
  congr 1

def actualOrdinaryLowerScalarMatrix (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr
    (actualOrdinaryLowerRowLinear S q z0 z r (actualOrdinaryFrozenArrayUnit S q z0 j input)) out

theorem actualOrdinaryLowerScalarMatrix_contDiffOn (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) :
    ContDiffOn ℝ ∞ (actualOrdinaryLowerScalarMatrix S q z0 r out j input)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  let v := actualOrdinaryFrozenArrayUnit S q z0 j input
  have hv : ContDiffOn ℝ ∞ (fun z => actualOrdinaryLowerRowLinear S q z0 z r v)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
    simp only [actualOrdinaryLowerRowLinear_apply]
    apply ordinaryFourJetReadout_contDiffOn S.completion S.metricData.metric q z0 _ (fun _ hz => hz.1)
    intro a b
    apply (((actualOrdinaryReferenceCoefficients_contDiffOn S q).clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
    apply ContDiffOn.sum
    intro c _
    exact ((ordinaryChristoffel_contDiffOn S.metricData.metric q c a b).mono (fun _ hz => hz.1)).smul contDiffOn_const
  exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.contDiff.comp_contDiffOn hv

theorem actualOrdinaryLowerScalarMatrix_expansion (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (v : Fin 4 → AdjointModel) :
    ASDDomains.coefficientBasis.repr (actualOrdinaryLowerRowLinear S q z0 z r v) out =
      ∑ j : Fin 4, ∑ input : Fin ASDDomains.coefficientDimension,
        actualOrdinaryLowerScalarMatrix S q z0 r out j input z *
          ASDDomains.coefficientBasis.repr (actualOrdinaryFrozenArray S q z0 v j) input := by
  let L := (ASDDomains.coefficientBasis.coord out).comp (actualOrdinaryLowerRowLinear S q z0 z r)
  change L v = _
  conv_lhs => rw [actualOrdinaryArray_frozen_expansion S q z0 hz0 v]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro input _
  exact mul_comm _ _

#print axioms ordinaryFourJetReadout_contDiffOn
#print axioms actualOrdinaryArray_frozen_expansion
#print axioms actualOrdinaryLowerScalarMatrix_contDiffOn
#print axioms actualOrdinaryLowerScalarMatrix_expansion
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryLowerRows
end

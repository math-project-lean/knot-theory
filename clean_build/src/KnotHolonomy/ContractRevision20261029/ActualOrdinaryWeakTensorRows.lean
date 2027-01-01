import KnotHolonomy.ContractRevision20261029.ActualOrdinaryFrozenWeakPartials
import KnotHolonomy.ContractRevision20261029.ActualFiniteWeakSourceIdentification

/-! Exact rows of the SAME genuine ordinary covariant witness. The
fixed inverse frame and full original B/LC lower matrix identify them
with the finite first-order value used in distributional uniqueness. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakTensorRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryMaximalL2 ActualOrdinaryLowerRows
open ActualOrdinaryFourRowReadout ActualOrdinaryReadoutNaturality ActualOrdinaryCoulombCoefficients
open ActualOrdinaryRowFormalIdentification ActualOrdinaryRowSourcePairing
open ActualOrdinaryWeakCovariantTensor ActualOrdinaryFrozenWeakPartials ActualFiniteWeakSourceIdentification

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualOrdinaryWeakFirstTensor_row_vector
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (T : CovariantTensor S.bundle 1)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) (r : Fin 4) :
    ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
      (fun a b => actualOrdinaryWeakFirstTensor S q T G z
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) r =
      (∑ j : Fin 4, ∑ d : Fin 4,
        actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z •
          (∑ out : Fin ASDDomains.coefficientDimension,
            actualOrdinaryFrozenPartial S q z0 G j out d z • ASDDomains.coefficientBasis out)) +
        actualOrdinaryLowerRowLinear S q z0 z r
          (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z) := by
  have he : (fun a b => actualOrdinaryWeakFirstTensor S q T G z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) =
      (fun a b => ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b •
        (∑ out : Fin ASDDomains.coefficientDimension,
          actualOrdinaryFrozenPartial S q z0 G j out a z • ASDDomains.coefficientBasis out)) +
      (fun a b => actualOrdinaryRemainderLinear S q z a b
        (fun c => ordinaryTensorCoefficient S q T (fun _ => c) z)) := by
    funext a b
    rw [actualOrdinaryWeakFirstTensor_basis,actualOrdinaryFrozenPartial_inverse_vector S q z0 hz0 G b a z]
    rfl
  rw [he,ordinaryFourJetReadout_add,ordinaryFourJetReadout_principal_sum]
  rfl

theorem actualOrdinaryWeakFirstTensor_row_coefficient
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (T : CovariantTensor S.bundle 1)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ASDDomains.coefficientBasis.repr
      (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => actualOrdinaryWeakFirstTensor S q T G z
          ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) r) out =
      finiteWeakFirstOrderValue
        (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
          actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
        (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
        (fun i => actualOrdinaryFrozenScalarValue S q z0 T i.1 i.2)
        (fun i => actualOrdinaryFrozenPartial S q z0 G i.1 i.2) z := by
  rw [actualOrdinaryWeakFirstTensor_row_vector S q z0 hz0 T G z r,map_add,Finsupp.add_apply]
  have hp : ASDDomains.coefficientBasis.repr
      (∑ j : Fin 4, ∑ d : Fin 4,
        actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z •
          (∑ input : Fin ASDDomains.coefficientDimension,
            actualOrdinaryFrozenPartial S q z0 G j input d z • ASDDomains.coefficientBasis input)) out =
        ∑ j : Fin 4, ∑ d : Fin 4,
          actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z *
            actualOrdinaryFrozenPartial S q z0 G j out d z := by
    change (ASDDomains.coefficientBasis.coord out) _ = _
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  rw [hp,actualOrdinaryLowerScalarMatrix_expansion S q z0 hz0]
  simp only [actualOrdinaryFrozenArray_repr S q z0 z hz T]
  simp only [finiteWeakFirstOrderValue,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  symm
  rw [Finset.sum_eq_single out]
  · simp only [actualOrdinaryScalarPrincipalCoefficient,if_true]
  · intro input _ hi
    simp only [actualOrdinaryScalarPrincipalCoefficient,if_neg hi,zero_mul,Finset.sum_const_zero]
  · simp

#print axioms actualOrdinaryWeakFirstTensor_row_vector
#print axioms actualOrdinaryWeakFirstTensor_row_coefficient
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakTensorRows
end

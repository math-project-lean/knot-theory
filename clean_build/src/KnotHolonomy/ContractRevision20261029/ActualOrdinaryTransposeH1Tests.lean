import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposePairings
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakGreenData

/-! Original ordinary-chart tensor H1 tests from the SAME genuine
covariant witness. Every original B/LC term and cutoff derivative is
retained. The original maximal weak supplier is connected separately. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeH1Tests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualOrdinaryEndFrame ActualOrdinaryCovariantModel
open ActualOrdinaryTransposePairings ActualOrdinaryWeakGreenData ActualOrdinaryChartCoefficients
open ActualNormalTransposeScalarFlux ActualNormalTransposePairingOperators ActualNormalTransposeH1Tests
open ActualFiniteCovariantTensorTests

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualOrdinaryTensorPartialCoefficient
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle 1)
    (D : Model 4 → NormalTwoTensor) (z : Model 4) (a b : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    actualTensorPartialCoefficient (actualOrdinaryLowerTensorOperator S q z)
      (actualOrdinaryModelTensor S q T z) (D z) a b out =
      ASDDomains.coefficientBasis.repr (actualOrdinaryWeakPartialVector S q T D a b z) out := by
  rw [actualTensorPartialCoefficient,ContinuousMultilinearMap.sub_apply,
    actualOrdinaryLowerTensorOperator_basis]
  rfl

theorem actualOrdinaryTranspose_prescribed_tensor_test (hS : S.GeometryConditions)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hUtail : ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (A G : Model 4 → NormalOneTensor)
    (hA : ∀ P, IsCompact P → P ⊆ U → MemLp A 2 (volume.restrict P))
    (hG : ∀ P, IsCompact P → P ⊆ U → MemLp G 2 (volume.restrict P))
    (hweak : ∀ (E : NormalOneTensor) (test : Model 4 → ℝ), ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, (actualOrdinaryValuePairingOperator S circle0 side anchor q G z E+
        actualOrdinaryJetPairingOperator S circle0 side anchor q A z
          (actualOrdinaryLowerTensorOperator S q z E))*test z) =
        -(∑ a : Fin 4, ∫ z, actualTensorPrincipalFlux
          (actualOrdinaryJetPairingOperator S circle0 side anchor q A z) E a*
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a)))
    (T : CovariantTensor S.bundle 1) (D : Model 4 → NormalTwoTensor)
    (hdata : actualOrdinaryOneWeakGreenData S q U T D)
    (eta : Model 4 → ℝ) (heta : ContDiff ℝ ∞ eta) (hceta : HasCompactSupport eta)
    (hseta : tsupport eta ⊆ U) :
    Integrable (fun z => actualOrdinaryValuePairingOperator S circle0 side anchor q G z
      (eta z • actualOrdinaryModelTensor S q T z)) ∧
    Integrable (fun z => actualOrdinaryJetPairingOperator S circle0 side anchor q A z
      (actualNormalCovariantCutoffTensor eta (actualOrdinaryModelTensor S q T) D z)) ∧
    (∫ z, actualOrdinaryJetPairingOperator S circle0 side anchor q A z
      (actualNormalCovariantCutoffTensor eta (actualOrdinaryModelTensor S q T) D z)) =
      -(∫ z, actualOrdinaryValuePairingOperator S circle0 side anchor q G z
        (eta z • actualOrdinaryModelTensor S q T z)) := by
  have hc (E : NormalOneTensor) := actualOrdinaryTranspose_coefficients_locallyL2
    S circle0 side anchor q hS U hUc hUtail A G hA hG E
  apply actualFiniteCovariantTensor_prescribed_test U hU
    (actualOrdinaryLowerTensorOperator S q)
    (actualOrdinaryJetPairingOperator S circle0 side anchor q A)
    (actualOrdinaryValuePairingOperator S circle0 side anchor q G)
    (fun E => (hc E).1) (fun E => (hc E).2.1) (fun E => (hc E).2.2) hweak
    (actualOrdinaryModelTensor S q T) D
    (fun b out => hdata.1 b out) ?_ ?_ eta heta hceta hseta
  · intro a b out
    simpa only [actualOrdinaryTensorPartialCoefficient] using hdata.2.1 a b out
  · intro a b out test ht hct hst
    simpa only [actualOrdinaryTensorPartialCoefficient,actualTensorValueCoefficient,
      actualOrdinaryModelTensor_basis,actualOrdinaryOneValue] using hdata.2.2 a b out test ht hct hst

#print axioms actualOrdinaryTensorPartialCoefficient
#print axioms actualOrdinaryTranspose_prescribed_tensor_test
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeH1Tests
end

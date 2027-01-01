import KnotHolonomy.ContractRevision20261029.ActualNormalFrozenScalarUnits
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original finite coefficient basis is not assumed orthonormal. Its
coordinate functionals have fixed Riesz dual vectors. A constant frozen
one-form with one such value converts the physical inner-product test
to the SAME scalar coordinate of the target. Only this finite test
direction is supplied; no rough adjoint field is differentiated.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNormalAdjointCoordinateTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelTensorCoefficients NativeModelCovariantTensor
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualNormalFrozenScalarUnits ActualNormalOneFormJetExpansion
open ActualNormalCoulombCoefficients ActualNormalLowerCoefficientOperators

def actualCoefficientRieszVector (out : Fin ASDDomains.coefficientDimension) : AdjointModel :=
  (InnerProductSpace.toDual ℝ AdjointModel).symm
    (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap

theorem actualCoefficientRieszVector_pairing
    (out : Fin ASDDomains.coefficientDimension) (v : AdjointModel) :
    inner ℝ (actualCoefficientRieszVector out) v = ASDDomains.coefficientBasis.repr v out :=
  InnerProductSpace.toDual_symm_apply

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalRieszOneUnit (s : Completion.Surface disk) (z0 : Model 4)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
  actualModelTensorFromCoefficients (fun index : Fin 1 → Fin 4 =>
    nativeNormalFrozenFrameInverse S s z0 j (index 0) • actualCoefficientRieszVector out)

theorem actualNormalRieszOneUnit_frozen
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (j k : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) :
    actualNormalOneFormFrozenComponent S s z0 (fun _ => actualNormalRieszOneUnit S s z0 j out) k z =
      (if j=k then (1 : ℝ) else 0) • actualCoefficientRieszVector out := by
  have he (l : Fin 4) : actualNormalRieszOneUnit S s z0 j out
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l) =
      nativeNormalFrozenFrameInverse S s z0 j l • actualCoefficientRieszVector out :=
    actualModelTensorFromCoefficients_basis _ (fun _ => l)
  simp only [actualNormalOneFormFrozenComponent,he,smul_smul]
  rw [←Finset.sum_smul]
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j k)
    (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).2
  simpa only [Matrix.mul_apply,Matrix.one_apply,mul_comm] using
    congrArg (fun a : ℝ => a • actualCoefficientRieszVector out) h

theorem actualNormalRieszOneTest_frozen
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (j k : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (test : Model 4 → ℝ) (z : Model 4) :
    actualNormalOneFormFrozenComponent S s z0
      (fun y => test y • actualNormalRieszOneUnit S s z0 j out) k z =
        if j=k then test z • actualCoefficientRieszVector out else 0 := by
  calc
    _ = test z • actualNormalOneFormFrozenComponent S s z0
        (fun _ => actualNormalRieszOneUnit S s z0 j out) k z := by
      simp only [actualNormalOneFormFrozenComponent,ContinuousMultilinearMap.smul_apply,
        Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro l _
      exact smul_comm _ _ _
    _ = _ := by
      rw [actualNormalRieszOneUnit_frozen S s z0 hz0]
      split <;> simp

/-- The principal and lower rows for the literal compact scalar test.
The principal scalar value is repr(v) out because the test uses its
Riesz dual vector. The full B/LC lower operator is retained. -/
theorem actualNormalRieszOneTest_row_pairing
    (hS : S.GeometryConditions) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (test : Model 4 → ℝ) (z : Model 4) (htest : DifferentiableAt ℝ test z)
    (r : Fin 4) (v : AdjointModel) :
    let T := fun y => test y • actualNormalRieszOneUnit S s z0 j out
    inner ℝ (actualCoulombTargetSign r • normalFourJetReadout S s z0 z
      (fun i k => ∑ d : Fin 4, ∑ l : Fin 4,
        (nativeNormalFrozenFrameMatrix S s z0 d i * nativeNormalFrozenFrameMatrix S s z0 l k) •
          actualModelCovariantCoefficient (actualAtlasCoverSmoothMetric S hS s)
            (referenceCoverCoefficients S hS s) T z ![d,l]) r) v =
      (∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
          ASDDomains.coefficientBasis.repr v out) +
      test z * inner ℝ
        (actualNormalOneFormLowerOperator S hS s z0 r z (actualNormalRieszOneUnit S s z0 j out)) v := by
  let E := actualNormalRieszOneUnit S s z0 j out
  let T := fun y => test y • E
  have hT : DifferentiableAt ℝ T z := htest.smul_const E
  have hD (k d : Fin 4) : fderiv ℝ (actualNormalOneFormFrozenComponent S s z0 T k) z
      (EuclideanSpace.basisFun (Fin 4) ℝ d) =
      if j=k then fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) •
        actualCoefficientRieszVector out else 0 := by
    have hf : actualNormalOneFormFrozenComponent S s z0 T k =
        fun y => if j=k then test y • actualCoefficientRieszVector out else 0 :=
      funext (fun y => actualNormalRieszOneTest_frozen S s z0 hz0 j k out test y)
    rw [hf]
    by_cases hj : j=k
    · simp only [hj,ite_true]
      rw [fderiv_smul_const htest]
      rfl
    · simp only [hj,ite_false,fderiv_const_apply,ContinuousLinearMap.zero_apply]
  have hDinner (k d : Fin 4) :
      inner ℝ (fderiv ℝ (actualNormalOneFormFrozenComponent S s z0 T k) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d)) v =
      if j=k then fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
        ASDDomains.coefficientBasis.repr v out else 0 := by
    rw [hD]
    split
    · rw [real_inner_smul_left,actualCoefficientRieszVector_pairing]
    · exact inner_zero_left v
  have hrow := actualNormalOneForm_fourRows_expansion S s z0 z
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) T hT r
  dsimp only
  rw [hrow,←actualNormalOneFormLowerOperator_apply S hS s z0 z r T]
  simp only [inner_add_left,sum_inner,real_inner_smul_left,hDinner]
  have hlow : actualNormalOneFormLowerOperator S hS s z0 r z (T z) =
      test z • actualNormalOneFormLowerOperator S hS s z0 r z E :=
    map_smul _ _ _
  rw [hlow,real_inner_smul_left]
  apply congrArg (fun x : ℝ => x + test z *
    inner ℝ (actualNormalOneFormLowerOperator S hS s z0 r z E) v)
  have hsum :
      (∑ k : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r k d z *
        (if j=k then fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
          ASDDomains.coefficientBasis.repr v out else 0)) =
      ∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z *
        (if j=j then fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
          ASDDomains.coefficientBasis.repr v out else 0) := by
    apply Finset.sum_eq_single j
    · intro k _ hkj
      simp only [if_neg (Ne.symm hkj),mul_zero,Finset.sum_const_zero]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  rw [hsum]
  simp only [ite_true]
  apply Finset.sum_congr rfl
  intro d _
  ring

#print axioms actualCoefficientRieszVector_pairing
#print axioms actualNormalRieszOneUnit_frozen
#print axioms actualNormalRieszOneTest_frozen
#print axioms actualNormalRieszOneTest_row_pairing
end KnotHolonomy.ContractRevision20261030.ActualNormalAdjointCoordinateTests
end

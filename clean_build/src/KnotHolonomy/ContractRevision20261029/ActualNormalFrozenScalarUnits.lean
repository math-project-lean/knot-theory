import KnotHolonomy.ContractRevision20261029.ActualSignedNormalCoulombData

set_option synthInstance.maxHeartbeats 1000000

/-! Constant one-tensor units dual to the SAME frozen normal frame and
original finite coefficient basis. They reconstruct every rough value
and give an explicit smooth scalar matrix for the FULL B/LC lower term.
The two exact inverse-frame identities are used, with no pointwise frame
variation or orthonormality assumption on coefficientBasis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalFrozenScalarUnits
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open ActualNormalOneFormJetExpansion ActualNormalCoulombValueL2
open ActualNormalLowerCoefficientOperators ActualFrozenTwoTensorTrace

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalFrozenOneUnit (s : Completion.Surface disk) (z0 : Model 4)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
  actualModelTensorFromCoefficients (fun index : Fin 1 → Fin 4 =>
    nativeNormalFrozenFrameInverse S s z0 j (index 0) • ASDDomains.coefficientBasis out)

theorem actualNormalFrozenOneUnit_coordinate (s : Completion.Surface disk) (z0 : Model 4)
    (j k : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    actualNormalFrozenOneUnit S s z0 j out (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ k) =
      nativeNormalFrozenFrameInverse S s z0 j k • ASDDomains.coefficientBasis out :=
  actualModelTensorFromCoefficients_basis _ (fun _ => k)

theorem actualNormalFrozenOneUnit_frozen (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (j k : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) :
    actualNormalOneFormFrozenComponent S s z0 (fun _ => actualNormalFrozenOneUnit S s z0 j out) k z =
      (if j=k then (1 : ℝ) else 0) • ASDDomains.coefficientBasis out := by
  simp only [actualNormalOneFormFrozenComponent,actualNormalFrozenOneUnit_coordinate,smul_smul]
  rw [← Finset.sum_smul]
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j k)
    (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).2
  simpa only [Matrix.mul_apply,Matrix.one_apply,mul_comm] using congrArg
    (fun x : ℝ => x • ASDDomains.coefficientBasis out) h

theorem actualNormalTensor_frozen_expansion (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) :
    T = ∑ j : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      actualNormalFrozenScalarCoefficient S s z0 j out (fun _ => T) z0 •
        actualNormalFrozenOneUnit S s z0 j out := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let value (j : Fin 4) := actualNormalOneFormFrozenComponent S s z0 (fun _ => T) j z0
  have hcoord (k : Fin 4) : (∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j k • value j) =
      T (fun _ => e k) :=
    fixedMatrixFrame_inverse (fun l => T (fun _ => e l))
      (nativeNormalFrozenFrameMatrix S s z0) (nativeNormalFrozenFrameInverse S s z0)
      (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).1 k
  apply actualModelTensor_ext_basis
  intro index
  have hi : (fun j : Fin 1 => e (index j)) = (fun _ : Fin 1 => e (index 0)) := by
    funext j
    fin_cases j
    rfl
  change T (fun j => e (index j)) = _
  rw [hi]
  simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply]
  change T (fun _ => e (index 0)) =
    ∑ j : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      ASDDomains.coefficientBasis.repr (value j) out •
        actualNormalFrozenOneUnit S s z0 j out (fun k => e (index k))
  simp only [hi]
  rw [← hcoord (index 0)]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = nativeNormalFrozenFrameInverse S s z0 j (index 0) •
        (∑ out : Fin ASDDomains.coefficientDimension,
          ASDDomains.coefficientBasis.repr (value j) out • ASDDomains.coefficientBasis out) :=
      congrArg (fun x => nativeNormalFrozenFrameInverse S s z0 j (index 0) • x)
        (ASDDomains.coefficientBasis.sum_repr (value j)).symm
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro out _
      rw [actualNormalFrozenOneUnit_coordinate]
      exact smul_comm _ _ _

def actualNormalLowerScalarMatrix (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr
    (actualNormalOneFormLowerOperator S hS s z0 r z (actualNormalFrozenOneUnit S s z0 j input)) out

theorem actualNormalLowerScalarMatrix_contDiffOn (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) :
    ContDiffOn ℝ ∞ (actualNormalLowerScalarMatrix S hS s z0 r out j input)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((actualNormalOneFormLowerOperator_contDiffOn S hS s z0 r).clm_apply contDiffOn_const)

theorem actualNormalLowerScalarMatrix_expansion (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) :
    ASDDomains.coefficientBasis.repr (actualNormalOneFormLowerOperator S hS s z0 r z (T z)) out =
      ∑ j : Fin 4, ∑ input : Fin ASDDomains.coefficientDimension,
        actualNormalLowerScalarMatrix S hS s z0 r out j input z *
          actualNormalFrozenScalarCoefficient S s z0 j input T z := by
  let L := (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp
    (actualNormalOneFormLowerOperator S hS s z0 r z)
  change L (T z) = _
  conv_lhs => rw [actualNormalTensor_frozen_expansion S s z0 hz0 (T z)]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro input _
  exact mul_comm _ _

#print axioms actualNormalFrozenOneUnit_frozen
#print axioms actualNormalTensor_frozen_expansion
#print axioms actualNormalLowerScalarMatrix_contDiffOn
#print axioms actualNormalLowerScalarMatrix_expansion
end KnotHolonomy.ContractRevision20261029.ActualNormalFrozenScalarUnits
end

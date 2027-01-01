import KnotHolonomy.ContractRevision20261029.ActualNormalWeakGreenData
import KnotHolonomy.ContractRevision20261029.ActualModelCovariantLeibniz

set_option synthInstance.maxHeartbeats 1000000

/-! Constant coordinate tensor units for the ORIGINAL coefficient
basis, without an orthonormality assumption. The SAME prescribed
covariant tensor is reconstructed from its actual weak partials and
the full original reference/LC lower term on arbitrary vector slots. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateTensorUnits
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelTensorCoefficients NativeModelCovariantTensor
open NativeNormalCoverCovariantTensor NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open ActualNormalOneFormJetExpansion ActualNormalLowerCoefficientOperators ActualNormalWeakGreenData

local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualCoordinateOneUnit (b : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
  actualModelTensorFromCoefficients (fun index : Fin 1 → Fin 4 =>
    if index 0=b then ASDDomains.coefficientBasis out else 0)

theorem actualCoordinateOneUnit_basis (b j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    actualCoordinateOneUnit b out (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j) =
      if j=b then ASDDomains.coefficientBasis out else 0 :=
  actualModelTensorFromCoefficients_basis _ (fun _ => j)

theorem actualCoordinateOneTensor_expansion
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) :
    T = ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      ASDDomains.coefficientBasis.repr (T (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) out •
        actualCoordinateOneUnit b out := by
  classical
  apply actualModelTensor_ext_basis
  intro index
  have he : (fun j : Fin 1 => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
      fun _ : Fin 1 => EuclideanSpace.basisFun (Fin 4) ℝ (index 0) := by
    funext j
    fin_cases j
    rfl
  rw [he]
  simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
    actualCoordinateOneUnit_basis]
  rw [Finset.sum_eq_single (index 0)]
  · simpa only [ite_true] using
      (ASDDomains.coefficientBasis.sum_repr (T (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ (index 0)))).symm
  · intro b hb hne
    simp only [if_neg (Ne.symm hne),smul_zero,Finset.sum_const_zero]
  · simp

theorem actualCoordinateTwoTensor_expansion
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) (v w : Model 4) :
    D ![v,w] = ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      (∑ a : Fin 4, v a * ASDDomains.coefficientBasis.repr
        (D ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) out) •
          actualCoordinateOneUnit b out (fun _ => w) := by
  have hcons (v w : Model 4) : Fin.cons v (fun _ : Fin 1 => w) = ![v,w] := by
    funext j
    fin_cases j <;> rfl
  have hfirst (b : Fin 4) :
      D ![v,EuclideanSpace.basisFun (Fin 4) ℝ b] = ∑ a : Fin 4, v a •
        D ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)
    have hh := congrArg (ev.comp D.curryLeft) ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
    simpa [ev,ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.curryLeft_apply,hcons] using hh.symm
  have hcoef (b : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
      ASDDomains.coefficientBasis.repr (D ![v,EuclideanSpace.basisFun (Fin 4) ℝ b]) out =
        ∑ a : Fin 4, v a * ASDDomains.coefficientBasis.repr
          (D ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) out := by
    rw [hfirst]
    change (ASDDomains.coefficientBasis.coord out) (∑ a : Fin 4, v a •
      D ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) = _
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [show D ![v,w] = (D.curryLeft v) (fun _ : Fin 1 => w) by
    rw [ContinuousMultilinearMap.curryLeft_apply,hcons]]
  rw [actualCoordinateOneTensor_expansion (D.curryLeft v)]
  simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro out hout
  congr 1
  simpa only [ContinuousMultilinearMap.curryLeft_apply,hcons] using hcoef b out

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)

theorem actualReferenceConstantTensor_basis
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) (a b : Fin 4) :
    actualReferenceCoverCovariantTensor S hS s (fun _ => T) z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
        actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) a b z T := by
  have he : ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] j)) := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  change actualModelCovariantTensor _ _ _ z _ = _
  rw [actualModelCovariantTensor_basis,actualModelCovariantCoefficient_oneForm]
  simp only [fderiv_const_apply,ContinuousLinearMap.zero_apply,ContinuousMultilinearMap.zero_apply,zero_add]
  exact (actualOneFormCoordinateRemainderOperator_apply (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s) (fun _ => T) a b z).symm

theorem actualReferenceConstantTensor_expansion
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) (z : Model 4) :
    actualReferenceCoverCovariantTensor S hS s (fun _ => T) z =
      ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
        ASDDomains.coefficientBasis.repr (T (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) out •
          actualReferenceCoverCovariantTensor S hS s (fun _ => actualCoordinateOneUnit b out) z := by
  apply actualModelTensor_ext_basis
  intro index
  have he : (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ (index 0),EuclideanSpace.basisFun (Fin 4) ℝ (index 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
    actualReferenceConstantTensor_basis]
  conv_lhs => rw [actualCoordinateOneTensor_expansion T]
  simp only [map_sum,map_smul]

def actualNormalPartialTensor
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  actualModelTensorFromCoefficients (fun index => actualNormalWeakPartialVector S hS s T D (index 0) (index 1) z)

theorem actualNormalPartialTensor_basis
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (a b : Fin 4) :
    actualNormalPartialTensor S hS s T D z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
        actualNormalWeakPartialVector S hS s T D a b z := by
  have he : ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] j)) := by
    funext j
    fin_cases j <;> rfl
  rw [he,actualNormalPartialTensor,actualModelTensorFromCoefficients_basis]
  rfl

theorem actualNormalWeakCovariantTensor_decomposition
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) :
    D z = actualNormalPartialTensor S hS s T D z +
      actualReferenceCoverCovariantTensor S hS s (fun _ => T z) z := by
  apply actualModelTensor_ext_basis
  intro index
  have he : (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ (index 0),EuclideanSpace.basisFun (Fin 4) ℝ (index 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [he,ContinuousMultilinearMap.add_apply,actualNormalPartialTensor_basis,
    actualReferenceConstantTensor_basis]
  simp only [actualNormalWeakPartialVector,sub_add_cancel]

theorem actualNormalWeakCovariantTensor_expansion
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z v w : Model 4) :
    D z ![v,w] = ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      ((∑ a : Fin 4, v a * ASDDomains.coefficientBasis.repr
          (actualNormalWeakPartialVector S hS s T D a b z) out) •
        actualCoordinateOneUnit b out (fun _ => w) +
      ASDDomains.coefficientBasis.repr (actualNormalOneValue T b z) out •
        actualReferenceCoverCovariantTensor S hS s (fun _ => actualCoordinateOneUnit b out) z ![v,w]) := by
  conv_lhs => rw [actualNormalWeakCovariantTensor_decomposition S hS s T D z]
  rw [ContinuousMultilinearMap.add_apply,actualCoordinateTwoTensor_expansion,
    actualReferenceConstantTensor_expansion]
  simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
    actualNormalPartialTensor_basis,Finset.sum_add_distrib,actualNormalOneValue]

#print axioms actualCoordinateOneTensor_expansion
#print axioms actualCoordinateTwoTensor_expansion
#print axioms actualReferenceConstantTensor_expansion
#print axioms actualNormalWeakCovariantTensor_expansion
end KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateTensorUnits
end

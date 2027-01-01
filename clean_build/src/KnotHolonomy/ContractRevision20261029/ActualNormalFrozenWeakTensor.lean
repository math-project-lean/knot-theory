import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalWeakSource
import KnotHolonomy.ContractRevision20261029.ActualNormalWeakCovariantTensor

/-! Reconstruct the original covariant rank-two witness from genuine
weak derivatives in the ONE fixed frozen normal frame. Both inverse
frame identities and the full original B/LC remainder are retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalFrozenWeakTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open ActualNormalFrozenScalarUnits ActualFrozenTwoTensorTrace ActualNormalCoulombValueL2
open ActualNormalOneFormJetExpansion ActualNormalWeakCovariantTensor ActualNormalReadoutLinearity
open ActualNormalCoulombCoefficients ActualNormalLowerCoefficientOperators
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalUnfrozenPartial (s : Completion.Surface disk) (z0 : Model 4)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (l : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4) (z : Model 4) : ℝ :=
  ∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j l*G j out d z

theorem actualNormalCoordinate_frozen_inverse
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (l : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) :
    ASDDomains.coefficientBasis.repr (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)) out =
      ∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j l*
        actualNormalFrozenScalarCoefficient S s z0 j out T z := by
  have h := fixedMatrixFrame_inverse
    (fun k => T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ k))
    (nativeNormalFrozenFrameMatrix S s z0) (nativeNormalFrozenFrameInverse S s z0)
    (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).1 l
  have hh := congrArg (ASDDomains.coefficientBasis.coord out) h
  change ASDDomains.coefficientBasis.coord out (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)) = _
  rw [← hh]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

theorem actualNormalUnfrozenPartial_memLp
    (s : Completion.Surface disk) (z0 : Model 4)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (hG : ∀ j out d, MemLp (G j out d) 2 volume)
    (l : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4) :
    MemLp (actualNormalUnfrozenPartial S s z0 G l out d) 2 volume :=
  memLp_finsetSum _ (fun j _ => (hG j out d).const_mul _)

theorem actualNormalUnfrozenPartial_frame
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (d j : Fin 4) (z : Model 4) :
    (∑ l : Fin 4, nativeNormalFrozenFrameMatrix S s z0 l j •
      (∑ out : Fin ASDDomains.coefficientDimension,
        actualNormalUnfrozenPartial S s z0 G l out d z • ASDDomains.coefficientBasis out)) =
      ∑ out : Fin ASDDomains.coefficientDimension, G j out d z • ASDDomains.coefficientBasis out := by
  have he (l : Fin 4) : (∑ out : Fin ASDDomains.coefficientDimension,
      actualNormalUnfrozenPartial S s z0 G l out d z • ASDDomains.coefficientBasis out) =
      ∑ k : Fin 4, nativeNormalFrozenFrameInverse S s z0 k l •
        (∑ out : Fin ASDDomains.coefficientDimension, G k out d z • ASDDomains.coefficientBasis out) := by
    simp only [actualNormalUnfrozenPartial,Finset.sum_smul,Finset.smul_sum,mul_smul]
    rw [Finset.sum_comm]
  simp_rw [he]
  exact fixedMatrixFrame_inverse
    (fun k => ∑ out : Fin ASDDomains.coefficientDimension, G k out d z • ASDDomains.coefficientBasis out)
    (nativeNormalFrozenFrameInverse S s z0) (nativeNormalFrozenFrameMatrix S s z0)
    (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).2 j

def actualNormalFrozenWeakTensor (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ) :=
  actualNormalWeakFirstTensor S hS s T (actualNormalUnfrozenPartial S s z0 G)

def actualNormalTensorFrozenArray (s : Completion.Surface disk) (z0 : Model 4)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (i j : Fin 4) : AdjointModel :=
  ∑ d : Fin 4, ∑ l : Fin 4,
    (nativeNormalFrozenFrameMatrix S s z0 d i*nativeNormalFrozenFrameMatrix S s z0 l j) •
      D ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ l]

theorem actualNormalFrozenWeakTensor_array
    (hS : S.GeometryConditions) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) :
    actualNormalTensorFrozenArray S s z0 (actualNormalFrozenWeakTensor S hS s z0 T G z) =
      (fun i j => ∑ d : Fin 4, nativeNormalFrozenFrameMatrix S s z0 d i •
        (∑ out : Fin ASDDomains.coefficientDimension, G j out d z • ASDDomains.coefficientBasis out)) +
      actualNormalOneFormFrozenRemainder S s z0 (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) T z := by
  funext i j
  simp only [actualNormalTensorFrozenArray,actualNormalFrozenWeakTensor,
    actualNormalWeakFirstTensor_basis,smul_add,Finset.sum_add_distrib,Pi.add_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    simp only [mul_smul,← Finset.smul_sum]
    rw [actualNormalUnfrozenPartial_frame S s z0 hz0 G d j z]
theorem actualNormalFrozenWeakTensor_row_coefficient
    (hS : S.GeometryConditions) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ASDDomains.coefficientBasis.repr (actualCoulombTargetSign r • normalFourJetReadout S s z0 z
      (actualNormalTensorFrozenArray S s z0 (actualNormalFrozenWeakTensor S hS s z0 T G z)) r) out =
      (∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z*G j out d z) +
        ASDDomains.coefficientBasis.repr (actualNormalOneFormLowerOperator S hS s z0 r z (T z)) out := by
  rw [actualNormalFrozenWeakTensor_array S hS s z0 hz0 T G z,normalFourJetReadout_add]
  simp only [Pi.add_apply,smul_add]
  rw [actualNormalCoulomb_principal_array_expansion]
  rw [map_add,Finsupp.add_apply]
  congr 1
  · change ASDDomains.coefficientBasis.coord out
        (∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z •
          (∑ input : Fin ASDDomains.coefficientDimension, G j input d z • ASDDomains.coefficientBasis input)) = _
    simp only [map_sum,map_smul,smul_eq_mul]
    simp [Finsupp.single_apply]
  · rw [actualNormalOneFormLowerOperator_apply]

#print axioms actualNormalCoordinate_frozen_inverse
#print axioms actualNormalFrozenWeakTensor_array
#print axioms actualNormalFrozenWeakTensor_row_coefficient
end KnotHolonomy.ContractRevision20261029.ActualNormalFrozenWeakTensor
end

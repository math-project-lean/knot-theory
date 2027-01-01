import KnotHolonomy.ContractRevision20261029.ActualNormalFrozenScalarUnits
import KnotHolonomy.ContractRevision20261029.ActualCoefficientDualTests

/-! Smooth scalar comparison fields in the original frozen one-tensor
units. The principal symbol is diagonal only in the coefficient-basis
index, while the FULL B/LC lower matrix retains every input component. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalScalarUnitComparison
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualNormalOneFormJetExpansion ActualNormalCoulombCoefficients
open ActualNormalLowerCoefficientOperators ActualNormalFrozenScalarUnits
open ActualCoefficientDualTests

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalScalarPrincipalCoefficient (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) (d : Fin 4) (z : Model 4) : ℝ :=
  if input=out then actualNormalCoulombCoefficient S s z0 r j d z else 0

include hS in
theorem actualNormalScalarPrincipalCoefficient_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (d : Fin 4) :
    ContDiffOn ℝ ∞ (actualNormalScalarPrincipalCoefficient S s z0 r out j input d)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  change ContDiffOn ℝ ∞ (fun z => if input=out then actualNormalCoulombCoefficient S s z0 r j d z else 0) _
  by_cases h : input=out
  · simpa only [actualNormalScalarPrincipalCoefficient,if_pos h] using
      actualNormalCoulombCoefficient_contDiffOn S hS s z0 r j d
  · simpa only [actualNormalScalarPrincipalCoefficient,if_neg h] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model 4 => (0 : ℝ)) _)

def actualNormalModelCoulombRow (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : AdjointModel :=
  (∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z •
    fderiv ℝ (actualNormalOneFormFrozenComponent S s z0 T j) z
      (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
    actualNormalOneFormLowerOperator S hS s z0 r z (T z)

theorem actualNormalScalarUnit_frozenComponent
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (j k : Fin 4) (input : Fin ASDDomains.coefficientDimension)
    (phi : Model 4 → ℝ) (z : Model 4) :
    actualNormalOneFormFrozenComponent S s z0
      (fun y => phi y • actualNormalFrozenOneUnit S s z0 j input) k z =
      if j=k then phi z • ASDDomains.coefficientBasis input else 0 := by
  have h := actualNormalFrozenOneUnit_frozen S s z0 hz0 j k input z
  unfold actualNormalOneFormFrozenComponent
  simp only [ContinuousMultilinearMap.smul_apply,smul_comm _ (phi z)]
  rw [← Finset.smul_sum]
  rw [show (∑ l : Fin 4, nativeNormalFrozenFrameMatrix S s z0 l k •
      actualNormalFrozenOneUnit S s z0 j input (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)) =
      (if j=k then (1 : ℝ) else 0) • ASDDomains.coefficientBasis input from h]
  by_cases hjk : j=k <;> simp only [hjk,if_true,if_false,one_smul,zero_smul,smul_zero]

theorem actualNormalScalarUnit_frozenDerivative
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (j k : Fin 4) (input : Fin ASDDomains.coefficientDimension)
    (phi : Model 4 → ℝ) (z v : Model 4) (hphi : DifferentiableAt ℝ phi z) :
    fderiv ℝ (actualNormalOneFormFrozenComponent S s z0
      (fun y => phi y • actualNormalFrozenOneUnit S s z0 j input) k) z v =
      if j=k then (fderiv ℝ phi z v) • ASDDomains.coefficientBasis input else 0 := by
  have he := funext (actualNormalScalarUnit_frozenComponent S s z0 hz0 j k input phi)
  rw [he]
  by_cases hjk : j=k
  · simp only [if_pos hjk]
    rw [fderiv_smul_const hphi]
    rfl
  · simp only [if_neg hjk,fderiv_const_apply,ContinuousLinearMap.zero_apply]

theorem actualNormalScalarUnit_coulombRow
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (r j : Fin 4) (out input : Fin ASDDomains.coefficientDimension)
    (phi : Model 4 → ℝ) (z : Model 4) (hphi : DifferentiableAt ℝ phi z) :
    ASDDomains.coefficientBasis.repr (actualNormalModelCoulombRow S hS s z0 r
      (fun y => phi y • actualNormalFrozenOneUnit S s z0 j input) z) out =
      (∑ d : Fin 4, actualNormalScalarPrincipalCoefficient S s z0 r out j input d z *
        fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
      actualNormalLowerScalarMatrix S hS s z0 r out j input z * phi z := by
  have hp : (∑ k : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r k d z •
      fderiv ℝ (actualNormalOneFormFrozenComponent S s z0
        (fun y => phi y • actualNormalFrozenOneUnit S s z0 j input) k) z
          (EuclideanSpace.basisFun (Fin 4) ℝ d)) =
      (∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z *
        fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) • ASDDomains.coefficientBasis input := by
    simp only [actualNormalScalarUnit_frozenDerivative S s z0 hz0 j _ input phi z _ hphi]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true,smul_smul,Finset.sum_smul]
    · intro k _ hkj
      simp only [if_neg (Ne.symm hkj),smul_zero,Finset.sum_const_zero]
    · simp
  unfold actualNormalModelCoulombRow
  rw [hp]
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Module.Basis.repr_self,Finsupp.single_apply]
  change (∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z *
      fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) *
        (if input=out then (1 : ℝ) else 0) +
      phi z * actualNormalLowerScalarMatrix S hS s z0 r out j input z = _
  by_cases hi : input=out
  · simp only [hi,if_true,actualNormalScalarPrincipalCoefficient,mul_one]
    ring
  · simp only [hi,if_false,actualNormalScalarPrincipalCoefficient,mul_zero,zero_mul,
      Finset.sum_const_zero,zero_add]
    exact mul_comm _ _

#print axioms actualNormalScalarPrincipalCoefficient_contDiffOn
#print axioms actualNormalScalarUnit_frozenDerivative
#print axioms actualNormalScalarUnit_coulombRow
end KnotHolonomy.ContractRevision20261029.ActualNormalScalarUnitComparison
end

import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorReconstruction
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Finite reconstruction and the actual product rule on the original
Euclidean covering model. These maps reconstruct one tensor from its
own basis coefficients; the subsequent cover covariant derivative uses
this construction with the literal derivative, B, and cover Christoffel
coefficients. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def actualModelTensorMonomial (index : Fin p → Fin n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
    (fun j => ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord (index j)).toContinuousLinearMap)

theorem actualModelTensorMonomial_basis (index k : Fin p → Fin n) :
    actualModelTensorMonomial index (fun j => EuclideanSpace.basisFun (Fin n) ℝ (k j)) =
      ∏ j, if index j = k j then (1 : ℝ) else 0 := by
  simp only [actualModelTensorMonomial,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  apply Finset.prod_congr rfl
  intro j hj
  change (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord (index j)
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis (k j)) = _
  rw [Module.Basis.coord_apply,Module.Basis.repr_self]
  simp only [Finsupp.single_apply]
  split_ifs <;> simp_all

def actualModelTensorFromCoefficients (c : (Fin p → Fin n) → W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W :=
  ∑ index : Fin p → Fin n, (actualModelTensorMonomial index).smulRight (c index)

theorem actualModelTensorFromCoefficients_basis (c : (Fin p → Fin n) → W)
    (k : Fin p → Fin n) :
    actualModelTensorFromCoefficients c (fun j => EuclideanSpace.basisFun (Fin n) ℝ (k j)) = c k := by
  classical
  simp only [actualModelTensorFromCoefficients,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smulRight_apply,actualModelTensorMonomial_basis]
  rw [Finset.sum_eq_single k]
  · simp
  · intro index hi hne
    obtain ⟨j,hj⟩ : ∃ j, index j ≠ k j := by
      by_contra h
      exact hne (funext (fun j => not_not.mp (not_exists.mp h j)))
    have hz : (∏ l, if index l = k l then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [hz,zero_smul]
  · simp

theorem actualModelTensor_ext_basis
    (T U : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (h : ∀ index : Fin p → Fin n,
      T (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j)) =
        U (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))) : T = U := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  exact Module.Basis.ext_multilinear
    (fun _ : Fin p => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) h

theorem actualModelTensorFromCoefficients_reconstruct
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W) :
    actualModelTensorFromCoefficients
      (fun index => T (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))) = T := by
  apply actualModelTensor_ext_basis
  intro index
  exact actualModelTensorFromCoefficients_basis _ index

theorem actualModelTensorFromCoefficients_contDiffOn
    {m : ℕ} (U : Set (Model m)) (c : Model m → (Fin p → Fin n) → W)
    (hc : ∀ index, ContDiffOn ℝ ∞ (fun z => c z index) U) :
    ContDiffOn ℝ ∞ (fun z => actualModelTensorFromCoefficients (c z)) U := by
  apply ContDiffOn.sum
  intro index hi
  exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model n) W
    (actualModelTensorMonomial index)).contDiff.comp_contDiffOn (hc index))

theorem actualModelTensor_fderiv_apply
    {m : ℕ} (f : Model m → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (Y : Fin p → Model m → Model n) (z v : Model m)
    (hf : DifferentiableAt ℝ f z) (hY : ∀ j, DifferentiableAt ℝ (Y j) z) :
    fderiv ℝ (fun y => f y (fun j => Y j y)) z v =
      fderiv ℝ f z v (fun j => Y j z) +
        ∑ j : Fin p, f z (Function.update (fun l => Y l z) j (fderiv ℝ (Y j) z v)) := by
  have hd := (hf.hasFDerivAt.continuousMultilinearMap_apply
    (fun j => (hY j).hasFDerivAt)).fderiv
  have hv := congrArg (fun L => L v) hd
  simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sum_apply,ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply] using hv

#print axioms actualModelTensorFromCoefficients_basis
#print axioms actualModelTensor_ext_basis
#print axioms actualModelTensorFromCoefficients_contDiffOn
#print axioms actualModelTensor_fderiv_apply

end KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients

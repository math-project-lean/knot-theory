import KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor

/-! Full tensor Leibniz identity for a scalar times a constant model
tensor. The reference coefficient and every Levi--Civita slot remain
literal. Only the scalar test is differentiated. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualModelCovariantLeibniz
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelTensorCoefficients NativeModelCovariantTensor

variable {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem actualModelCovariantTensor_scalar_const
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (K : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (phi : Model n → ℝ) (z : Model n) (hphi : DifferentiableAt ℝ phi z) :
    actualModelCovariantTensor g B (fun y => phi y • K) z =
      ((fderiv ℝ phi z).smulRight K).uncurryLeft +
        phi z • actualModelCovariantTensor g B (fun _ => K) z := by
  apply actualModelTensor_ext_basis
  intro index
  have hd : fderiv ℝ (fun y => phi y • K) z = (fderiv ℝ phi z).smulRight K :=
    fderiv_smul_const hphi K
  simp only [actualModelCovariantTensor_basis,ContinuousMultilinearMap.add_apply,
    ContinuousMultilinearMap.smul_apply,ContinuousLinearMap.uncurryLeft_apply,
    ContinuousLinearMap.smulRight_apply,actualModelCovariantCoefficient,
    hd,fderiv_const_apply,ContinuousLinearMap.zero_apply,
    ContinuousMultilinearMap.zero_apply,map_smul,smul_add,smul_sub,
    Finset.smul_sum,smul_smul,zero_add,Fin.tail]
  simp_rw [mul_comm (phi z)]
  have htail : Fin.tail (fun j : Fin (p+1) => EuclideanSpace.basisFun (Fin n) ℝ (index j)) =
      fun j : Fin p => EuclideanSpace.basisFun (Fin n) ℝ (index j.succ) := rfl
  rw [htail]
  abel

theorem actualModelCovariantTensor_scalar_const_apply
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (K : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (phi : Model n → ℝ) (z : Model n) (hphi : DifferentiableAt ℝ phi z)
    (v : Fin (p+1) → Model n) :
    actualModelCovariantTensor g B (fun y => phi y • K) z v =
      fderiv ℝ phi z (v 0) • K (Fin.tail v) +
        phi z • actualModelCovariantTensor g B (fun _ => K) z v := by
  rw [actualModelCovariantTensor_scalar_const g B K phi z hphi]
  simp only [ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.smul_apply,
    ContinuousLinearMap.uncurryLeft_apply,ContinuousLinearMap.smulRight_apply]

#print axioms actualModelCovariantTensor_scalar_const
#print axioms actualModelCovariantTensor_scalar_const_apply
end KnotHolonomy.ContractRevision20261029.ActualModelCovariantLeibniz
end

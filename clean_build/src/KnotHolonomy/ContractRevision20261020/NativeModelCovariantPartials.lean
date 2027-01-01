import KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor

/-! Exact Euclidean partials of the same covering tensor. The next
covariant tensor is converted back to ordinary derivatives using the
SAME B and the SAME covering Christoffel symbols. The formula is also
defined for two limiting tensor fields, so its actual L2 limit can be
used directly in weak integration by parts. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartials
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev NativeCovariantCalculus
open NativeModelCovariantTensor

variable {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance : NormedAddCommGroup (W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedAddCommGroup (Model n →L[ℝ] W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup

def actualModelTensorCoefficient
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (index : Fin p → Fin n) (z : Model n) : W :=
  f z (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))

def actualModelPartialCoefficient (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (i : Fin n) (index : Fin p → Fin n) (z : Model n) : W :=
  actualModelTensorCoefficient df (Fin.cons i index) z -
    B z (EuclideanSpace.basisFun (Fin n) ℝ i) (actualModelTensorCoefficient f index z) +
    ∑ slot : Fin p, ∑ l : Fin n,
      christoffel g (0 : Model n) z l i (index slot) •
        actualModelTensorCoefficient f (Function.update index slot l) z

theorem actualModelTensorCoefficient_fderiv
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (z : Model n) (hf : DifferentiableAt ℝ f z)
    (i : Fin n) (index : Fin p → Fin n) :
    fderiv ℝ (actualModelTensorCoefficient f index) z (EuclideanSpace.basisFun (Fin n) ℝ i) =
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ i)
        (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j)) := by
  let v : Fin p → Model n := fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j)
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) W v
  have h := (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  exact congrArg (fun A => A (EuclideanSpace.basisFun (Fin n) ℝ i)) h

theorem actualModelTensorCoefficient_partial_eq
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (z : Model n) (hf : DifferentiableAt ℝ f z)
    (i : Fin n) (index : Fin p → Fin n) :
    fderiv ℝ (actualModelTensorCoefficient f index) z (EuclideanSpace.basisFun (Fin n) ℝ i) =
      actualModelPartialCoefficient g B f (actualModelCovariantTensor g B f) i index z := by
  rw [actualModelTensorCoefficient_fderiv f z hf i index]
  have h := actualModelCovariantTensor_basis g B f z (Fin.cons i index)
  simp only [actualModelCovariantCoefficient,Fin.cons_zero,Fin.cons_succ] at h
  unfold actualModelPartialCoefficient actualModelTensorCoefficient
  rw [h]
  module

theorem actualModelTensorCoefficient_norm_le
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (index : Fin p → Fin n) :
    ‖A (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))‖ ≤ ‖A‖ := by
  have h := A.le_opNorm (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))
  simpa only [OrthonormalBasis.norm_eq_one,Finset.prod_const_one,mul_one] using h

theorem actualModelPartialCoefficient_sub
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f h : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df dh : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (i : Fin n) (index : Fin p → Fin n) :
    actualModelPartialCoefficient g B (f-h) (df-dh) i index =
      actualModelPartialCoefficient g B f df i index - actualModelPartialCoefficient g B h dh i index := by
  funext z
  simp only [actualModelPartialCoefficient,actualModelTensorCoefficient,Pi.sub_apply,
    ContinuousMultilinearMap.sub_apply,map_sub,smul_sub,Finset.sum_sub_distrib]
  module

def actualModelPartialSize (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (i : Fin n) (index : Fin p → Fin n) (z : Model n) : ℝ :=
  ‖B z‖ + ∑ slot : Fin p, ∑ l : Fin n, |christoffel g (0 : Model n) z l i (index slot)|

theorem actualModelPartialSize_nonneg
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (i : Fin n) (index : Fin p → Fin n) (z : Model n) :
    0 ≤ actualModelPartialSize g B i index z := by
  exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

theorem actualModelPartialCoefficient_norm_le
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (i : Fin n) (index : Fin p → Fin n) (z : Model n) :
    ‖actualModelPartialCoefficient g B f df i index z‖ ≤
      ‖df z‖ + actualModelPartialSize g B i index z * ‖f z‖ := by
  have hfirst : ‖actualModelTensorCoefficient df (Fin.cons i index) z‖ ≤ ‖df z‖ :=
    actualModelTensorCoefficient_norm_le (df z) (Fin.cons i index)
  have hB : ‖B z (EuclideanSpace.basisFun (Fin n) ℝ i)
      (actualModelTensorCoefficient f index z)‖ ≤ ‖B z‖ * ‖f z‖ := by
    have h := (B z).le_opNorm₂ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (actualModelTensorCoefficient f index z)
    simp only [OrthonormalBasis.norm_eq_one,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (actualModelTensorCoefficient_norm_le (f z) index) (norm_nonneg _))
  have hsum : ‖∑ slot : Fin p, ∑ l : Fin n,
      christoffel g (0 : Model n) z l i (index slot) •
        actualModelTensorCoefficient f (Function.update index slot l) z‖ ≤
      ∑ slot : Fin p, ∑ l : Fin n,
        |christoffel g (0 : Model n) z l i (index slot)| * ‖f z‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro slot hs
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro l hl
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (actualModelTensorCoefficient_norm_le (f z) (Function.update index slot l)) (abs_nonneg _)
  unfold actualModelPartialCoefficient
  calc
    _ ≤ (‖actualModelTensorCoefficient df (Fin.cons i index) z‖ +
        ‖B z (EuclideanSpace.basisFun (Fin n) ℝ i) (actualModelTensorCoefficient f index z)‖) +
        ‖∑ slot : Fin p, ∑ l : Fin n,
          christoffel g (0 : Model n) z l i (index slot) •
            actualModelTensorCoefficient f (Function.update index slot l) z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (‖df z‖ + ‖B z‖ * ‖f z‖) +
        ∑ slot : Fin p, ∑ l : Fin n,
          |christoffel g (0 : Model n) z l i (index slot)| * ‖f z‖ :=
      add_le_add (add_le_add hfirst hB) hsum
    _ = _ := by
      simp only [actualModelPartialSize,Finset.sum_mul,add_mul]
      ring

#print axioms actualModelTensorCoefficient_partial_eq
#print axioms actualModelPartialCoefficient_sub
#print axioms actualModelPartialCoefficient_norm_le

end KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartials

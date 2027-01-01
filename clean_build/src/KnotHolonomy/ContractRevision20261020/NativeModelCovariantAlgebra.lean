import KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor

/-! Evaluation of the SAME model covariant tensor on a moving field
family. The actual derivatives of those fields cancel exactly against
the derivative part of the SAME original Levi-Civita formula. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeModelCovariantAlgebra
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev NativeCovariantCalculus
open NativeModelTensorCoefficients NativeModelCovariantTensor

variable {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem actualModel_christoffel_basis (g : SmoothMetric (n := n) (Model n))
    (z : Model n) (i j : Fin n) :
    nativeChartChristoffelVector g (0 : Model n) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) =
      ∑ l : Fin n, christoffel g (0 : Model n) z l i j •
        EuclideanSpace.basisFun (Fin n) ℝ l := by
  classical
  apply PiLp.ext
  intro out
  simp [nativeChartChristoffelVector,WithLp.ofLp_sum,EuclideanSpace.basisFun_apply,
    PiLp.single_apply,Pi.single_apply]

theorem actualModel_tensor_christoffel_basis
    (g : SmoothMetric (n := n) (Model n))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (z : Model n) (index : Fin p → Fin n) (slot : Fin p) (i : Fin n) :
    T (Function.update (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j)) slot
      (nativeChartChristoffelVector g (0 : Model n) z
        (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ (index slot)))) =
      ∑ l : Fin n, christoffel g (0 : Model n) z l i (index slot) •
        T (fun j => EuclideanSpace.basisFun (Fin n) ℝ (Function.update index slot l j)) := by
  classical
  rw [actualModel_christoffel_basis]
  change T.toContinuousLinearMap (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j)) slot
    (∑ l : Fin n, christoffel g (0 : Model n) z l i (index slot) •
      EuclideanSpace.basisFun (Fin n) ℝ l) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [map_smul]
  congr 1
  apply congrArg T
  funext j
  by_cases hj : j = slot
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

theorem actualModelCovariantTensor_basis_geometric (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (z : Model n) (index : Fin (p+1) → Fin n) :
    actualModelCovariantTensor g B f z (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j)) =
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ (index 0))
        (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j.succ)) +
      B z (EuclideanSpace.basisFun (Fin n) ℝ (index 0))
        (f z (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j.succ))) -
      ∑ slot : Fin p, f z (Function.update
        (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j.succ)) slot
        (nativeChartChristoffelVector g (0 : Model n) z
          (EuclideanSpace.basisFun (Fin n) ℝ (index 0))
          (EuclideanSpace.basisFun (Fin n) ℝ (index slot.succ)))) := by
  rw [actualModelCovariantTensor_basis]
  simp only [actualModelCovariantCoefficient,actualModel_tensor_christoffel_basis]

theorem actualModelCovariantTensor_basis_moving_fields
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (z : Model n) (index : Fin (p+1) → Fin n)
    (Y : Fin (p+1) → VectorField (n := n) (M := Model n))
    (hy : ∀ j, Y j z = EuclideanSpace.basisFun (Fin n) ℝ (index j))
    (hf : DifferentiableAt ℝ f z) (hY : ∀ j, DifferentiableAt ℝ (Y j) z) :
    actualModelCovariantTensor g B f z (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j)) =
      fderiv ℝ (fun y => f y (fun j => Y j.succ y)) z (Y 0 z) +
        B z (Y 0 z) (f z (fun j => Y j.succ z)) -
        ∑ slot : Fin p, f z (Function.update (fun j => Y j.succ z) slot
          (leviCivitaFormula g (Y slot.succ) (Y 0) z)) := by
  rw [actualModelTensor_fderiv_apply f (fun j => Y j.succ) z (Y 0 z) hf (fun j => hY j.succ)]
  simp_rw [actualModel_leviCivita,ContinuousMultilinearMap.map_update_add]
  rw [Finset.sum_add_distrib]
  have hc := actualModelCovariantTensor_basis_geometric g B f z index
  simp only [hy] at *
  rw [hc]
  abel

#print axioms actualModel_christoffel_basis
#print axioms actualModelCovariantTensor_basis_geometric
#print axioms actualModelCovariantTensor_basis_moving_fields

end KnotHolonomy.ContractRevision20261020.NativeModelCovariantAlgebra

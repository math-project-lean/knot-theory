import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTensorDeckCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Linear

noncomputable section
open Set Function
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction

/-- Reindexing the finite tensor coordinates keeps the original source action
and conjugates exactly the fiber action. Finiteness comes from the same finite
deck subgroup, with no new group or regularity hypothesis. -/
theorem same_finite_coordinate_reindex_keeps_the_source_and_literal_deck_action
    {E A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃ₗᵢ[ℝ] B)
    (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (A ≃ₗᵢ[ℝ] A))) [Fintype Gamma] :
    ∃ Phi : ((E ≃ₗᵢ[ℝ] E) × (A ≃ₗᵢ[ℝ] A)) →*
      ((E ≃ₗᵢ[ℝ] E) × (B ≃ₗᵢ[ℝ] B)),
      (∀ g, (Phi g).1 = g.1) ∧
      (∀ g a, (Phi g).2 (e a) = e (g.2 a)) ∧
      (↑(Gamma.map Phi) : Set ((E ≃ₗᵢ[ℝ] E) × (B ≃ₗᵢ[ℝ] B))).Finite := by
  classical
  let lift : ((E ≃ₗᵢ[ℝ] E) × (A ≃ₗᵢ[ℝ] A)) →* (B ≃ₗᵢ[ℝ] B) :=
    { toFun := fun g => (e.symm.trans g.2).trans e
      map_one' := by
        apply LinearIsometryEquiv.ext
        intro b
        change e (e.symm b) = b
        exact e.apply_symm_apply b
      map_mul' := by
        intro g h
        apply LinearIsometryEquiv.ext
        intro b
        change e (g.2 (h.2 (e.symm b))) =
          e (g.2 (e.symm (e (h.2 (e.symm b)))))
        rw [e.symm_apply_apply] }
  let Phi := (MonoidHom.fst (E ≃ₗᵢ[ℝ] E) (A ≃ₗᵢ[ℝ] A)).prod lift
  refine ⟨Phi,fun _ => rfl,?_,?_⟩
  · intro g a
    change e (g.2 (e.symm (e a))) = e (g.2 a)
    rw [e.symm_apply_apply]
  · rw [Subgroup.coe_map]
    have hFinite : (Gamma : Set ((E ≃ₗᵢ[ℝ] E) × (A ≃ₗᵢ[ℝ] A))).Finite :=
      Set.finite_coe_iff.mp (inferInstance : Finite Gamma)
    exact hFinite.image Phi

/-- The inverse of the given tensor coordinates turns the actual induced
coordinate equivariance into the original covariant tensor equivariance in
every rank. The source and fiber actions are exactly the given ones. -/
theorem same_inverse_tensor_coordinates_restore_literal_covariant_equivariance
    {p : ℕ} {E F A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (coord : (ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) ≃L[ℝ] A)
    (e : A ≃ₗᵢ[ℝ] B)
    (D : E ≃ₗᵢ[ℝ] E) (rho : F ≃ₗᵢ[ℝ] F) (R : B ≃ₗᵢ[ℝ] B)
    (hAction : ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F,
      R (e (coord T)) = e (coord
        (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            D.symm.toContinuousLinearEquiv.toContinuousLinearMap)))))
    (v : E → B) (hEquiv : ∀ x, v (D x) = R (v x)) :
    let theta := fun x => coord.symm (e.symm (v x))
    ∀ (x : E) (w : Fin p → E),
      theta (D x) (fun j => D (w j)) = rho (theta x w) := by
  intro theta x w
  have hTheta : theta (D x) =
      rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((theta x).compContinuousLinearMap (fun _ =>
          D.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
    apply coord.injective
    apply e.injective
    have ha := hAction (theta x)
    change R (e (coord (coord.symm (e.symm (v x))))) = _ at ha
    rw [coord.apply_symm_apply,e.apply_symm_apply] at ha
    change e (coord (coord.symm (e.symm (v (D x))))) = _
    rw [coord.apply_symm_apply,e.apply_symm_apply,hEquiv]
    exact ha
  have he := congrArg (fun T => T (fun j => D (w j))) hTheta
  change theta (D x) (fun j => D (w j)) =
    rho (theta x (fun j => D.symm (D (w j)))) at he
  simpa only [D.symm_apply_apply] using he

/-- When the source action is the literal original deck function, its actual
Frechet derivative is the same linear source action. This supplies the exact
argument list required by the original tensor descent theorem. -/
theorem same_literal_linear_deck_function_has_its_actual_source_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E ≃ₗᵢ[ℝ] E) (deck : E → E) (hDeck : ∀ x, D x = deck x) :
    ∀ x v, fderiv ℝ deck x v = D v := by
  have hfun : deck = D.toContinuousLinearEquiv.toContinuousLinearMap :=
    funext (fun x => (hDeck x).symm)
  intro x v
  rw [hfun,D.toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction

import KnotHolonomy.ContractRevision20261125.P003.BoundaryAdjointModel

/-! Actual normalized-trace adjoint-fiber transport through a unitary frame. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryAdjointConjugation
open KnotHolonomy.FullContracts20261013.ASDAdjoint

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [CompleteSpace V] [CompleteSpace W]

theorem unitary_adjoint (U : V ≃ₗᵢ[ℂ] W) :
    U.toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact U.inner_map_eq_flip x y

def conjugateLinear (U : V ≃ₗᵢ[ℂ] W) : FrobeniusEnd V ≃ₗ[ℂ] FrobeniusEnd W :=
  (FrobeniusEnd.operatorLinearEquiv V).trans
    (LinearMap.toContinuousLinearMap.symm.trans
      (U.toLinearEquiv.conj.trans
        (LinearMap.toContinuousLinearMap.trans (FrobeniusEnd.operatorLinearEquiv W).symm)))

theorem toEnd_conjugateLinear (U : V ≃ₗᵢ[ℂ] W) (T : FrobeniusEnd V) :
    FrobeniusEnd.toEnd W (conjugateLinear U T) =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((FrobeniusEnd.toEnd V T).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro w
  rfl

theorem trace_conjugateLinear (U : V ≃ₗᵢ[ℂ] W) (T : FrobeniusEnd V) :
    FrobeniusEnd.trace W (conjugateLinear U T) = FrobeniusEnd.trace V T :=
  LinearMap.trace_conj' (FrobeniusEnd.toEnd V T).toLinearMap U.toLinearEquiv

theorem star_conjugateLinear (U : V ≃ₗᵢ[ℂ] W) (T : FrobeniusEnd V) :
    star (conjugateLinear U T) = conjugateLinear U (star T) := by
  change (FrobeniusEnd.toEnd W (conjugateLinear U T)).adjoint =
    FrobeniusEnd.toEnd W (conjugateLinear U (star T))
  rw [toEnd_conjugateLinear, toEnd_conjugateLinear,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    unitary_adjoint, unitary_adjoint]
  apply ContinuousLinearMap.ext
  intro w
  rfl

def conjugationLinear (U : V ≃ₗᵢ[ℂ] W) : AdjointFiber V ≃ₗ[ℝ] AdjointFiber W where
  toFun T := ⟨conjugateLinear U T.val, by
    constructor
    · change star (conjugateLinear U T.val) = -conjugateLinear U T.val
      rw [show star (conjugateLinear U T.val) = conjugateLinear U (star T.val) from
        star_conjugateLinear U T.val, T.property.1, map_neg]
    · change FrobeniusEnd.trace W (conjugateLinear U T.val) = 0
      rw [show FrobeniusEnd.trace W (conjugateLinear U T.val) = FrobeniusEnd.trace V T.val from
        trace_conjugateLinear U T.val]
      exact T.property.2⟩
  invFun T := ⟨conjugateLinear U.symm T.val, by
    constructor
    · change star (conjugateLinear U.symm T.val) = -conjugateLinear U.symm T.val
      rw [show star (conjugateLinear U.symm T.val) = conjugateLinear U.symm (star T.val) from
        star_conjugateLinear U.symm T.val, T.property.1, map_neg]
    · change FrobeniusEnd.trace V (conjugateLinear U.symm T.val) = 0
      rw [show FrobeniusEnd.trace V (conjugateLinear U.symm T.val) = FrobeniusEnd.trace W T.val from
        trace_conjugateLinear U.symm T.val]
      exact T.property.2⟩
  left_inv T := by
    apply Subtype.ext
    change FrobeniusEnd.toEnd V (conjugateLinear U.symm (conjugateLinear U T.val)) =
      FrobeniusEnd.toEnd V T.val
    rw [toEnd_conjugateLinear, toEnd_conjugateLinear]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv T := by
    apply Subtype.ext
    change FrobeniusEnd.toEnd W (conjugateLinear U (conjugateLinear U.symm T.val)) =
      FrobeniusEnd.toEnd W T.val
    rw [toEnd_conjugateLinear, toEnd_conjugateLinear]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.apply_symm_apply]
  map_add' S T := Subtype.ext ((conjugateLinear U).map_add S.val T.val)
  map_smul' r T := Subtype.ext (((conjugateLinear U).restrictScalars ℝ).map_smul r T.val)

theorem toEnd_conjugationLinear (U : V ≃ₗᵢ[ℂ] W) (T : AdjointFiber V) :
    AdjointFiber.toEnd W (conjugationLinear U T) =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((AdjointFiber.toEnd V T).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
  toEnd_conjugateLinear U T.val

theorem norm_conjugationLinear (U : V ≃ₗᵢ[ℂ] W) (T : AdjointFiber V) :
    ‖conjugationLinear U T‖ = ‖T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [AdjointFiber.norm_sq_trace, AdjointFiber.norm_sq_trace]
  have he : ((AdjointFiber.toEnd W (conjugationLinear U T)).adjoint.comp
      (AdjointFiber.toEnd W (conjugationLinear U T))) =
      FrobeniusEnd.toEnd W (conjugateLinear U
        ((AdjointFiber.toEnd V T).adjoint.comp (AdjointFiber.toEnd V T))) := by
    rw [toEnd_conjugationLinear, toEnd_conjugateLinear,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      unitary_adjoint, unitary_adjoint]
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.symm_apply_apply]
  rw [he]
  change (1/2 : ℝ) * (FrobeniusEnd.trace W (conjugateLinear U
      ((AdjointFiber.toEnd V T).adjoint.comp (AdjointFiber.toEnd V T)))).re =
    (1/2 : ℝ) * (FrobeniusEnd.trace V
      ((AdjointFiber.toEnd V T).adjoint.comp (AdjointFiber.toEnd V T))).re
  rw [trace_conjugateLinear]

def conjugation (U : V ≃ₗᵢ[ℂ] W) : AdjointFiber V ≃ₗᵢ[ℝ] AdjointFiber W :=
  { toLinearEquiv := conjugationLinear U, norm_map' := norm_conjugationLinear U }

theorem toEnd_conjugation (U : V ≃ₗᵢ[ℂ] W) (T : AdjointFiber V) :
    AdjointFiber.toEnd W (conjugation U T) =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((AdjointFiber.toEnd V T).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
  toEnd_conjugationLinear U T

#print axioms conjugation
#print axioms toEnd_conjugation

end KnotHolonomy.ContractRevision20261125.P003.BoundaryAdjointConjugation

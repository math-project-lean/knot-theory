import KnotHolonomy.P002I02.OriginalNativeAdjointFrames

/-! The original regular and singular adjoint frames preserve the intrinsic
normalised Frobenius metric. This is derived from their literal conjugation
by the original rank-two unitary frame, not supplied as a new isometry input. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors

universe u v

theorem originalUnitaryConjugation_gramTrace
    {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    (U : V ≃ₗᵢ[ℂ] W) (T : V →L[ℂ] V) :
    LinearMap.trace ℂ W
      (((U.toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap).adjoint.comp
        ((U.toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap =
      LinearMap.trace ℂ V (T.adjoint.comp T).toLinearMap := by
  have h : (((U.toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap).adjoint.comp
      ((U.toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap =
      U.toLinearEquiv.conj (T.adjoint.comp T).toLinearMap := by
    ext x
    simp only [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, LinearEquiv.conj_apply,
      LinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [h, LinearMap.trace_conj']

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalNativeFrame_norm (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (T : Fiber S.bundle (originalNativePoint S i z)) :
    ‖originalNativeFrame S i z T‖ = ‖T‖ := by
  have h : ‖originalNativeFrame S i z T‖ ^ 2 = ‖T‖ ^ 2 := by
    rw [AdjointFiber.norm_sq_trace, AdjointFiber.norm_sq_trace,
      originalNativeFrame_conjugation]
    congr 2
    exact originalUnitaryConjugation_gramTrace (originalNativeUnitaryFrame S i z)
      (AdjointFiber.toEnd _ T)
  nlinarith [norm_nonneg (originalNativeFrame S i z T), norm_nonneg T]

/-- Bundling the already fixed original frame; its map is unchanged. -/
def originalNativeFrameIsometry (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    Fiber S.bundle (originalNativePoint S i z) ≃ₗᵢ[ℝ] AdjointModel :=
  { (originalNativeFrame S i z).toLinearEquiv with
    norm_map' := originalNativeFrame_norm S i z }

@[simp] theorem originalNativeFrameIsometry_apply (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (T : Fiber S.bundle (originalNativePoint S i z)) :
    originalNativeFrameIsometry S i z T = originalNativeFrame S i z T := rfl

theorem originalNativeFrame_inner (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (T U : Fiber S.bundle (originalNativePoint S i z)) :
    inner ℝ (originalNativeFrame S i z T) (originalNativeFrame S i z U) = inner ℝ T U :=
  (originalNativeFrameIsometry S i z).inner_map_map T U

#print axioms originalUnitaryConjugation_gramTrace
#print axioms originalNativeFrame_norm
#print axioms originalNativeFrameIsometry
#print axioms originalNativeFrame_inner

end KnotHolonomy.P002I02

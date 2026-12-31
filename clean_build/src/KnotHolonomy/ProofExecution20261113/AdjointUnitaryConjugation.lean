import KnotHolonomy.FullContracts20261013.ASDAdjoint

noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDAdjoint
universe u v
run_cmd do let err ← IO.getStderr; err.putStrLn "B38_BOUNDARY:BEGIN:NOT_PASS"; err.flush

variable {V : Type u} {W : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]

private theorem trace_conj (U : V ≃ₗᵢ[ℂ] W) (T : V →L[ℂ] V) :
    LinearMap.trace ℂ W (U.conjStarAlgEquiv T).toLinearMap =
      LinearMap.trace ℂ V T.toLinearMap := by
  have hc : (U.conjStarAlgEquiv T).toLinearMap = U.toLinearEquiv.conj T.toLinearMap := by
    ext x
    rfl
  rw [hc, LinearMap.trace_conj']

private theorem conjugate_mem (U : V ≃ₗᵢ[ℂ] W) (T : AdjointFiber V) :
    U.conjStarAlgEquiv (AdjointFiber.toEnd V T) ∈ adjointSubmodule W := by
  have ht : star T.val = -T.val := by
    exact skewAdjoint.mem_iff.mp T.property.1
  change star (AdjointFiber.toEnd V T) = -(AdjointFiber.toEnd V T) at ht
  have hz : LinearMap.trace ℂ V (AdjointFiber.toEnd V T).toLinearMap = 0 := by
    exact T.property.2
  constructor
  · change star (U.conjStarAlgEquiv (AdjointFiber.toEnd V T)) =
      -(U.conjStarAlgEquiv (AdjointFiber.toEnd V T))
    rw [← map_star, ht, map_neg]
  · change LinearMap.trace ℂ W (U.conjStarAlgEquiv (AdjointFiber.toEnd V T)).toLinearMap = 0
    rw [trace_conj, hz]

run_cmd do let err ← IO.getStderr; err.putStrLn "B38_BOUNDARY:ADJOINT_MEMBERSHIP:NOT_PASS"; err.flush

private def conjugateLinearEquiv (U : V ≃ₗᵢ[ℂ] W) : AdjointFiber V ≃ₗ[ℝ] AdjointFiber W where
  toFun T := ⟨U.conjStarAlgEquiv (AdjointFiber.toEnd V T), conjugate_mem U T⟩
  invFun T := ⟨U.symm.conjStarAlgEquiv (AdjointFiber.toEnd W T), conjugate_mem U.symm T⟩
  left_inv T := by
    apply Subtype.ext
    exact U.conjStarAlgEquiv.symm_apply_apply T.val
  right_inv T := by
    apply Subtype.ext
    exact U.conjStarAlgEquiv.apply_symm_apply T.val
  map_add' A B := by
    apply Subtype.ext
    exact map_add U.conjStarAlgEquiv A.val B.val
  map_smul' r A := by
    apply Subtype.ext
    change U.conjStarAlgEquiv (r • A.val) = r • U.conjStarAlgEquiv A.val
    rw [← IsScalarTower.algebraMap_smul ℂ r A.val, map_smul]
    exact IsScalarTower.algebraMap_smul ℂ r _

private theorem conjugate_norm (U : V ≃ₗᵢ[ℂ] W) (T : AdjointFiber V) :
    ‖conjugateLinearEquiv U T‖ = ‖T‖ := by
  have hstar : (U.conjStarAlgEquiv (AdjointFiber.toEnd V T)).adjoint =
      U.conjStarAlgEquiv (AdjointFiber.toEnd V T).adjoint := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using
      (map_star U.conjStarAlgEquiv (AdjointFiber.toEnd V T)).symm
  have hcomp : (U.conjStarAlgEquiv (AdjointFiber.toEnd V T)).adjoint.comp
      (U.conjStarAlgEquiv (AdjointFiber.toEnd V T)) =
      U.conjStarAlgEquiv ((AdjointFiber.toEnd V T).adjoint.comp (AdjointFiber.toEnd V T)) := by
    rw [hstar]
    simpa only [ContinuousLinearMap.mul_def] using
      (map_mul U.conjStarAlgEquiv (AdjointFiber.toEnd V T).adjoint (AdjointFiber.toEnd V T)).symm
  have hs : ‖conjugateLinearEquiv U T‖ ^ 2 = ‖T‖ ^ 2 := by
    rw [AdjointFiber.norm_sq_trace, AdjointFiber.norm_sq_trace]
    change (1 / 2 : ℝ) * (LinearMap.trace ℂ W
      (((U.conjStarAlgEquiv (AdjointFiber.toEnd V T)).adjoint.comp
      (U.conjStarAlgEquiv (AdjointFiber.toEnd V T))).toLinearMap)).re = _
    rw [hcomp, trace_conj]
  nlinarith [norm_nonneg (conjugateLinearEquiv U T), norm_nonneg T]

run_cmd do let err ← IO.getStderr; err.putStrLn "B38_BOUNDARY:NORM:NOT_PASS"; err.flush

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def adjointConjugation (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G)
    (U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) : Fiber E q ≃ₗᵢ[ℝ] AdjointModel where
  toLinearEquiv := conjugateLinearEquiv U
  norm_map' := conjugate_norm U

theorem adjointConjugation_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) (U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model), (fun T : ASDAdjoint.Fiber E q => ASDAdjoint.AdjointFiber.toEnd SU2Model (adjointConjugation E q U T)) = ASDAdjoint.conjugateInFrame E q U := by
  intro K d G E q U
  funext T
  ext x
  rfl

theorem adjointConjugation_symm_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) (U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model), (fun T : ASDAdjoint.AdjointModel => ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) ((adjointConjugation E q U).symm T)) = (fun T : ASDAdjoint.AdjointModel => U.symm.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd SU2Model T)) := by
  intro K d G E q U
  funext T
  rfl

theorem adjointConjugation_transition_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) (U V : E.Fiber q ≃ₗᵢ[ℂ] SU2Model), (fun T : ASDAdjoint.AdjointModel => ASDAdjoint.AdjointFiber.toEnd SU2Model (adjointConjugation E q V ((adjointConjugation E q U).symm T))) = (fun T : ASDAdjoint.AdjointModel => (U.symm.trans V).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd SU2Model T)) := by
  intro K d G E q U V
  funext T
  ext x
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B38_BOUNDARY:TRANSITION:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B38_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation

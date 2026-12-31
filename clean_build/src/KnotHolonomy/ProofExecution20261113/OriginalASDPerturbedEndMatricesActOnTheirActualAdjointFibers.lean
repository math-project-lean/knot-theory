import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation

noncomputable section

open Bundle Manifold Set
open scoped Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers

universe u

private theorem model_action (T : ASDAdjoint.AdjointModel) (A : Matrix2)
    (h : ASDAdjoint.modelMatrix T = A) (z : SU2Model) :
    ASDAdjoint.AdjointFiber.toEnd SU2Model T z =
      WithLp.toLp 2 (fun i => ∑ j : Fin 2, A i j * z j) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have hMatrix :
      ASDAdjoint.modelMatrix T =
        LinearMap.toMatrix b b (ASDAdjoint.AdjointFiber.toEnd SU2Model T).toLinearMap := by
    ext i j
    simp [ASDAdjoint.modelMatrix, LinearMap.toMatrix_apply, b]
  have hMap :
      (ASDAdjoint.AdjointFiber.toEnd SU2Model T).toLinearMap = A.toEuclideanLin := by
    apply (LinearMap.toMatrix b b).injective
    rw [← hMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    exact h
  exact congrArg (fun f : SU2Model →ₗ[ℂ] SU2Model => f z) hMap

set_option linter.style.haveILetI false in
private theorem end_unitary_read {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    let q := ASDGeometry.endPoint G side p hp
    ∃ U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, ∀ z, ASDReference.endCoefficient E side q z = U z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
  let e := if side then E.outer else E.inner
  letI : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  letI : MemTrivializationAtlas e := by cases side <;> dsimp [e] <;> infer_instance
  have hBase : q.val ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  let c := e.continuousLinearEquivAt ℂ q.val hBase
  have hNorm (w : SU2Model) : ‖c.symm w‖ = ‖w‖ := by
    rw [show c.symm w = e.symmL ℂ q.val w from
      congrFun (e.symm_continuousLinearEquivAt_eq hBase) w]
    have hInner : inner ℂ (e.symmL ℂ q.val w) (e.symmL ℂ q.val w) = inner ℂ w w := by
      cases side
      · exact E.inner_unitary pe w w
      · exact E.outer_unitary pe w w
    have hSq := congrArg (RCLike.re (K := ℂ)) hInner
    rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at hSq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  let U : SU2Model ≃ₗᵢ[ℂ] E.Fiber q := ⟨c.symm.toLinearEquiv, hNorm⟩
  refine ⟨U.symm, ?_⟩
  intro z
  change _ = c z
  rw [Trivialization.continuousLinearEquivAt_apply]
  cases side <;> rfl

theorem the_original_perturbed_end_matrices_act_on_their_actual_adjoint_fibers :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
    let q := ASDGeometry.endPoint S.completion side p hp
    ∃ L : su2 →L[ℝ] ASDAdjoint.Fiber S.bundle q,
      ∀ (A : su2) (z : S.bundle.Fiber q),
        ASDReference.endCoefficient S.bundle side q
          (ASDAdjoint.AdjointFiber.toEnd _ (L A) z) =
        WithLp.toLp 2 (fun i => ∑ j : Fin 2, (A : Matrix2) i j *
          ASDReference.endCoefficient S.bundle side q z j) := by
  intro K d ν omega S side p hp q
  obtain ⟨U, hU⟩ := end_unitary_read S.bundle side p hp
  let model : su2 ≃ₗ[ℝ] ASDAdjoint.AdjointModel :=
    SU2HilbertTrace.toActual.symm.toLinearEquiv.trans
      AdjointModelIdentification.modelLinearEquiv.symm
  let fiber := (AdjointUnitaryConjugation.adjointConjugation S.bundle q U).symm
  let L : su2 →L[ℝ] ASDAdjoint.Fiber S.bundle q :=
    (model.trans fiber.toLinearEquiv).toLinearMap.toContinuousLinearMap
  refine ⟨L, ?_⟩
  intro A z
  have hM : ASDAdjoint.modelMatrix (model A) = (A : Matrix2) := by
    rw [← AdjointModelIdentification.modelLinearEquiv_full_value]
    change SU2HilbertTrace.toMatrix
        (AdjointModelIdentification.modelLinearEquiv
          (AdjointModelIdentification.modelLinearEquiv.symm (SU2HilbertTrace.toActual.symm A))) =
      (A : Matrix2)
    rw [LinearEquiv.apply_symm_apply, SU2HilbertTrace.toMatrix_symm]
  have hConj :=
    congrFun (AdjointUnitaryConjugation.adjointConjugation_symm_full_value S.bundle q U) (model A)
  rw [hU z, hU (ASDAdjoint.AdjointFiber.toEnd _ (L A) z)]
  change U (ASDAdjoint.AdjointFiber.toEnd _ (fiber (model A)) z) = _
  rw [hConj]
  change U (U.symm (ASDAdjoint.AdjointFiber.toEnd SU2Model (model A) (U z))) = _
  rw [U.apply_symm_apply]
  exact model_action (model A) A hM (U z)

#print axioms the_original_perturbed_end_matrices_act_on_their_actual_adjoint_fibers

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers

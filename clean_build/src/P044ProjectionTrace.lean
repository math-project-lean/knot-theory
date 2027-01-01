import KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm

/-! The original atlas reduction identifies the 00-entry with the
intrinsic trace against the SAME physical rank-one projection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Projection
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType

universe u v

theorem trace_comp_projector_eq_first
    (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V ≃ₗᵢ[ℂ] SU2Model) (P T : V →L[ℂ] V)
    (hP : ∀ y, U (P y) = WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (U y) 0 else 0)) :
    LinearMap.trace ℂ V (T.toLinearMap.comp P.toLinearMap) =
      (U (T (U.symm (EuclideanSpace.basisFun (Fin 2) ℂ 0)))) 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let c := U.toLinearEquiv
  have hmatrix : LinearMap.toMatrix b b (c.conj P.toLinearMap) =
      (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    change (U (P (U.symm (EuclideanSpace.basisFun (Fin 2) ℂ j)))) i = _
    rw [hP]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  have htrace : LinearMap.trace ℂ V (T.toLinearMap.comp P.toLinearMap) =
      Matrix.trace (LinearMap.toMatrix b b (c.conj T.toLinearMap) *
        LinearMap.toMatrix b b (c.conj P.toLinearMap)) := by
    rw [← LinearMap.toMatrix_comp b b b,
      ← c.conj_comp P.toLinearMap T.toLinearMap, ← LinearMap.trace_eq_matrix_trace ℂ b]
    exact (LinearMap.trace_conj' _ _).symm
  rw [htrace, hmatrix]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  change _ * 1 + _ * 0 + (_ * 0 + _ * 0) = _
  simp only [mul_one, mul_zero, add_zero]
  simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  rfl

variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

include hS in
theorem atlas_model_entry_eq_projected_trace
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts s).chart)
    (hq : (coverPoint n (S.atlas.charts s).chart z).val ∈ S.normalReduction.neighborhood)
    (T : Fiber S.bundle (coverPoint n (S.atlas.charts s).chart z)) :
    modelMatrix ((S.atlas.charts s).fiberIsometry z T) 0 0 =
      LinearMap.trace ℂ (S.bundle.Fiber (coverPoint n (S.atlas.charts s).chart z))
        ((AdjointFiber.toEnd _ T).toLinearMap.comp
          (S.normalReduction.projection ⟨(coverPoint n (S.atlas.charts s).chart z).val,hq⟩).toLinearMap) := by
  let q := coverPoint n (S.atlas.charts s).chart z
  let U := (S.atlas.charts s).unitaryFrame z
  rw [trace_comp_projector_eq_first (S.bundle.Fiber q) U
    (S.normalReduction.projection ⟨q.val,hq⟩) (AdjointFiber.toEnd _ T)
      (hS.atlasReduction.2 s z hq)]
  unfold modelMatrix
  rw [(S.atlas.charts s).frame_conjugation z T]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Projection

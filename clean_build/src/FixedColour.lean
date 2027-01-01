import NormalColour
import PhysicalBlocks

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff RealInnerProductSpace

namespace Knot036.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def recolour (T : E ≃ₗᵢ[ℝ] RGB) : (E →L[ℝ] E) →L[ℝ] ColOp :=
  (ContinuousLinearMap.compL ℝ RGB E RGB T.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ RGB E E).flip
      T.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem recolour_apply (T : E ≃ₗᵢ[ℝ] RGB) (L : E →L[ℝ] E) (v : RGB) :
    recolour T L v = T (L (T.symm v)) := rfl

def colourBasis (T : E ≃ₗᵢ[ℝ] RGB) : Module.Basis (Fin 3) ℝ E :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map T.symm.toLinearEquiv

theorem colourMatrix_recolour (T : E ≃ₗᵢ[ℝ] RGB) (L : E →L[ℝ] E) :
    colourMatrix (recolour T L) = LinearMap.toMatrix (colourBasis T) (colourBasis T) L.toLinearMap := by
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply]
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change recolour T L (EuclideanSpace.single j (1 : ℝ)) i =
    b.repr (T (L (T.symm (b j)))) i
  rw [recolour_apply]
  simp only [b, OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

def readConnection (T : E ≃ₗᵢ[ℝ] RGB) (C : Connection E) : Connection RGB :=
  fun z => (recolour T).comp (C z)

theorem readConnection_smooth (T : E ≃ₗᵢ[ℝ] RGB) (C : Connection E) (U : Set Plane)
    (hc : ContDiffOn ℝ ∞ C U) : ContDiffOn ℝ ∞ (readConnection T C) U :=
  by
    exact ContDiffOn.clm_comp (g := fun _ : Plane => recolour T) contDiffOn_const hc

private theorem recolour_adjoint (T : E ≃ₗᵢ[ℝ] RGB) (L : E →L[ℝ] E) :
    (recolour T L).adjoint = recolour T L.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  rw [recolour_apply, recolour_apply]
  calc
    inner ℝ (T (L.adjoint (T.symm u))) v =
        inner ℝ (L.adjoint (T.symm u)) (T.symm v) := by
      simpa only [T.apply_symm_apply] using
        (T.inner_map_map (L.adjoint (T.symm u)) (T.symm v))
    _ = inner ℝ (T.symm u) (L (T.symm v)) :=
      ContinuousLinearMap.adjoint_inner_left L (T.symm v) (T.symm u)
    _ = _ := by
      simpa only [T.apply_symm_apply] using (T.inner_map_map (T.symm u) (L (T.symm v))).symm

theorem readConnection_skew (T : E ≃ₗᵢ[ℝ] RGB) (C : Connection E) (U : Set Plane)
    (hs : ∀ z ∈ U, ∀ v, (C z v).adjoint = -C z v) :
    ∀ z ∈ U, ∀ v, (readConnection T C z v).adjoint = -readConnection T C z v := by
  intro z hz v
  change (recolour T (C z v)).adjoint = -recolour T (C z v)
  rw [recolour_adjoint, hs z hz v, map_neg]

private theorem recolour_mul (T : E ≃ₗᵢ[ℝ] RGB) (L M : E →L[ℝ] E) :
    recolour T (L * M) = recolour T L * recolour T M := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.mul_apply, recolour_apply, T.symm_apply_apply]

theorem readConnection_curvature (T : E ≃ₗᵢ[ℝ] RGB) (C : Connection E) (z : Plane)
    (h : DifferentiableAt ℝ C z) (v w : Plane) :
    connectionField (readConnection T C) z v w = recolour T (connectionField C z v w) := by
  have hd0 : HasFDerivAt (fun _ : Plane => recolour T) (0 : Plane →L[ℝ] (E →L[ℝ] E) →L[ℝ] ColOp) z :=
    hasFDerivAt_const (recolour T) z
  have hd := (hd0.clm_comp h.hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.comp_zero, add_zero] at hd
  have hdApply (u s : Plane) :
      fderiv ℝ (readConnection T C) z u s = recolour T (fderiv ℝ C z u s) := by
    unfold readConnection
    rw [hd] <;> rfl
  unfold connectionField
  rw [hdApply v w, hdApply w v]
  change (recolour T (fderiv ℝ C z v w) - recolour T (fderiv ℝ C z w v)) +
    (recolour T (C z v) * recolour T (C z w) - recolour T (C z w) * recolour T (C z v)) = _
  simp only [map_add, map_sub, recolour_mul]

#print axioms recolour
#print axioms recolour_apply
#print axioms colourBasis
#print axioms colourMatrix_recolour
#print axioms readConnection
#print axioms readConnection_smooth
#print axioms readConnection_skew
#print axioms readConnection_curvature

end Knot036.Chart

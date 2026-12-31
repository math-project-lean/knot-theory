import KnotHolonomy.Dots.Development.ImmersedCobordism.Construction
import Mathlib.LinearAlgebra.Determinant

/-! # Actual Euclidean four-space coordinates for an ambient disk puncture -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- This is a linear coordinate splitting, not an identification of the Euclidean
four-norm with the default max product norm. Ambient balls will remain balls in E4. -/
abbrev splitFour : E4 ≃L[ℝ] E2 × E2 := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)

def sourcePlane : E2 →L[ℝ] E4 :=
  splitFour.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E2 E2)

@[simp] theorem splitFour_sourcePlane (u : E2) : splitFour (sourcePlane u) = (u, 0) :=
  splitFour.apply_symm_apply (u, 0)

theorem sourcePlane_coordinates (u : E2) :
    sourcePlane u = WithLp.toLp 2 ![u 0, u 1, 0, 0] := by
  apply splitFour.injective
  rw [splitFour_sourcePlane]
  ext i <;> fin_cases i <;> rfl

theorem sourcePlane_eq_complex (u : E2) :
    sourcePlane u = TauCeti.complexToEuclideanFour (Complex.orthonormalBasisOneI.repr.symm u) := by
  rw [sourcePlane_coordinates, TauCeti.complexToEuclideanFour_apply]
  ext i
  fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_symm_apply]

@[simp] theorem sourcePlane_norm (u : E2) : ‖sourcePlane u‖ = ‖u‖ := by
  rw [sourcePlane_eq_complex, TauCeti.complexToEuclideanFour.norm_map,
    Complex.orthonormalBasisOneI.repr.symm.norm_map]

@[simp] theorem sourcePlane_circlePoint (z : Circle) :
    sourcePlane (circlePoint z) = ambientKnot unknotRepresentative z := by
  rw [sourcePlane_eq_complex]
  change TauCeti.complexToEuclideanFour
    (Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr (z : ℂ))) = _
  rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply]
  rfl

/-- Swapping the last two coordinates fixes the source plane and reverses ambient orientation. -/
def normalSwap : E4 ≃L[ℝ] E4 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (2 : Fin 4) 3)).toContinuousLinearEquiv

@[simp] theorem normalSwap_sourcePlane (u : E2) : normalSwap (sourcePlane u) = sourcePlane u := by
  rw [sourcePlane_coordinates]
  ext i
  fin_cases i <;> rfl

theorem normalSwap_det : LinearMap.det normalSwap.toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis normalSwap.toLinearMap =
      (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id (Equiv.swap (2 : Fin 4) 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hm, Matrix.det_permute']
  norm_num [Equiv.Perm.sign_swap']

/-- Any derivative completion can be made positive without changing the source-plane map. -/
theorem exists_positive_completion (L : E2 →L[ℝ] E4) (hi : Injective L) :
    ∃ T : E4 ≃L[ℝ] E4, (∀ u, T (sourcePlane u) = L u) ∧
      0 < LinearMap.det T.toLinearMap := by
  obtain ⟨Q, hQ⟩ := L.range.exists_isCompl
  have hdim : Module.finrank ℝ Q = 2 := by
    have he := Submodule.finrank_add_eq_of_isCompl hQ
    rw [LinearMap.finrank_range_of_inj hi] at he
    norm_num at he ⊢
    omega
  let eQ : E2 ≃L[ℝ] Q :=
    (LinearEquiv.ofFinrankEq E2 Q (by simpa using hdim.symm)).toContinuousLinearEquiv
  let U : (E2 × Q) ≃L[ℝ] E4 :=
    (((LinearEquiv.ofInjective L.toLinearMap hi).prodCongr (LinearEquiv.refl ℝ Q)).trans
      (L.range.prodEquivOfIsCompl Q hQ)).toContinuousLinearEquiv
  let T : E4 ≃L[ℝ] E4 := splitFour.trans
    (((ContinuousLinearEquiv.refl ℝ E2).prodCongr eQ).trans U)
  have hT : ∀ u, T (sourcePlane u) = L u := by
    intro u
    change U ((splitFour (sourcePlane u)).1, eQ (splitFour (sourcePlane u)).2) = L u
    rw [splitFour_sourcePlane]
    change L u + ((eQ 0 : Q) : E4) = L u
    simp
  have hne : LinearMap.det T.toLinearMap ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨normalSwap.trans T, fun u => by simp [hT], ?_⟩
    change 0 < LinearMap.det (T.toLinearMap.comp normalSwap.toLinearMap)
    rw [LinearMap.det_comp, normalSwap_det]
    linarith
  · exact ⟨T, hT, hpos⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism

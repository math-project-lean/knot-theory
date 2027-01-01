import StereoSlope036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
namespace Knot036.Membrane
open KnotHolonomy.Dots.SharedGeometry

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def complexPair (i j : Fin 4) : E4 →L[ℝ] ℂ :=
  (EuclideanSpace.proj i).smulRight (1 : ℂ) +
    (EuclideanSpace.proj j).smulRight Complex.I

private theorem complexPair_apply (i j : Fin 4) (v : E4) : complexPair i j v = ⟨v i, v j⟩ := by
  apply Complex.ext <;>
    simp [complexPair, ContinuousLinearMap.smulRight_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]

def leftC : E4 →L[ℝ] ℂ := complexPair 0 1

def rightC : E4 →L[ℝ] ℂ := complexPair 2 3

def stereoPair (b c : Bool) (ε δ : ℝ) (v : E4) : E4 :=
  !₂[(stereoValue b ε (leftC v)) 0, (stereoValue b ε (leftC v)) 1,
    (stereoValue c δ (rightC v)) 0, (stereoValue c δ (rightC v)) 1]

private def packPair : E₂ × E₂ →L[ℝ] E4 :=
  ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ E₂ E₂)).smulRight
      (EuclideanSpace.single 0 1) +
    ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ E₂ E₂)).smulRight
      (EuclideanSpace.single 1 1) +
    ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ E₂ E₂)).smulRight
      (EuclideanSpace.single 2 1) +
    ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.snd ℝ E₂ E₂)).smulRight
      (EuclideanSpace.single 3 1)

private theorem packPair_apply (u v : E₂) : packPair (u, v) = !₂[u 0, u 1, v 0, v 1] := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;>
    norm_num [packPair, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]

private def orderedSlope (b c : Bool) (ε δ : ℝ) : E4 →L[ℝ] E4 :=
  packPair.comp (((stereoSlope b ε).comp leftC).prod ((stereoSlope c δ).comp rightC))

private theorem orderedSlope_apply (b c : Bool) (ε δ : ℝ) (v : E4) :
    orderedSlope b c ε δ v =
      !₂[-2 * ε * reflSign b * v 1, 2 * ε * v 0, -2 * δ * reflSign c * v 3, 2 * δ * v 2] := by
  simp [orderedSlope, packPair_apply, stereoSlope_apply, leftC, rightC, complexPair_apply]

private theorem stereoPair_hasFDeriv (b c : Bool) (ε δ : ℝ) :
    HasFDerivAt (stereoPair b c ε δ) (orderedSlope b c ε δ) (0 : E4) := by
  have hCompose (b : Bool) (ε : ℝ) (T : E4 →L[ℝ] ℂ) :
      HasFDerivAt (stereoValue b ε ∘ T) ((stereoSlope b ε).comp T) (0 : E4) := by
    have h : HasFDerivAt (stereoValue b ε) (stereoSlope b ε) (T 0) := by
      simpa only [map_zero] using! stereoValue_deriv b ε
    exact h.comp (0 : E4) T.hasFDerivAt
  have h := packPair.hasFDerivAt.comp (0 : E4)
    ((hCompose b ε leftC).prodMk (hCompose c δ rightC))
  simpa only [Function.comp_def, packPair_apply, stereoPair, orderedSlope] using! h

private theorem orderedSlope_det (b c : Bool) (ε δ : ℝ) :
    LinearMap.det (orderedSlope b c ε δ).toLinearMap =
      16 * ε ^ 2 * δ ^ 2 * reflSign b * reflSign c := by
  let D := orderedSlope b c ε δ
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let base := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix base base D.toLinearMap
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2 * ε * reflSign b; 2 * ε, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2 * δ * reflSign c; 2 * δ, 0]
  have hEntry (i j : Fin 4) : M i j = D (EuclideanSpace.single j 1) i := by
    simp only [M, base, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    change D ((EuclideanSpace.basisFun (Fin 4) ℝ) j) i = _
    rw [EuclideanSpace.basisFun_apply]
  have hBlocks : M.submatrix e e = Matrix.fromBlocks A 0 0 B := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;>
      simp only [Matrix.submatrix_apply, hEntry, e, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [D, orderedSlope_apply, EuclideanSpace.single_apply, A, B, Fin.castAdd, Fin.natAdd] <;>
      norm_num [show (@finSumFinEquiv 2 2 (Sum.inl 0)) = 0 from rfl,
        show (@finSumFinEquiv 2 2 (Sum.inl 1)) = 1 from rfl,
        show (@finSumFinEquiv 2 2 (Sum.inr 0)) = 2 from rfl,
        show (@finSumFinEquiv 2 2 (Sum.inr 1)) = 3 from rfl]
  calc
    LinearMap.det D.toLinearMap = M.det := (LinearMap.det_toMatrix base D.toLinearMap).symm
    _ = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    _ = A.det * B.det := by
      rw [hBlocks]
      exact Matrix.det_fromBlocks_zero₂₁ A 0 B
    _ = _ := by
      simp only [A, B, Matrix.det_fin_two_of]
      ring

theorem stereoPair_deriv (b c : Bool) (ε δ : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    ∃ L : E4 ≃L[ℝ] E4, HasFDerivAt (stereoPair b c ε δ) L.toContinuousLinearMap 0 ∧
      (SignType.sign (LinearMap.det L.toLinearEquiv.toLinearMap) : ℤ) =
        (if b = c then 1 else -1) := by
  let D := orderedSlope b c ε δ
  have hDet : LinearMap.det D.toLinearMap = (if b = c then 16 else -16) := by
    change LinearMap.det (orderedSlope b c ε δ).toLinearMap = _
    rw [orderedSlope_det]
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      cases b <;> cases c <;> norm_num [reflSign]
  have hKer : D.toLinearMap.ker = ⊥ := by
    by_contra h
    have hzero := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h
    rw [hDet] at hzero
    split at hzero <;> norm_num at hzero
  have hSurj : Function.Surjective D.toLinearMap :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp (LinearMap.ker_eq_bot.mp hKer)
  let L : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.ofBijective D hKer (LinearMap.range_eq_top.mpr hSurj)
  refine ⟨L, stereoPair_hasFDeriv b c ε δ, ?_⟩
  change (SignType.sign (LinearMap.det D.toLinearMap) : ℤ) = _
  by_cases hEq : b = c
  · simp [hDet, hEq, sign_eq_one_iff.mpr (by norm_num : (0 : ℝ) < 16)]
  · simp [hDet, hEq, sign_eq_neg_one_iff.mpr (by norm_num : (-16 : ℝ) < 0)]

#print axioms leftC
#print axioms rightC
#print axioms stereoPair
#print axioms stereoPair_deriv
end Knot036.Membrane
end

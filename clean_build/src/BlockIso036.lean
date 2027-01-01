import AxisBlocks036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open scoped BigOperators RealInnerProductSpace

namespace Knot036.Chart

open private planeFirst_apply from AxialDet036

private theorem inner_axisBase_read (w : Plane) (v : Axis2) :
    inner ℝ w (axisBase v) = inner ℝ (planeFirst w) v := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add (a := 2) (b := 2)]
  simp only [axisBase, join2_left, join2_right, planeFirst_apply, PiLp.zero_apply,
    inner_zero_right, Finset.sum_const_zero, add_zero]

private theorem inner_axis_two (u v : Axis2) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

private theorem axis_iso_det (D : Axis2 →L[ℝ] Axis2) (hn : ∀ v, ‖D v‖ = ‖v‖) :
    D.det * D.det = 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let u := D (e 0)
  let v := D (e 1)
  have hIn := (LinearMap.norm_map_iff_inner_map_map D.toLinearMap).mp hn
  have hGram (i j : Fin 2) : inner ℝ (D (e i)) (D (e j)) = if i = j then 1 else 0 :=
    (hIn (e i) (e j)).trans ((orthonormal_iff_ite.mp e.orthonormal) i j)
  have hU : u 0 * u 0 + u 1 * u 1 = 1 := by
    simpa only [u, inner_axis_two, if_true] using hGram 0 0
  have hV : v 0 * v 0 + v 1 * v 1 = 1 := by
    simpa only [v, inner_axis_two, if_true] using hGram 1 1
  have hUV : u 0 * v 0 + u 1 * v 1 = 0 := by
    simpa only [u, v, inner_axis_two, if_neg (by decide : (0 : Fin 2) ≠ 1)] using hGram 0 1
  let A := LinearMap.toMatrix e.toBasis e.toBasis D.toLinearMap
  have hEntry (i j : Fin 2) : A i j = D (e j) i := by
    change LinearMap.toMatrix e.toBasis e.toBasis D.toLinearMap i j = _
    rw [LinearMap.toMatrix_apply]
    simp only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] <;> rfl
  have hDet : D.det = u 0 * v 1 - u 1 * v 0 := by
    calc
      _ = A.det := (LinearMap.det_toMatrix e.toBasis D.toLinearMap).symm
      _ = _ := by rw [Matrix.det_fin_two, hEntry, hEntry, hEntry, hEntry] <;> dsimp only [u, v] <;> ring
  calc
    _ = (u 0 * v 1 - u 1 * v 0) * (u 0 * v 1 - u 1 * v 0) := by rw [hDet]
    _ = (u 0 * u 0 + u 1 * u 1) * (v 0 * v 0 + v 1 * v 1) -
      (u 0 * v 0 + u 1 * v 1) ^ 2 := by ring
    _ = _ := by rw [hU, hV, hUV] <;> norm_num

theorem blocks_iso (M : TangentMat) (hm : ∀ v w, inner ℝ (M v) (M w) = inner ℝ v w)
    (ht : ∀ v, M (axisBase v) = axisBase (firstBlock M v)) :
    (∀ v, M (axisNorm v) = axisNorm (lastBlock M v)) ∧
    (∀ v, ‖firstBlock M v‖ = ‖v‖) ∧ (∀ v, ‖lastBlock M v‖ = ‖v‖) ∧
    (firstBlock M).det * (firstBlock M).det = 1 ∧
    (lastBlock M).det * (lastBlock M).det = 1 := by
  have hMnorm := (LinearMap.norm_map_iff_inner_map_map M.toLinearMap).mpr hm
  have hFirst (v : Axis2) : ‖firstBlock M v‖ = ‖v‖ := by
    calc
      _ = ‖axisBase (firstBlock M v)‖ := (axisBase_norm _).symm
      _ = ‖M (axisBase v)‖ := congrArg norm (ht v).symm
      _ = ‖axisBase v‖ := hMnorm (axisBase v)
      _ = _ := axisBase_norm v
  let J : Axis2 →ₗᵢ[ℝ] Axis2 := ⟨(firstBlock M).toLinearMap, hFirst⟩
  have hSurj : Function.Surjective (firstBlock M) :=
    (LinearMap.injective_iff_surjective (f := (firstBlock M).toLinearMap)).mp J.injective
  have hOrth (v : Axis2) : planeFirst (M (axisNorm v)) = 0 := by
    obtain ⟨u, hu⟩ := hSurj (planeFirst (M (axisNorm v)))
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      _ = inner ℝ (M (axisNorm v)) (axisBase (firstBlock M u)) := by rw [inner_axisBase_read, hu]
      _ = inner ℝ (M (axisNorm v)) (M (axisBase u)) := by rw [ht u]
      _ = inner ℝ (axisNorm v) (axisBase u) := hm _ _
      _ = 0 := by rw [inner_axisBase_read, planeFirst_norm, inner_zero_left]
  have hNorm (v : Axis2) : M (axisNorm v) = axisNorm (lastBlock M v) := by
    have hz : axisBase (0 : Axis2) = 0 := map_zero inclAxis
    have h := (lastFirst_sum (M (axisNorm v))).symm
    rw [hOrth v, hz, zero_add] at h
    exact h
  have hLast (v : Axis2) : ‖lastBlock M v‖ = ‖v‖ := by
    calc
      _ = ‖axisNorm (lastBlock M v)‖ := (axisNorm_norm _).symm
      _ = ‖M (axisNorm v)‖ := congrArg norm (hNorm v).symm
      _ = ‖axisNorm v‖ := hMnorm (axisNorm v)
      _ = _ := axisNorm_norm v
  exact ⟨hNorm, hFirst, hLast, axis_iso_det (firstBlock M) hFirst, axis_iso_det (lastBlock M) hLast⟩

#print axioms blocks_iso

end Knot036.Chart

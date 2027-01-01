import TangentArea036

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open private rotation_units rotation_mixed_scalars from InvariantNormal036
open private tangent_components from TangentArea036

private def skewAxisBlocks (p q : ℝ) : Spin :=
  !![0, p, 0, 0; -p, 0, 0, 0; 0, 0, 0, q; 0, 0, -q, 0]

private theorem rotation_fixed_normal_zero (D : TangentMat) (c s : ℝ)
    (hD : planeMatrix D = rot c s) (hc : c < 1) (v : Plane) (hv : D v = v) :
    v 2 = 0 ∧ v 3 = 0 := by
  obtain ⟨_, _, h₂, h₃⟩ := rot_action D c s hD v
  rw [hv] at h₂ h₃
  apply rotation_mixed_scalars c (-s) _ _ hc
  · simpa only [sub_eq_add_neg, neg_mul] using h₂.symm
  · simpa only [neg_neg] using h₃.symm

private theorem commuting_skew_blocks (D M : TangentMat) (c s : ℝ)
    (hD : planeMatrix D = rot c s) (hc : c < 1) (hM : M.adjoint = -M)
    (hm : D * M = M * D) :
    planeMatrix M = skewAxisBlocks (planeMatrix M 0 1) (planeMatrix M 2 3) := by
  let A := planeMatrix M
  have hTranspose : Aᵀ = -A := by
    change (planeMatrix M)ᵀ = -planeMatrix M
    rw [← planeMatrix_adjoint, hM, planeMatrix_neg]
  have hSkew (i j : Fin 4) : A j i = -A i j :=
    congrArg (fun K : Spin => K i j) hTranspose
  have hDiag (i : Fin 4) : A i i = 0 := by linarith only [hSkew i i]
  have hLower (j : Fin 4) (hj : D (unit j) = unit j) : A 2 j = 0 ∧ A 3 j = 0 := by
    have hcomm : D (M (unit j)) = M (D (unit j)) :=
      congrArg (fun L : TangentMat => L (unit j)) hm
    have hfix : D (M (unit j)) = M (unit j) := hcomm.trans (congrArg (fun v : Plane => M v) hj)
    exact rotation_fixed_normal_zero D c s hD hc (M (unit j)) hfix
  obtain ⟨hd₀, hd₁, _, _⟩ := rotation_units D c s hD
  obtain ⟨ha₂₀, ha₃₀⟩ := hLower 0 hd₀
  obtain ⟨ha₂₁, ha₃₁⟩ := hLower 1 hd₁
  have ha₀₂ : A 0 2 = 0 := by rw [hSkew 2 0, ha₂₀, neg_zero]
  have ha₀₃ : A 0 3 = 0 := by rw [hSkew 3 0, ha₃₀, neg_zero]
  have ha₁₂ : A 1 2 = 0 := by rw [hSkew 2 1, ha₂₁, neg_zero]
  have ha₁₃ : A 1 3 = 0 := by rw [hSkew 3 1, ha₃₁, neg_zero]
  have ha₁₀ := hSkew 0 1
  have ha₃₂ := hSkew 2 3
  change A = skewAxisBlocks (A 0 1) (A 2 3)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [skewAxisBlocks, hDiag, ha₂₀, ha₃₀, ha₂₁, ha₃₁, ha₀₂, ha₀₃, ha₁₂, ha₁₃, ha₁₀, ha₃₂]

private theorem skew_axis_commute (p q u v : ℝ) :
    skewAxisBlocks p q * skewAxisBlocks u v = skewAxisBlocks u v * skewAxisBlocks p q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [skewAxisBlocks, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem stationary_skew_commutes (D M N : Plane →L[ℝ] Plane) (c s : ℝ)
    (hD : planeMatrix D = rot c s) (hu : c ^ 2 + s ^ 2 = 1) (hc : c < 1)
    (hM : M.adjoint = -M) (hN : N.adjoint = -N) (hm : D * M = M * D) (hn : D * N = N * D) :
    M * N = N * M := by
  apply planeMatrix_injective
  rw [planeMatrix_mul, planeMatrix_mul]
  have h₁ := commuting_skew_blocks D M c s hD hc hM hm
  have h₂ := commuting_skew_blocks D N c s hD hc hN hn
  calc
    planeMatrix M * planeMatrix N = _ := congrArg₂ (· * ·) h₁ h₂
    _ = _ := skew_axis_commute _ _ _ _
    _ = _ := (congrArg₂ (· * ·) h₂ h₁).symm

private theorem plane_op_mul_smul (r : ℝ) (L M : TangentMat) :
    L * (r • M) = r • (L * M) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul]

private theorem plane_op_smul_mul (r : ℝ) (L M : TangentMat) :
    (r • L) * M = r • (L * M) := rfl

theorem frame_field_area (B : Connection Plane) (R : Frame4) (a : ℝ) (h : axisFrame R a) (z : Plane) :
    connectionField B z (R (unit 0)) (R (unit 1)) =
      axisDet R • connectionField B z (unit 0) (unit 1) := by
  let F := connectionField B z
  have hSwap (v w : Plane) : F w v = -F v w := by
    dsimp only [F, connectionField]
    abel
  have hDiag (v : Plane) : F v v = 0 := by
    simp only [F, connectionField, sub_self, add_zero]
  have hAddR (v w w' : Plane) : F v (w + w') = F v w + F v w' := by
    simp only [F, connectionField, map_add, ContinuousLinearMap.add_apply, mul_add, add_mul]
    abel
  have hSmulR (r : ℝ) (v w : Plane) : F v (r • w) = r • F v w := by
    simp only [F, connectionField, map_smul, ContinuousLinearMap.smul_apply, plane_op_mul_smul,
      plane_op_smul_mul, smul_sub, smul_add]
  have hAddL (v v' w : Plane) : F (v + v') w = F v w + F v' w := by
    calc
      _ = -F w (v + v') := hSwap w (v + v')
      _ = _ := by rw [hAddR, neg_add, ← hSwap w v, ← hSwap w v']
  have hSmulL (r : ℝ) (v w : Plane) : F (r • v) w = r • F v w := by
    calc
      _ = -F w (r • v) := hSwap w (r • v)
      _ = _ := by rw [hSmulR, ← smul_neg, ← hSwap w v]
  obtain ⟨_, _, _, hv₂, hv₃, hw₂, hw₃⟩ := h
  let v := R (unit 0)
  let w := R (unit 1)
  change F v w = (v 0 * w 1 - v 1 * w 0) • F (unit 0) (unit 1)
  calc
    _ = F (v 0 • unit 0 + v 1 • unit 1) (w 0 • unit 0 + w 1 • unit 1) :=
      congrArg₂ F (tangent_components v hv₂ hv₃) (tangent_components w hw₂ hw₃)
    _ = _ := by
      rw [sub_smul, sub_eq_add_neg]
      simp only [hAddL, hAddR, hSmulL, hSmulR, hDiag, hSwap (unit 0) (unit 1),
        smul_smul, smul_zero, zero_add, add_zero, smul_neg]

#print axioms stationary_skew_commutes
#print axioms frame_field_area

end Knot036.Chart

end


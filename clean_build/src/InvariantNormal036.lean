import AxisRotation036

noncomputable section

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem rotation_by_coords (δ : TangentMat) (c s : ℝ) (hr : planeMatrix δ = rot c s)
    (v w : Plane) (h₀ : w 0 = v 0) (h₁ : w 1 = v 1)
    (h₂ : w 2 = c * v 2 - s * v 3) (h₃ : w 3 = s * v 2 + c * v 3) :
    δ v = w := by
  obtain ⟨r₀, r₁, r₂, r₃⟩ := rot_action δ c s hr v
  apply PiLp.ext
  intro i
  fin_cases i
  · exact r₀.trans h₀.symm
  · exact r₁.trans h₁.symm
  · exact r₂.trans h₂.symm
  · exact r₃.trans h₃.symm

private theorem rotation_units (δ : TangentMat) (c s : ℝ) (hr : planeMatrix δ = rot c s) :
    δ (unit 0) = unit 0 ∧ δ (unit 1) = unit 1 ∧
      δ (unit 2) = c • unit 2 + s • unit 3 ∧
      δ (unit 3) = (-s) • unit 2 + c • unit 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply rotation_by_coords δ c s hr <;>
    norm_num [unit, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem rotation_mixed_scalars (c s u v : ℝ) (hc : c < 1)
    (h₁ : c * u + s * v = u) (h₂ : -s * u + c * v = v) : u = 0 ∧ v = 0 := by
  have h : (1 - c) * (u ^ 2 + v ^ 2) = 0 := by
    linear_combination -u * h₁ - v * h₂
  have hSum : u ^ 2 + v ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left (sub_pos.mpr hc).ne'
  constructor
  · by_contra hu
    exact (pow_ne_zero 2 hu) (by linarith only [hSum, sq_nonneg v, sq_nonneg u])
  · by_contra hv
    exact (pow_ne_zero 2 hv) (by linarith only [hSum, sq_nonneg u, sq_nonneg v])

theorem invariant_normal (g : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v) (δ : TangentMat) (c s : ℝ)
    (hr : planeMatrix δ = rot c s) (hu : c ^ 2 + s ^ 2 = 1) (hc : c < 1) (hs : s ≠ 0)
    (hg : ∀ v w, g (δ v) (δ w) = g v w) :
    g (unit 0) (unit 2) = 0 ∧ g (unit 0) (unit 3) = 0 ∧
      g (unit 1) (unit 2) = 0 ∧ g (unit 1) (unit 3) = 0 ∧
      g (unit 2) (unit 3) = 0 ∧ g (unit 2) (unit 2) = g (unit 3) (unit 3) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := rotation_units δ c s hr
  have hMixed (v : Plane) (hv : δ v = v) : g v (unit 2) = 0 ∧ g v (unit 3) = 0 := by
    have hFirst := hg v (unit 2)
    have hSecond := hg v (unit 3)
    rw [hv, h₂] at hFirst
    rw [hv, h₃] at hSecond
    apply rotation_mixed_scalars c s _ _ hc
    · simpa only [map_add, map_smul, smul_eq_mul] using hFirst
    · simpa only [map_add, map_smul, smul_eq_mul] using hSecond
  have hInv : δ (c • unit 2 - s • unit 3) = unit 2 := by
    rw [map_sub, map_smul, map_smul, h₂, h₃]
    calc
      _ = (c * c - s * (-s)) • unit 2 + (c * s - s * c) • unit 3 := by
        simp only [smul_add, smul_smul, sub_smul] <;> abel
      _ = _ := by
        have hd : c * c - s * (-s) = 1 := by linear_combination hu
        have ho : c * s - s * c = 0 := by ring
        rw [hd, ho, one_smul, zero_smul, add_zero]
  have hOff :
      c * g (unit 2) (unit 2) + s * g (unit 2) (unit 3) =
        c * g (unit 2) (unit 2) - s * g (unit 2) (unit 3) := by
    have he := hg (unit 2) (c • unit 2 - s • unit 3)
    rw [h₂, hInv] at he
    simpa only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hsym (unit 3) (unit 2)] using he
  have hDiag :
      (-s) * g (unit 2) (unit 2) + c * g (unit 3) (unit 2) =
        c * g (unit 3) (unit 2) - s * g (unit 3) (unit 3) := by
    have he := hg (unit 3) (c • unit 2 - s • unit 3)
    rw [h₃, hInv] at he
    simpa only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] using he
  have hB : s * g (unit 2) (unit 3) = 0 := by
    linear_combination (1 / 2 : ℝ) * hOff
  have hA : s * (g (unit 2) (unit 2) - g (unit 3) (unit 3)) = 0 := by
    linear_combination -hDiag
  obtain ⟨b₀, b₁⟩ := hMixed (unit 0) h₀
  obtain ⟨b₂, b₃⟩ := hMixed (unit 1) h₁
  exact ⟨b₀, b₁, b₂, b₃, (mul_eq_zero.mp hB).resolve_left hs,
    sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left hs)⟩

#print axioms invariant_normal

end Knot036.Chart

end


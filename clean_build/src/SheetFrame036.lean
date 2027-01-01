import MeridianMetric036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set Filter Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart

open Gaussian

theorem sheet_frame_commute (D : Plane →L[ℝ] Plane) (c s : ℝ) (hD : planeMatrix D = rot c s)
    (R : Frame4) (a : ℝ) (ha : axisFrame R a) :
    D * R.toContinuousLinearMap = R.toContinuousLinearMap * D := by
  obtain ⟨_, h₂, h₃, h₀₂, h₀₃, h₁₂, h₁₃⟩ := ha
  have hFix (w : Plane) (hw₂ : w 2 = 0) (hw₃ : w 3 = 0) : D w = w := by
    obtain ⟨hd₀, hd₁, hd₂, hd₃⟩ := rot_action D c s hD w
    apply PiLp.ext
    intro j
    fin_cases j
    · exact hd₀
    · exact hd₁
    · change D w 2 = w 2
      simpa only [hw₂, hw₃, mul_zero, sub_zero, add_zero] using hd₂
    · change D w 3 = w 3
      simpa only [hw₂, hw₃, mul_zero, add_zero] using hd₃
  have hNormal (w : Plane) (hw₀ : w 0 = 0) (hw₁ : w 1 = 0) :
      D w = (c * w 2 - s * w 3) • unit 2 + (s * w 2 + c * w 3) • unit 3 := by
    obtain ⟨hd₀, hd₁, hd₂, hd₃⟩ := rot_action D c s hD w
    apply PiLp.ext
    intro j
    fin_cases j
    · simpa [unit, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply, hw₀] using hd₀
    · simpa [unit, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply, hw₁] using hd₁
    · simpa [unit, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply] using hd₂
    · simpa [unit, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply] using hd₃
  have hd₂ : D (unit 2) = c • unit 2 + s • unit 3 := by
    simpa [unit, EuclideanSpace.single_apply] using
      hNormal (unit 2) (by simp [unit, EuclideanSpace.single_apply])
        (by simp [unit, EuclideanSpace.single_apply])
  have hd₃ : D (unit 3) = (-s) • unit 2 + c • unit 3 := by
    simpa [unit, EuclideanSpace.single_apply] using
      hNormal (unit 3) (by simp [unit, EuclideanSpace.single_apply])
        (by simp [unit, EuclideanSpace.single_apply])
  have hBasis (i : Fin 4) :
      (D * R.toContinuousLinearMap) (unit i) = (R.toContinuousLinearMap * D) (unit i) := by
    change D (R (unit i)) = R (D (unit i))
    fin_cases i
    · change D (R (unit 0)) = R (D (unit 0))
      rw [hFix (R (unit 0)) h₀₂ h₀₃, hFix (unit 0)
        (by simp [unit, EuclideanSpace.single_apply]) (by simp [unit, EuclideanSpace.single_apply])]
    · change D (R (unit 1)) = R (D (unit 1))
      rw [hFix (R (unit 1)) h₁₂ h₁₃, hFix (unit 1)
        (by simp [unit, EuclideanSpace.single_apply]) (by simp [unit, EuclideanSpace.single_apply])]
    · change D (R (unit 2)) = R (D (unit 2))
      simp only [hd₂, h₂, h₃, map_add, map_smul, smul_add, smul_smul] <;> module
    · change D (R (unit 3)) = R (D (unit 3))
      simp only [hd₃, h₂, h₃, map_add, map_smul, smul_add, smul_smul] <;> module
  apply ContinuousLinearMap.ext
  intro w
  have hSum : (∑ i : Fin 4, w i • unit i) = w := by
    simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
  rw [← hSum]
  simp only [map_sum, map_smul, hBasis]

theorem sheet_frame_parallel {U : Set Plane} {R : Plane → Frame4} (hU : IsOpen U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U)
    (ha : ∀ x : Axis2, axisBase x ∈ U → ∃ a, axisFrame (R (axisBase x)) a)
    (D : Plane →L[ℝ] Plane) (c s : ℝ) (hD : planeMatrix D = rot c s)
    (Γ : Connection Plane) (x : Axis2) (hx : axisBase x ∈ U) (v : Axis2)
    (hΓ : D * Γ (axisBase x) (axisBase v) = Γ (axisBase x) (axisBase v) * D) :
    D * frameConn Γ R (axisBase x) (axisBase v) =
      frameConn Γ R (axisBase x) (axisBase v) * D := by
  let y := axisBase x
  let w := axisBase v
  let T := frameMap R y
  let I := frameInv R y
  let Q := fderiv ℝ (frameMap R) y w
  let A := Γ y w
  obtain ⟨a, hAxisAt⟩ := ha x hx
  have hT : D * T = T * D := sheet_frame_commute D c s hD (R y) a hAxisAt
  have hTI : T * I = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    exact (R y).apply_symm_apply u
  have hIT : I * T = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    exact (R y).symm_apply_apply u
  have hI : D * I = I * D := by
    calc
      _ = (I * T) * (D * I) := by rw [hIT, one_mul]
      _ = I * ((T * D) * I) := by simp only [mul_assoc]
      _ = I * ((D * T) * I) := by rw [hT]
      _ = _ := by simp only [mul_assoc, hTI, mul_one]
  let γ : ℝ → Plane := ray036 y w
  have hγ₀ : γ 0 = y := by simp [γ, ray036]
  have hγ : HasDerivAt γ w 0 := ray036_deriv y w 0
  have hLim : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 y) := by
    simpa only [hγ₀] using hγ.continuousAt.tendsto
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U := hLim.eventually (hU.eventually_mem hx)
  have hAxis (t : ℝ) : γ t = axisBase (x + t • v) := by
    change axisBase x + t • axisBase v = axisBase (x + t • v)
    apply PiLp.ext
    intro j
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ j
    · intro i
      simp only [axisBase, PiLp.add_apply, PiLp.smul_apply, join2_left]
    · intro i
      simp only [axisBase, PiLp.add_apply, PiLp.smul_apply, join2_right,
        PiLp.zero_apply, smul_zero, add_zero]
  have hRd : DifferentiableAt ℝ (frameMap R) y :=
    (hR.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hAlong : HasDerivAt (fun t => frameMap R (γ t)) Q 0 :=
    hRd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  let left : TangentMat →L[ℝ] TangentMat := ContinuousLinearMap.compL ℝ Plane Plane Plane D
  let right : TangentMat →L[ℝ] TangentMat := (ContinuousLinearMap.compL ℝ Plane Plane Plane).flip D
  have hSame : (fun t => left (frameMap R (γ t))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => right (frameMap R (γ t))) := by
    filter_upwards [hNear] with t ht
    have ht' : axisBase (x + t • v) ∈ U := hAxis t ▸ ht
    obtain ⟨α, hα⟩ := ha (x + t • v) ht'
    change D * frameMap R (γ t) = frameMap R (γ t) * D
    rw [hAxis t]
    exact sheet_frame_commute D c s hD (R (axisBase (x + t • v))) α hα
  have hQ : D * Q = Q * D :=
    (left.hasFDerivAt.comp_hasDerivAt 0 hAlong).deriv.symm.trans
      (hSame.deriv_eq.trans (right.hasFDerivAt.comp_hasDerivAt 0 hAlong).deriv)
  have hA : D * A = A * D := hΓ
  have hSum : D * (Q + A * T) = (Q + A * T) * D := by
    calc
      _ = D * Q + (D * A) * T := by rw [mul_add, mul_assoc]
      _ = Q * D + (A * D) * T := by rw [hQ, hA]
      _ = _ := by rw [mul_assoc A D T, hT, ← mul_assoc A T D, add_mul]
  change D * frameConn Γ R y w = frameConn Γ R y w * D
  rw [frameConn_apply]
  change D * (I * (Q + A * T)) = (I * (Q + A * T)) * D
  rw [← mul_assoc D I, hI, mul_assoc I D, hSum, ← mul_assoc]

#print axioms sheet_frame_commute
#print axioms sheet_frame_parallel

end Knot036.Chart

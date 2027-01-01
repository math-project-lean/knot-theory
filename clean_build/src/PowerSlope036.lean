import AxisBlocks036

noncomputable section

open Set Filter Topology

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

theorem powered_slope (m : ℕ) (hm : 0 < m) (pow : Axis2 → Axis2) (hp : Continuous pow)
    (hs : ∀ (r : ℝ) z, pow (r • z) = r ^ m • pow z)
    (f g : ℝ → Axis2) (a b : Axis2) (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), pow (f t) = g (t ^ m)) : pow a = b := by
  let N : Filter ℝ := 𝓝[≠] (0 : ℝ)
  haveI : N.NeBot := by
    dsimp only [N]
    infer_instance
  have hNear : N ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have hNe : ∀ᶠ t in N, t ≠ 0 := self_mem_nhdsWithin
  have hTime : Tendsto (fun t : ℝ => t ^ m) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ m)) :=
    tendsto_id.pow m
  have hTime₀ : Tendsto (fun t : ℝ => t ^ m) N (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow hm.ne'] using hTime.mono_left hNear
  have hPow : Tendsto (fun t : ℝ => t ^ m) N N :=
    tendsto_nhdsWithin_iff.mpr ⟨hTime₀, hNe.mono (fun t ht => pow_ne_zero m ht)⟩
  have hF : Tendsto (fun t : ℝ => t⁻¹ • f t) N (𝓝 a) := by
    exact hf.tendsto_slope.congr' (Eventually.of_forall fun t => by rw [slope_def_module, hf₀, sub_zero, sub_zero])
  have hG : Tendsto (fun t : ℝ => t⁻¹ • g t) N (𝓝 b) := by
    exact hg.tendsto_slope.congr' (Eventually.of_forall fun t => by rw [slope_def_module, hg₀, sub_zero, sub_zero])
  have hpAt : ContinuousAt pow a := hp.continuousAt
  have hLeft : Tendsto (fun t : ℝ => pow (t⁻¹ • f t)) N (𝓝 (pow a)) :=
    hpAt.tendsto.comp hF
  have hRight : Tendsto (fun t : ℝ => (t ^ m)⁻¹ • g (t ^ m)) N (𝓝 b) :=
    hG.comp hPow
  have hEq : (fun t : ℝ => pow (t⁻¹ • f t)) =ᶠ[N] (fun t => (t ^ m)⁻¹ • g (t ^ m)) :=
    (he.filter_mono hNear).mono (fun t ht => by
      change pow (t⁻¹ • f t) = (t ^ m)⁻¹ • g (t ^ m)
      rw [hs, ht, inv_pow])
  exact tendsto_nhds_unique (hLeft.congr' hEq) hRight

private theorem normal_line_deriv (φ : Plane → Plane) (y n : Plane)
    (hφ : DifferentiableAt ℝ φ y) :
    HasDerivAt (fun t : ℝ => planeLast (φ (y + t • n)))
      (planeLast (fderiv ℝ φ y n)) 0 := by
  let line (t : ℝ) : Plane := y + t • n
  have hLine : HasDerivAt line n 0 := by
    simpa only [line, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const n).const_add y
  have h₀ : y = line 0 := by simp only [line, zero_smul, add_zero]
  have hφLine : HasDerivAt (fun t => φ (line t)) (fderiv ℝ φ y n) 0 :=
    hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine h₀
  exact planeLast.hasFDerivAt.comp_hasDerivAt 0 hφLine

theorem lifted_power (m : ℕ) (hm : 0 < m) (pow : Axis2 → Axis2) (hp : Continuous pow)
    (hs : ∀ (r : ℝ) z, pow (r • z) = r ^ m • pow z) (φ ψ : Plane → Plane) (u z : Axis2)
    (hφ : DifferentiableAt ℝ φ (axisBase u)) (hψ : DifferentiableAt ℝ ψ (axisBase u))
    (h₁ : planeLast (φ (axisBase u)) = 0) (h₂ : planeLast (ψ (axisBase u)) = 0)
    (he : ∀ᶠ t : ℝ in 𝓝 0, pow (planeLast (φ (axisBase u + t • axisNorm z))) =
      planeLast (ψ (axisBase u + t ^ m • axisNorm (pow z)))) :
    pow (planeLast (fderiv ℝ φ (axisBase u) (axisNorm z))) =
      planeLast (fderiv ℝ ψ (axisBase u) (axisNorm (pow z))) := by
  refine powered_slope m hm pow hp hs
    (fun t => planeLast (φ (axisBase u + t • axisNorm z)))
    (fun t => planeLast (ψ (axisBase u + t • axisNorm (pow z)))) _ _
    (normal_line_deriv φ (axisBase u) (axisNorm z) hφ)
    (normal_line_deriv ψ (axisBase u) (axisNorm (pow z)) hψ) ?_ ?_ he
  · simpa only [zero_smul, add_zero] using h₁
  · simpa only [zero_smul, add_zero] using h₂

#print axioms powered_slope
#print axioms lifted_power

end Knot036.Chart
end

import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupFiberRadialIntegral

/-! # Genuine normalization of the actual fiber-map pullback integrals -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem blowupFiberPlanarDerivative_integrable (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    Integrable (fun u : ℂ => deriv (blowupRadialCutoff b) (D * Complex.normSq u)) := by
  have h := (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun r : ℝ => deriv (blowupRadialCutoff b) (D * r ^ 2))).mpr
      (by simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] using
        blowupFiberRadialDerivative_integrable b D hb hD)
  simpa only [Complex.sq_norm] using h

theorem blowupFiberPlanarDerivative_integral (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    (∫ u : ℂ, deriv (blowupRadialCutoff b) (D * Complex.normSq u)) = Real.pi / D := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => deriv (blowupRadialCutoff b) (D * r ^ 2))
  simp only [Complex.sq_norm, Complex.finrank_real_complex, Nat.reduceSub, pow_one,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at h
  rw [blowupComplex_unitBall_volume, blowupFiberRadialDerivative_integral b D hb hD] at h
  rw [h]
  field_simp [hD.ne']

theorem blowupFiberDensity_integrable (b : ℝ) (hb : 0 < b) (z : ℂ) : Integrable (blowupFiberDensity b z) := by
  have he : blowupFiberDensity b z = fun u => ((1 + Complex.normSq z) / Real.pi) *
      deriv (blowupRadialCutoff b) ((1 + Complex.normSq z) * Complex.normSq u) := by
    funext u
    unfold blowupFiberDensity
    ring
  rw [he]
  exact (blowupFiberPlanarDerivative_integrable b _ hb (sphere_chart_denominator_pos z)).const_mul _

theorem blowupFiberDensity_integral (b : ℝ) (hb : 0 < b) (z : ℂ) : (∫ u : ℂ, blowupFiberDensity b z u) = 1 := by
  have he : blowupFiberDensity b z = fun u => ((1 + Complex.normSq z) / Real.pi) *
      deriv (blowupRadialCutoff b) ((1 + Complex.normSq z) * Complex.normSq u) := by
    funext u
    unfold blowupFiberDensity
    ring
  rw [he, integral_const_mul, blowupFiberPlanarDerivative_integral b _ hb (sphere_chart_denominator_pos z)]
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos z).ne']

/-- The integrand is the actual two-covector pullback evaluated on the oriented complex frame. -/
theorem localBlowupCompactTwoForm_fiber_integral (b : ℝ) (hb : 0 < b) (chart : Bool) (z : ℂ) :
    (Integrable (fun u : ℂ => localBlowupTwoFormCurvePullback (localBlowupCompactTwoForm b)
      (blowupFiberParameter chart z) u ![1,Complex.I])) ∧
      (∫ u : ℂ, localBlowupTwoFormCurvePullback (localBlowupCompactTwoForm b)
        (blowupFiberParameter chart z) u ![1,Complex.I]) = 1 := by
  have he : (fun u : ℂ => localBlowupTwoFormCurvePullback (localBlowupCompactTwoForm b)
      (blowupFiberParameter chart z) u ![1,Complex.I]) = blowupFiberDensity b z :=
    funext (localBlowupCompactTwoForm_fiber_frame b hb chart z)
  rw [he]
  exact ⟨blowupFiberDensity_integrable b hb z,blowupFiberDensity_integral b hb z⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism

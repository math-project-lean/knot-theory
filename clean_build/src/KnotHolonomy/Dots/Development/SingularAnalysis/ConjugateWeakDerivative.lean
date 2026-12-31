import KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexReality

/-!
# Distributional conjugation for a proved antilinear coefficient map

This reusable theorem accepts an actual bounded real-linear map and its exact
complex-antilinearity equation. It proves derivative commutation from test integrals;
no Sobolev or differential statement is supplied as a structure field.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.SingularAnalysis.ConjugateWeakDerivative

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Conjugation acts on the test as well as on the field. -/
theorem distribution_apply (J : F →L[ℝ] F) (hJ : ∀ c : ℂ, ∀ z : F, J (c • z) = star c • J z)
    (u : Lp F 2 (volume : Measure E)) (φ : 𝓢(E, ℂ)) :
    (J.compLp u : 𝓢'(E, F)) φ =
      J ((u : 𝓢'(E, F)) (SU2ComplexCoefficient.conjugateTest φ)) := by
  have hi : Integrable (fun x : E => SU2ComplexCoefficient.conjugateTest φ x • u x) volume :=
    memLp_one_iff_integrable.mp
      (((SU2ComplexCoefficient.conjugateTest φ).memLp 2 volume).smul (Lp.memLp u))
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← J.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [J.coeFn_compLp u] with x hx
  rw [hx, SU2ComplexCoefficient.conjugateTest_apply, hJ, star_star]

/-- Actual weak differentiation commutes with the given antilinear map. -/
theorem weakDerivative (J : F →L[ℝ] F) (hJ : ∀ c : ℂ, ∀ z : F, J (c • z) = star c • J z)
    (m : E) (u v : Lp F 2 (volume : Measure E))
    (h : (v : 𝓢'(E, F)) = ∂_{m} (u : 𝓢'(E, F))) :
    (J.compLp v : 𝓢'(E, F)) = ∂_{m} (J.compLp u : 𝓢'(E, F)) := by
  ext φ
  rw [distribution_apply J hJ, h, TemperedDistribution.lineDerivOp_apply_apply,
    TemperedDistribution.lineDerivOp_apply_apply, distribution_apply J hJ,
    SU2ComplexCoefficient.conjugateTest_neg, SU2ComplexCoefficient.conjugateTest_derivative]

/-- Fixed physical-space values have fixed actual weak derivatives. -/
theorem weakDerivative_fixed (J : F →L[ℝ] F) (hJ : ∀ c : ℂ, ∀ z : F, J (c • z) = star c • J z)
    (m : E) (u v : Lp F 2 (volume : Measure E))
    (h : (v : 𝓢'(E, F)) = ∂_{m} (u : 𝓢'(E, F))) (hu : J.compLp u = u) :
    J.compLp v = v := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := F) (μ := (volume : Measure E)) (p := 2))
  change (J.compLp v : 𝓢'(E, F)) = (v : 𝓢'(E, F))
  rw [weakDerivative J hJ m u v h, hu, ← h]

end KnotHolonomy.Dots.Development.SingularAnalysis.ConjugateWeakDerivative

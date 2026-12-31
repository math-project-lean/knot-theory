import KnotHolonomy.Dots.Development.EuclideanDirac.BesselEllipticGain

/-! Actual constant coefficient postcomposition on tempered distributions and
its compatibility with the unchanged L2 and Bessel carriers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv
namespace KnotHolonomy.Dots.Development.EuclideanDirac
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def distributionPost (A : F →L[ℂ] G) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, G) :=
  PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) A

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [CompleteSpace G] in
@[simp] theorem distributionPost_apply (A : F →L[ℂ] G) (u : 𝓢'(E, F)) (phi : 𝓢(E, ℂ)) :
    distributionPost A u phi = A (u phi) := rfl

omit [CompleteSpace F] [CompleteSpace G] in
theorem distributionPost_bessel (A : F →L[ℂ] G) (s : ℝ) (u : 𝓢'(E, F)) :
    distributionPost A (besselPotential E F s u) =
      besselPotential E G s (distributionPost A u) := by
  ext phi
  rfl

theorem distributionPost_L2 (A : F →L[ℂ] G) (u : Lp F 2 (volume : Measure E)) :
    distributionPost A (u : 𝓢'(E, F)) = (A.compLp u : 𝓢'(E, G)) := by
  ext phi
  simp only [distributionPost_apply, Lp.toTemperedDistribution_apply]
  have hi : Integrable (fun x => phi x • u x) :=
    memLp_one_iff_integrable.mp ((phi.memLp 2 volume).smul (Lp.memLp u))
  rw [← A.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLp u] with x hx
  rw [hx, map_smul]

theorem memSobolev_distributionPost (A : F →L[ℂ] G) {s : ℝ} {u : 𝓢'(E, F)}
    (hu : MemSobolev s 2 u) : MemSobolev s 2 (distributionPost A u) := by
  obtain ⟨v, hv⟩ := hu
  refine ⟨A.compLp v, ?_⟩
  rw [← distributionPost_bessel, hv, distributionPost_L2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem distributionPost_derivative (A : F →L[ℂ] G) (m : E) (u : 𝓢'(E, F)) :
    distributionPost A (∂_{m} u) = ∂_{m} (distributionPost A u) := by
  ext phi
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem distributionPost_comp (A : F →L[ℂ] G) (B : F →L[ℂ] F) (u : 𝓢'(E, F)) :
    distributionPost A (distributionPost B u) = distributionPost (A.comp B) u := by
  ext phi
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem distributionPost_add (A B : F →L[ℂ] G) (u : 𝓢'(E, F)) :
    distributionPost (A + B) u = distributionPost A u + distributionPost B u := by
  ext phi
  rfl

omit [CompleteSpace F] in
theorem distribution_derivatives_commute (m n : E) (u : 𝓢'(E, F)) :
    ∂_{m} (∂_{n} u) = ∂_{n} (∂_{m} u) := by
  simp only [lineDeriv_eq_fourierMultiplierCLM, map_smul]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  rw [mul_comm (fun x : E => (inner ℝ x n : ℂ)) (fun x : E => (inner ℝ x m : ℂ))]

end KnotHolonomy.Dots.Development.EuclideanDirac

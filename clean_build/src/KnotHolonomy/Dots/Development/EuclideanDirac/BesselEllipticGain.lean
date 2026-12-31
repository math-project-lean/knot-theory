import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanDerivatives

/-! Ordinary Euclidean elliptic gain in the existing genuine tempered/Bessel
spaces. There is no singular-domain or alternative Dirac operator here. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap Laplacian
namespace KnotHolonomy.Dots.Development.EuclideanDirac
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem multiplier_add {g h : E → ℂ} (hg : g.HasTemperateGrowth)
    (hh : h.HasTemperateGrowth) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F (g + h) u = fourierMultiplierCLM F g u + fourierMultiplierCLM F h u := by
  simp only [fourierMultiplierCLM_apply, smulLeftCLM_add hg hh, add_apply, fourierInv_add]

omit [CompleteSpace F] in
theorem bessel_two_eq_identity_sub_laplacian (u : 𝓢'(E, F)) :
    besselPotential E F 2 u = u - ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ • (Δ u) := by
  have hb : besselPotential E F 2 u = u +
      fourierMultiplierCLM F (fun x : E => (‖x‖ ^ 2 : ℂ)) u := by
    change fourierMultiplierCLM F (fun x : E => (((1 + ‖x‖ ^ 2) ^ (2 / 2 : ℝ) : ℝ) : ℂ)) u = _
    norm_num only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
    rw [show (fun x : E => (1 : ℂ) + (‖x‖ : ℂ)^2) =
      (fun _ : E => (1 : ℂ)) + (fun x : E => (‖x‖ ^ 2 : ℂ)) from rfl,
      multiplier_add (by fun_prop) (by
        have hh : (fun x : E => ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
        simpa only [Complex.ofReal_pow] using hh)]
    simp only [fourierMultiplierCLM_const,
      ContinuousLinearMap.id_apply, one_smul]
  rw [hb, laplacian_eq_fourierMultiplierCLM, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  simp only [Complex.ofReal_pow]
  have hp : ((2 * (Real.pi : ℂ)) ^ 2) ≠ 0 := by exact pow_ne_zero 2 (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
  have he : ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ((-((2 * Real.pi)^2) : ℝ) : ℂ) = -1 := by
    push_cast
    field_simp
  change u + fourierMultiplierCLM F (fun x : E => (‖x‖ : ℂ)^2) u =
    u - (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ((-((2 * Real.pi)^2) : ℝ) : ℂ)) •
      fourierMultiplierCLM F (fun x : E => (‖x‖ : ℂ)^2) u

  rw [he, neg_one_smul, sub_neg_eq_add]

theorem memSobolev_one_of_laplacian {u : 𝓢'(E, F)}
    (hu : MemSobolev 0 2 u) (hDelta : MemSobolev (-1) 2 (Δ u)) :
    MemSobolev 1 2 u := by
  have hlow : MemSobolev (-1) 2 u := hu.mono (by norm_num)
  have h := hlow.sub (hDelta.smul (((2 * (Real.pi : ℂ)) ^ 2)⁻¹))
  rw [← bessel_two_eq_identity_sub_laplacian] at h
  norm_num only [memSobolev_besselPotential_iff] at h
  exact h

/-- The gain lands in the unchanged bundled Bessel H1 and represents the same
actual L2 value. No new Sobolev carrier is introduced. -/
theorem exists_existing_h1_of_laplacian (u : Lp F 2 (volume : Measure E))
    (hDelta : MemSobolev (-1) 2 (Δ (u : 𝓢'(E, F)))) :
    ∃ v : KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanDerivatives.H1 E F,
      KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanDerivatives.value v = u := by
  have hu : MemSobolev 0 2 (u : 𝓢'(E, F)) := memSobolev_zero_iff.mpr ⟨u, rfl⟩
  obtain ⟨w, hw⟩ := memSobolev_one_of_laplacian hu hDelta
  let v : KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanDerivatives.H1 E F := ⟨u, w, hw⟩
  refine ⟨v, ?_⟩
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := F) (μ := (volume : Measure E)) (p := 2))
  exact KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanDerivatives.value_toDistribution v

end KnotHolonomy.Dots.Development.EuclideanDirac

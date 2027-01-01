import KnotHolonomy.ContractRevision20261020.NativeBesselFourierOperators

/-! Actual L2 Fourier synthesis with the SAME bounded smooth frequency
coefficient. Its Schwartz restriction is identified with the literal
inverse Fourier transform, and its quantitative bound is Plancherel. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory FourierTransform
open scoped Topology SchwartzMap ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeRellich
open NativeFourierRegularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def nativeLpScalarMultiplication (a : Lp ℂ ⊤ (volume : Measure V)) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  ({ toFun := fun u => (a • u : Lp ℂ 2 (volume : Measure V))
     map_add' := Lp.add_smul a
     map_smul' := fun c u => (Lp.smul_comm c a u).symm } :
      Lp ℂ 2 (volume : Measure V) →ₗ[ℂ] Lp ℂ 2 (volume : Measure V)).mkContinuous
    ‖a‖ (fun u => Lp.norm_smul_le a u)

def nativeLpFourierSynthesis (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    nativeLpScalarMultiplication ((nativeBoundedSymbol_memLp g hg C hbound).toLp g)

theorem nativeLpFourierSynthesis_norm_le (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C)
    (u : Lp ℂ 2 (volume : Measure V)) :
    ‖nativeLpFourierSynthesis g hg C hbound u‖ ≤ C * ‖u‖ := by
  change ‖(Lp.fourierTransformₗᵢ V ℂ).symm
    ((nativeBoundedSymbol_memLp g hg C hbound).toLp g • u)‖ ≤ _
  rw [(Lp.fourierTransformₗᵢ V ℂ).symm.norm_map]
  exact (Lp.norm_smul_le _ u).trans (mul_le_mul_of_nonneg_right
    (nativeBoundedSymbol_toLp_norm_le g hg C hC hbound) (norm_nonneg u))

theorem nativeLpScalarMultiplication_schwartz (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C)
    (f : 𝓢(V,ℂ)) :
    nativeLpScalarMultiplication ((nativeBoundedSymbol_memLp g hg C hbound).toLp g)
      (f.toLp 2) = (SchwartzMap.smulLeftCLM ℂ g f).toLp 2 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
    ((nativeBoundedSymbol_memLp g hg C hbound).toLp g) (f.toLp 2),
    (nativeBoundedSymbol_memLp g hg C hbound).coeFn_toLp,
    f.coeFn_toLp 2, (SchwartzMap.smulLeftCLM ℂ g f).coeFn_toLp 2] with x ha hgx hfx hright
  change (((nativeBoundedSymbol_memLp g hg C hbound).toLp g • f.toLp 2 :
    Lp ℂ 2 (volume : Measure V)) : V → ℂ) x = _
  rw [ha,hright]
  simp only [Pi.smul_apply',hgx,hfx,SchwartzMap.smulLeftCLM_apply_apply hg]

theorem nativeLpFourierSynthesis_schwartz (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C)
    (f : 𝓢(V,ℂ)) :
    nativeLpFourierSynthesis g hg C hbound (f.toLp 2) =
      (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ g f)).toLp 2 := by
  change 𝓕⁻ (nativeLpScalarMultiplication
    ((nativeBoundedSymbol_memLp g hg C hbound).toLp g) (f.toLp 2)) = _
  rw [nativeLpScalarMultiplication_schwartz g hg C hbound,
    SchwartzMap.toLp_fourierInv_eq]

end KnotHolonomy.ContractRevision20261020.NativeRellich

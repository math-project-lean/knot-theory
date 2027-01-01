import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace

/-! Quantitative Fourier operators on the actual bundled Bessel spaces.
The stored distribution is the literal Fourier multiplier of the given
distribution, and the L² witness is its explicit weighted Fourier
transform. This supplies operator norms for the local variable-coefficient
elliptic argument without replacing the original distribution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap BesselPotentialSpace

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The original Bessel operator commutes with the actual scalar Fourier
multiplier; the equality is in the space of tempered distributions. -/
theorem nativeBessel_fourierMultiplier_commute (s : ℝ)
    (g : V → ℂ) (hg : g.HasTemperateGrowth) (u : 𝓢'(V,W)) :
    besselPotential V W s (fourierMultiplierCLM W g u) =
      fourierMultiplierCLM W g (besselPotential V W s u) := by
  let w : V → ℂ := fun x => ((1 + ‖x‖ ^ 2) ^ (s/2) : ℝ)
  have hw : w.HasTemperateGrowth := by fun_prop
  change fourierMultiplierCLM W w (fourierMultiplierCLM W g u) =
    fourierMultiplierCLM W g (fourierMultiplierCLM W w u)
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hg hw,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hw hg]
  rw [mul_comm g w]

/-- A pointwise bounded temperate symbol is in the genuine L∞ space on
the full Euclidean domain. No finite-volume assumption is used. -/
theorem nativeBoundedSymbol_memLp (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) :
    MemLp g ⊤ (volume : Measure V) :=
  memLp_top_of_bound hg.1.continuous.aestronglyMeasurable C
    (Eventually.of_forall hbound)

/-- The L∞ norm retains the literal supplied symbol bound. -/
theorem nativeBoundedSymbol_toLp_norm_le (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖g x‖ ≤ C) :
    ‖(nativeBoundedSymbol_memLp g hg C hbound).toLp g‖ ≤ C := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top hg.1.continuous.aestronglyMeasurable]
  calc
    (eLpNormEssSup g volume).toReal ≤ (ENNReal.ofReal C).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hbound))
    _ = C := ENNReal.toReal_ofReal hC

/-- Explicit Bessel-space realization of the SAME multiplier and its
weighted L² transform. The distribution field is fixed by construction. -/
def nativeBesselFourierValue (s : ℝ) (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C)
    (u : H^{s}(V,W)) : H^{s}(V,W) where
  toDistr := fourierMultiplierCLM W g u.toDistr
  toLp := 𝓕⁻ (((nativeBoundedSymbol_memLp g hg C hbound).toLp g) •
    (𝓕 u.toLp) : Lp W 2 (volume : Measure V))
  bessel_toDistr_eq_toLp := by
    rw [nativeBessel_fourierMultiplier_commute s g hg,
      u.bessel_toDistr_eq_toLp, fourierMultiplierCLM_apply,
      Lp.fourier_toTemperedDistribution_eq,
      ← Lp.toTemperedDistribution_smul_eq (p := ⊤) (q := 2) (r := 2) hg
        (nativeBoundedSymbol_memLp g hg C hbound)
        (𝓕 u.toLp : Lp W 2 (volume : Measure V)),
      Lp.fourierInv_toTemperedDistribution_eq]

@[simp]
theorem nativeBesselFourierValue_toDistr (s : ℝ) (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C)
    (u : H^{s}(V,W)) :
    (nativeBesselFourierValue s g hg C hbound u).toDistr =
      fourierMultiplierCLM W g u.toDistr := rfl

/-- Plancherel and actual L∞×L² multiplication give the exact pointwise
symbol bound as an operator bound in every real-order Bessel space. -/
theorem nativeBesselFourierValue_norm_le (s : ℝ) (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖g x‖ ≤ C) (u : H^{s}(V,W)) :
    ‖nativeBesselFourierValue s g hg C hbound u‖ ≤ C * ‖u‖ := by
  let gLp : Lp ℂ ⊤ (volume : Measure V) :=
    (nativeBoundedSymbol_memLp g hg C hbound).toLp g
  change ‖𝓕⁻ (gLp • 𝓕 u.toLp : Lp W 2 (volume : Measure V))‖ ≤ C * ‖u‖
  calc
    ‖𝓕⁻ (gLp • 𝓕 u.toLp : Lp W 2 (volume : Measure V))‖ =
        ‖(gLp • 𝓕 u.toLp : Lp W 2 (volume : Measure V))‖ :=
      (Lp.fourierTransformₗᵢ V W).symm.norm_map _
    _ ≤ ‖gLp‖ * ‖𝓕 u.toLp‖ := Lp.norm_smul_le _ _
    _ ≤ C * ‖u‖ := by
      rw [BesselPotentialSpace.norm_fourier_toLp_eq]
      exact mul_le_mul_of_nonneg_right
        (nativeBoundedSymbol_toLp_norm_le g hg C hC hbound) (norm_nonneg u)

/-- Linear structure follows from equality of the actual distributions,
not from any choice or equivalence of separate coefficient witnesses. -/
def nativeBesselFourierLinear (s : ℝ) (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) :
    H^{s}(V,W) →ₗ[ℂ] H^{s}(V,W) where
  toFun := nativeBesselFourierValue s g hg C hbound
  map_add' u v := by
    apply BesselPotentialSpace.ext
    exact (fourierMultiplierCLM W g).map_add u.toDistr v.toDistr
  map_smul' c u := by
    apply BesselPotentialSpace.ext
    exact (fourierMultiplierCLM W g).map_smul c u.toDistr

/-- The continuous linear multiplier on the actual complete Bessel space. -/
def nativeBesselFourierOperator (s : ℝ) (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖g x‖ ≤ C) : H^{s}(V,W) →L[ℂ] H^{s}(V,W) :=
  (nativeBesselFourierLinear s g hg C hbound).mkContinuous C
    (nativeBesselFourierValue_norm_le s g hg C hC hbound)

@[simp]
theorem nativeBesselFourierOperator_toDistr (s : ℝ) (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖g x‖ ≤ C) (u : H^{s}(V,W)) :
    (nativeBesselFourierOperator s g hg C hC hbound u).toDistr =
      fourierMultiplierCLM W g u.toDistr := rfl

theorem nativeBesselFourierOperator_norm_le (s : ℝ) (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖g x‖ ≤ C) :
    ‖(nativeBesselFourierOperator s g hg C hC hbound :
      H^{s}(V,W) →L[ℂ] H^{s}(V,W))‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

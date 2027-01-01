import KnotHolonomy.ContractRevision20261020.NativeBesselInclusions

/-! Actual Fourier multipliers that gain a prescribed Bessel order.
The weighted bounded symbol gives a quantitative norm, and the stored
distribution remains the literal unweighted multiplier of the input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution
open scoped Topology BesselPotentialSpace SchwartzMap Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

def nativeBesselWeightedSymbol (s t : ℝ) (g : V → ℂ) : V → ℂ :=
  g * (fun x : V => (((1+‖x‖^2)^((t-s)/2) : ℝ) : ℂ))

theorem nativeBesselWeightedSymbol_temperate (s t : ℝ) (g : V → ℂ)
    (hg : g.HasTemperateGrowth) : (nativeBesselWeightedSymbol s t g).HasTemperateGrowth := by
  unfold nativeBesselWeightedSymbol
  have hw : (fun x : V => (((1+‖x‖^2)^((t-s)/2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  exact hg.mul hw

theorem nativeBesselWeightedSymbol_multiplier (s t : ℝ) (g : V → ℂ)
    (hg : g.HasTemperateGrowth) (f : 𝓢'(V,W)) :
    fourierMultiplierCLM W (nativeBesselWeightedSymbol s t g) f =
      besselPotential V W (t-s) (fourierMultiplierCLM W g f) := by
  have hw : (fun x : V => (((1+‖x‖^2)^((t-s)/2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  exact (fourierMultiplierCLM_fourierMultiplierCLM_apply hg hw f).symm

/-- The literal Fourier multiplier on two actual Bessel orders. -/
def nativeBesselFourierGain (s t : ℝ) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖nativeBesselWeightedSymbol s t g x‖ ≤ C) :
    H^{s}(V,W) →L[ℂ] H^{t}(V,W) :=
  (nativeBesselOrderEquiv (W := W) s t).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    nativeBesselFourierOperator s (nativeBesselWeightedSymbol s t g)
      (nativeBesselWeightedSymbol_temperate s t g hg) C hC hbound

@[simp]
theorem nativeBesselFourierGain_toDistr (s t : ℝ) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖nativeBesselWeightedSymbol s t g x‖ ≤ C)
    (u : H^{s}(V,W)) :
    (nativeBesselFourierGain s t g hg C hC hbound u).toDistr =
      fourierMultiplierCLM W g u.toDistr := by
  change (nativeBesselOrderEquiv (W := W) s t
    (nativeBesselFourierOperator s (nativeBesselWeightedSymbol s t g)
      (nativeBesselWeightedSymbol_temperate s t g hg) C hC hbound u)).toDistr = _
  rw [nativeBesselOrderEquiv_toDistr,nativeBesselFourierOperator_toDistr,
    nativeBesselWeightedSymbol_multiplier s t g hg,besselPotential_besselPotential_apply]
  have hz : (t-s)+(s-t) = 0 := by ring
  rw [hz,besselPotential_zero]
  rfl

theorem nativeBesselFourierGain_norm_le (s t : ℝ) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖nativeBesselWeightedSymbol s t g x‖ ≤ C)
    (u : H^{s}(V,W)) : ‖nativeBesselFourierGain s t g hg C hC hbound u‖ ≤ C*‖u‖ := by
  change ‖nativeBesselOrderValue s t (nativeBesselFourierValue s
    (nativeBesselWeightedSymbol s t g) (nativeBesselWeightedSymbol_temperate s t g hg)
      C hbound u)‖ ≤ _
  rw [nativeBesselOrderValue_norm]
  exact nativeBesselFourierValue_norm_le s (nativeBesselWeightedSymbol s t g)
    (nativeBesselWeightedSymbol_temperate s t g hg) C hC hbound u

theorem nativeBesselFourierGain_inclusion (s t r : ℝ) (hrt : r ≤ t)
    (g : V → ℂ) (hg : g.HasTemperateGrowth) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hCt : ∀ x, ‖nativeBesselWeightedSymbol s t g x‖ ≤ C)
    (hDr : ∀ x, ‖nativeBesselWeightedSymbol s r g x‖ ≤ D) (u : H^{s}(V,W)) :
    nativeBesselInclusion t r hrt (nativeBesselFourierGain s t g hg C hC hCt u) =
      nativeBesselFourierGain s r g hg D hD hDr u := by
  apply BesselPotentialSpace.ext
  simp only [nativeBesselInclusion_toDistr,nativeBesselFourierGain_toDistr]

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

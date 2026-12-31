import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace

/-!
# Explicit bounded scalar multipliers on genuine L² spaces

This is a reusable construction from pointwise multiplication of actual
Lp representatives. The norm estimate is proved from the actual coefficient
bound. No annular coefficient bound is assumed by a later specialized result.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal BoundedContinuousFunction SchwartzMap

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace BoundedMultiplier

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] (μ : Measure E)

/-- The actual bounded continuous coefficient as an L∞ equivalence class. -/
def coefficient (g : E →ᵇ ℂ) : Lp ℂ ∞ μ := g.memLp_top.toLp g

/-- Multiplication acts on actual L² equivalence classes. -/
def linearMap (g : E →ᵇ ℂ) : Lp F 2 μ →ₗ[ℂ] Lp F 2 μ where
  toFun u := coefficient μ g • u
  map_add' u v := Lp.add_smul _ _ _
  map_smul' c u := by
    simpa only [RingHom.id_apply] using (Lp.smul_comm c (coefficient μ g) u).symm

theorem linearMap_ae (g : E →ᵇ ℂ) (u : Lp F 2 μ) :
    linearMap μ g u =ᵐ[μ] fun x => g x • u x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (coefficient μ g) u,
    (g.memLp_top (μ := μ)).coeFn_toLp] with x hu hg
  change coefficient μ g x = g x at hg
  change (coefficient μ g • u : Lp F 2 μ) x = _
  rw [hu]
  change coefficient μ g x • u x = g x • u x
  rw [hg]

theorem linearMap_bound (g : E →ᵇ ℂ) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (u : Lp F 2 μ) :
    ‖linearMap μ g u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [linearMap_ae μ g u] with x hx
  rw [hx, norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The genuine L² multiplication map, constructed using its proved bound. -/
def clm (g : E →ᵇ ℂ) : Lp F 2 μ →L[ℂ] Lp F 2 μ :=
  (linearMap μ g).mkContinuous ‖g‖ (linearMap_bound μ g ‖g‖ g.norm_coe_le_norm)

@[simp] theorem clm_apply (g : E →ᵇ ℂ) (u : Lp F 2 μ) : clm μ g u = linearMap μ g u := rfl

theorem norm_clm_le (g : E →ᵇ ℂ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) :
    ‖clm (F := F) μ g‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 (linearMap_bound μ g C hC)

section Distribution
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace F]

/-- Actual L² multiplication agrees with the tempered-distribution multiplication. -/
theorem clm_toTemperedDistribution (g : E →ᵇ ℂ) (hg : (g : E → ℂ).HasTemperateGrowth)
    (u : Lp F 2 (volume : Measure E)) :
    (clm volume g u : 𝓢'(E, F)) = TemperedDistribution.smulLeftCLM F g (u : 𝓢'(E, F)) :=
  Lp.toTemperedDistribution_smul_eq hg (g.memLp_top (μ := volume)) u

end Distribution
end BoundedMultiplier
end KnotHolonomy.Dots.Development.SingularAnalysis

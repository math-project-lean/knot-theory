import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanGraphEquivalence

/-!
# Genuine Schwartz cores for the Euclidean H¹ and weak-derivative graph norms

The core lift and regularization are explicit Bessel Fourier multipliers.
Density follows by transporting actual Schwartz density in L² through the
Bessel isometry, then through the proved scalar weak-graph equivalence.
This is graph-norm density, stronger than dense value-domain inclusion.
-/
noncomputable section
open MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv BoundedContinuousFunction

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace EuclideanSchwartzCore

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open EuclideanDerivatives (H1 L2)

def weight (x : E) : ℂ := (((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_temperate : (weight (E := E)).HasTemperateGrowth := by
  unfold weight
  fun_prop

/-- Explicit H¹ lift of an actual Schwartz function, through its actual Bessel potential. -/
def lift : 𝓢(E, F) →L[ℂ] H1 E F :=
  (BesselPotentialSpace.toLpₗᵢ E F 1 2).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((SchwartzMap.toLpCLM ℂ F 2 volume).comp (SchwartzMap.fourierMultiplierCLM F weight))

@[simp] theorem lift_apply (f : 𝓢(E, F)) :
    lift f = BesselPotentialSpace.ofLp 1 ((SchwartzMap.fourierMultiplierCLM F weight f).toLp 2 volume) := rfl

/-- The core lift represents the original actual Schwartz distribution. -/
theorem lift_toDistribution (f : 𝓢(E, F)) : (lift f : 𝓢'(E, F)) = (f : 𝓢'(E, F)) := by
  change TemperedDistribution.besselPotential E F (-1)
    (((SchwartzMap.fourierMultiplierCLM F weight f).toLp 2 volume) : 𝓢'(E, F)) = _
  rw [Lp.toTemperedDistribution_toLp_eq,
    ← TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq weight_temperate]
  change TemperedDistribution.besselPotential E F (-1)
    (TemperedDistribution.besselPotential E F 1 (f : 𝓢'(E, F))) = _
  simp

@[simp] theorem value_lift (f : 𝓢(E, F)) : EuclideanDerivatives.value (lift f) = f.toLp 2 volume := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := F) (μ := (volume : Measure E)) (p := 2))
  change (EuclideanDerivatives.value (lift f) : 𝓢'(E, F)) = (f.toLp 2 volume : 𝓢'(E, F))
  rw [EuclideanDerivatives.value_toDistribution, lift_toDistribution, Lp.toTemperedDistribution_toLp_eq]

@[simp] theorem derivative_lift (m : E) (f : 𝓢(E, F)) :
    EuclideanDerivatives.derivative m (lift f) = (∂_{m} f).toLp 2 volume := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := F) (μ := (volume : Measure E)) (p := 2))
  change (EuclideanDerivatives.derivative m (lift f) : 𝓢'(E, F)) = ((∂_{m} f).toLp 2 volume : 𝓢'(E, F))
  rw [EuclideanDerivatives.derivative_toDistribution, lift_toDistribution,
    Lp.toTemperedDistribution_toLp_eq]
  exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq f m

/-- Inverse Bessel multiplication remains inside the actual Schwartz space. -/
def regularize : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  SchwartzMap.fourierMultiplierCLM F EuclideanDerivatives.valueSymbol

/-- An explicit preimage of every L²-Schwartz core element under the Bessel isometry. -/
theorem lift_regularize (f : 𝓢(E, F)) :
    lift (regularize f) = BesselPotentialSpace.ofLp 1 (f.toLp 2 volume) := by
  apply BesselPotentialSpace.ext
  rw [lift_toDistribution]
  change (regularize f : 𝓢'(E, F)) =
    TemperedDistribution.besselPotential E F (-1) (f.toLp 2 volume : 𝓢'(E, F))
  rw [Lp.toTemperedDistribution_toLp_eq]
  exact (TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    EuclideanDerivatives.valueSymbol_temperate f).symm

/-- The actual Schwartz lift is dense in the full Bessel H¹ norm for Hilbert coefficients. -/
theorem lift_denseRange : DenseRange (lift (E := E) (F := F)) := by
  have hi := (BesselPotentialSpace.toLpₗᵢ E F 1 2).symm.surjective.denseRange
  have hd := hi.comp (SchwartzMap.denseRange_toLpCLM (E := E) (F := F)
    (μ := (volume : Measure E)) (p := 2) ENNReal.ofNat_ne_top)
    (BesselPotentialSpace.toLpₗᵢ E F 1 2).symm.continuous
  apply Dense.mono ?_ hd
  rintro _ ⟨f, rfl⟩
  exact ⟨regularize f, lift_regularize f⟩

/-- On the shared scalar four-space, this is exactly the already constructed weak graph core. -/
theorem besselWeakEquiv_lift (f : 𝓢(KnotHolonomy.Dots.SharedGeometry.E4, ℂ)) :
    EuclideanGraphEquivalence.besselWeakEquiv (lift f) =
      EuclideanWeakGraph.fromSchwartz EuclideanWeakGraph.ambientDirections f := by
  apply EuclideanWeakGraph.value_injective EuclideanWeakGraph.ambientDirections
  change EuclideanDerivatives.value (lift f) = f.toLp 2 volume
  exact value_lift f

/-- The actual scalar Schwartz core is dense in the full four-derivative graph norm. -/
theorem ambientSchwartz_graph_denseRange :
    DenseRange (EuclideanWeakGraph.fromSchwartz (F := ℂ) EuclideanWeakGraph.ambientDirections) := by
  have hd := EuclideanGraphEquivalence.besselWeakEquiv.surjective.denseRange.comp
    (lift_denseRange (E := KnotHolonomy.Dots.SharedGeometry.E4) (F := ℂ))
    EuclideanGraphEquivalence.besselWeakEquiv.continuous
  have heq : EuclideanGraphEquivalence.besselWeakEquiv ∘ lift =
      EuclideanWeakGraph.fromSchwartz (F := ℂ) EuclideanWeakGraph.ambientDirections := by
    funext f
    exact besselWeakEquiv_lift f
  rw [heq] at hd
  exact hd

end EuclideanSchwartzCore
end KnotHolonomy.Dots.Development.SingularAnalysis

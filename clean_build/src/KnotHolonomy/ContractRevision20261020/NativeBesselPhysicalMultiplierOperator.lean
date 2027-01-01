import KnotHolonomy.ContractRevision20261020.NativeBesselPhysicalMultiplierOne

/-! The same physical multiplier as a bounded operator on the two
actual Bessel spaces. Its coefficient amplitude and coefficient-gradient
costs are separated so that a small principal perturbation does not
require the gradient itself to be small. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap BesselPotentialSpace BigOperators Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {ι : Type*} [Fintype ι]

def nativeBesselMultiplierAmplitudeConstant (ι : Type*) [Fintype ι] : ℝ :=
  1 + nativeBesselFirstOrderConstant * ‖(2*π*Complex.I : ℂ)‖ * Fintype.card ι

def nativeBesselMultiplierGradientConstant (B : ι → ℝ) : ℝ :=
  nativeBesselFirstOrderConstant * ∑ i, B i

theorem nativeBesselMultiplierAmplitudeConstant_nonneg :
    0 ≤ nativeBesselMultiplierAmplitudeConstant ι := by
  unfold nativeBesselMultiplierAmplitudeConstant nativeBesselFirstOrderConstant
  positivity

theorem nativeBesselMultiplierGradientConstant_nonneg (B : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i) : 0 ≤ nativeBesselMultiplierGradientConstant B := by
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.sum_nonneg fun i _ => hB i)

/-- The derivative cost in multiplication remains attached to the
same lower-order H⁰ norm, rather than being hidden in the H¹ factor. -/
theorem nativeBesselPhysicalValueOne_twoLevel_norm_le
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C)
    (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i) (u : H^{1}(V,W)) :
    ‖nativeBesselPhysicalValueOne b g hg C hbound B hgrad u‖ ≤
      (nativeBesselMultiplierAmplitudeConstant ι * C) * ‖u‖ +
        nativeBesselMultiplierGradientConstant B *
          ‖nativeBesselInclusion 1 0 zero_le_one u‖ := by
  apply (nativeBesselPhysicalValueOne_refined_norm_le
    b g hg C hC hbound B hB hgrad u).trans
  calc
    _ ≤ C * ‖u‖ + nativeBesselFirstOrderConstant * ∑ i,
        (C * (‖(2*π*Complex.I : ℂ)‖ * ‖u‖) +
          B i * ‖nativeBesselInclusion 1 0 zero_le_one u‖) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (nativeBesselInclusion_norm_le 1 0 zero_le_one u) hC
      · apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        apply Finset.sum_le_sum
        intro i hi
        apply add_le_add _ le_rfl
        apply mul_le_mul_of_nonneg_left _ hC
        simpa only [b.norm_eq_one i,mul_one] using
          nativeBesselDerivativeZero_norm_le (b i) u
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,nativeBesselMultiplierAmplitudeConstant,
        nativeBesselMultiplierGradientConstant,← Finset.sum_mul]
      ring

def nativeBesselPhysicalLinearOne
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (B : ι → ℝ)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i) :
    H^{1}(V,W) →ₗ[ℂ] H^{1}(V,W) where
  toFun := nativeBesselPhysicalValueOne b g hg C hbound B hgrad
  map_add' u v := by
    apply BesselPotentialSpace.ext
    simp only [nativeBesselPhysicalValueOne_toDistr,BesselPotentialSpace.toDistr_add,map_add]
  map_smul' c u := by
    apply BesselPotentialSpace.ext
    simp only [nativeBesselPhysicalValueOne_toDistr,BesselPotentialSpace.toDistr_smul,map_smul,
      RingHom.id_apply]

/-- The actual H¹ multiplication operator, with its underlying
distribution exactly equal to multiplication by the original g. -/
def nativeBesselPhysicalOperatorOne
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C)
    (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i) :
    H^{1}(V,W) →L[ℂ] H^{1}(V,W) :=
  (nativeBesselPhysicalLinearOne b g hg C hbound B hgrad).mkContinuous
    (nativeBesselMultiplierAmplitudeConstant ι * C +
      nativeBesselMultiplierGradientConstant B) (by
    intro u
    apply (nativeBesselPhysicalValueOne_twoLevel_norm_le
      b g hg C hC hbound B hB hgrad u).trans
    calc
      _ ≤ (nativeBesselMultiplierAmplitudeConstant ι * C) * ‖u‖ +
          nativeBesselMultiplierGradientConstant B * ‖u‖ := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (nativeBesselInclusion_norm_le 1 0 zero_le_one u)
          (nativeBesselMultiplierGradientConstant_nonneg B hB))
      _ = _ := by ring)

@[simp]
theorem nativeBesselPhysicalOperatorOne_toDistr
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C)
    (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i) (u : H^{1}(V,W)) :
    (nativeBesselPhysicalOperatorOne b g hg C hC hbound B hB hgrad u).toDistr =
      smulLeftCLM W g u.toDistr :=
  nativeBesselPhysicalValueOne_toDistr b g hg C hbound B hgrad u

/-- The H¹ and H⁰ operators act on one and the same distribution. -/
theorem nativeBesselPhysicalOperatorOne_inclusion
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C)
    (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i) (u : H^{1}(V,W)) :
    nativeBesselInclusion 1 0 zero_le_one
      (nativeBesselPhysicalOperatorOne b g hg C hC hbound B hB hgrad u) =
    nativeBesselPhysicalOperatorZero g hg C hC hbound
      (nativeBesselInclusion 1 0 zero_le_one u) := by
  apply BesselPotentialSpace.ext
  simp only [nativeBesselInclusion_toDistr,nativeBesselPhysicalOperatorOne_toDistr,
    nativeBesselPhysicalOperatorZero_toDistr]

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

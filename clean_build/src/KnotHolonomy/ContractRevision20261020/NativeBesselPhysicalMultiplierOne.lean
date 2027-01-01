import KnotHolonomy.ContractRevision20261020.NativeBesselFirstOrderEstimate
import KnotHolonomy.ContractRevision20261020.NativeDistributionSmoothMultipliers

/-! The actual H¹ multiplier with its amplitude and derivative costs
kept separate. This is the quantitative input for a small variable
principal coefficient; the lower-order cost multiplies only the original
H⁰ norm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap BesselPotentialSpace BigOperators LineDeriv Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The actual derivative of an H¹ distribution, written in H⁰ with
only the equality of the real order parameters transported. -/
def nativeBesselDerivativeZero (m : V) (u : H^{1}(V,W)) : H^{0}(V,W) :=
  (nativeBesselDirectionalDerivative 1 m u).copy 0 (by norm_num)

@[simp]
theorem nativeBesselDerivativeZero_toDistr (m : V) (u : H^{1}(V,W)) :
    (nativeBesselDerivativeZero m u).toDistr = ∂_{m} u.toDistr := by
  change (nativeBesselDirectionalDerivative 1 m u).toDistr = _
  exact nativeBesselDirectionalDerivative_toDistr 1 m u

theorem nativeBesselDerivativeZero_norm_le (m : V) (u : H^{1}(V,W)) :
    ‖nativeBesselDerivativeZero m u‖ ≤ ‖(2*π*Complex.I : ℂ)‖ * ‖m‖ * ‖u‖ :=
  nativeBesselDirectionalDerivative_norm_le 1 m u

variable {ι : Type*} [Fintype ι]

def nativeBesselPhysicalDerivativeValue
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (B : ι → ℝ)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i)
    (u : H^{1}(V,W)) (i : ι) : H^{0}(V,W) :=
  nativeBesselPhysicalValueZero g hg C hbound (nativeBesselDerivativeZero (b i) u) +
    nativeBesselPhysicalValueZero (fun x => fderiv ℝ g x (b i))
      (nativeTemperate_directional g hg (b i)) (B i) (hgrad i)
      (nativeBesselInclusion 1 0 zero_le_one u)

theorem nativeBesselPhysicalDerivativeValue_toDistr
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (B : ι → ℝ)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i)
    (u : H^{1}(V,W)) (i : ι) :
    (nativeBesselPhysicalDerivativeValue b g hg C hbound B hgrad u i).toDistr =
      ∂_{b i} (smulLeftCLM W g u.toDistr) := by
  simp only [nativeBesselPhysicalDerivativeValue,BesselPotentialSpace.toDistr_add,
    nativeBesselPhysicalValueZero_toDistr,nativeBesselDerivativeZero_toDistr,
    nativeBesselInclusion_toDistr]
  exact (nativeDistribution_smulLeft_directional g hg (b i) u.toDistr).symm

/-- Physical multiplication on H¹, with every first derivative proved
from the original distributional product formula. -/
def nativeBesselPhysicalValueOne
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (B : ι → ℝ)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i)
    (u : H^{1}(V,W)) : H^{1}(V,W) :=
  nativeBesselFirstOrderValue b
    (nativeBesselPhysicalValueZero g hg C hbound
      (nativeBesselInclusion 1 0 zero_le_one u))
    (nativeBesselPhysicalDerivativeValue b g hg C hbound B hgrad u)
    (by
      intro i
      simp only [nativeBesselPhysicalValueZero_toDistr,nativeBesselInclusion_toDistr]
      exact (nativeBesselPhysicalDerivativeValue_toDistr b g hg C hbound B hgrad u i).symm)

@[simp]
theorem nativeBesselPhysicalValueOne_toDistr
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (B : ι → ℝ)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i) (u : H^{1}(V,W)) :
    (nativeBesselPhysicalValueOne b g hg C hbound B hgrad u).toDistr =
      smulLeftCLM W g u.toDistr := by
  simp only [nativeBesselPhysicalValueOne,nativeBesselFirstOrderValue_toDistr,
    nativeBesselPhysicalValueZero_toDistr,nativeBesselInclusion_toDistr]

/-- The first derivative of the actual product has exactly the amplitude
cost on Du and the gradient cost on u. -/
theorem nativeBesselPhysicalDerivativeValue_norm_le
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C)
    (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i)
    (u : H^{1}(V,W)) (i : ι) :
    ‖nativeBesselPhysicalDerivativeValue b g hg C hbound B hgrad u i‖ ≤
      C * ‖nativeBesselDerivativeZero (b i) u‖ +
        B i * ‖nativeBesselInclusion 1 0 zero_le_one u‖ := by
  apply (norm_add_le _ _).trans
  exact add_le_add
    (nativeBesselPhysicalValueZero_norm_le g hg C hC hbound (nativeBesselDerivativeZero (b i) u))
    (nativeBesselPhysicalValueZero_norm_le (fun x => fderiv ℝ g x (b i))
      (nativeTemperate_directional g hg (b i)) (B i) (hB i) (hgrad i)
      (nativeBesselInclusion 1 0 zero_le_one u))

/-- The actual H¹ product norm with lower H⁰ dependence explicit. -/
theorem nativeBesselPhysicalValueOne_refined_norm_le
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C)
    (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hgrad : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ B i) (u : H^{1}(V,W)) :
    ‖nativeBesselPhysicalValueOne b g hg C hbound B hgrad u‖ ≤
      C * ‖nativeBesselInclusion 1 0 zero_le_one u‖ +
        nativeBesselFirstOrderConstant * ∑ i,
          (C * ‖nativeBesselDerivativeZero (b i) u‖ +
            B i * ‖nativeBesselInclusion 1 0 zero_le_one u‖) := by
  apply (nativeBesselFirstOrderValue_norm_le b _ _ _).trans
  apply add_le_add
  · exact nativeBesselPhysicalValueZero_norm_le g hg C hC hbound
      (nativeBesselInclusion 1 0 zero_le_one u)
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact Finset.sum_le_sum (fun i _ =>
      nativeBesselPhysicalDerivativeValue_norm_le b g hg C hC hbound B hB hgrad u i)

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

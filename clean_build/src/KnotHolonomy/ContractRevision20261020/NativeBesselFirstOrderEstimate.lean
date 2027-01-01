import KnotHolonomy.ContractRevision20261020.NativeBesselInclusions
import KnotHolonomy.ContractRevision20261020.NativeFourierSobolevDerivativeAdmission

/-! Quantitative H¹ admission from the SAME H⁰ distribution and its
actual coordinate derivatives. An explicit weighted L² witness is
reconstructed using the literal Bessel/Laplacian identity and bounded
regularized directional multipliers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap BesselPotentialSpace BigOperators LineDeriv Laplacian Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

def nativeBesselSmoothingZero (u : H^{0}(V,W)) : H^{0}(V,W) :=
  nativeBesselInclusion 1 0 zero_le_one (nativeBesselOrderValue 0 1 u)

@[simp]
theorem nativeBesselSmoothingZero_toDistr (u : H^{0}(V,W)) :
    (nativeBesselSmoothingZero u).toDistr = besselPotential V W (-1) u.toDistr := by
  simp only [nativeBesselSmoothingZero,nativeBesselInclusion_toDistr,
    nativeBesselOrderValue_toDistr,zero_sub]

theorem nativeBesselSmoothingZero_norm_le (u : H^{0}(V,W)) :
    ‖nativeBesselSmoothingZero u‖ ≤ ‖u‖ :=
  nativeBesselInclusion_norm_le 1 0 zero_le_one (nativeBesselOrderValue 0 1 u)

def nativeBesselRieszZero (m : V) (u : H^{0}(V,W)) : H^{0}(V,W) :=
  nativeBesselFourierValue 0 (nativeBesselDirectionalSymbol m)
    (nativeBesselDirectionalSymbol_temperate m) ‖m‖
    (nativeBesselDirectionalSymbol_norm_le m) u

@[simp]
theorem nativeBesselRieszZero_toDistr (m : V) (u : H^{0}(V,W)) :
    (nativeBesselRieszZero m u).toDistr =
      fourierMultiplierCLM W (nativeBesselDirectionalSymbol m) u.toDistr := rfl

theorem nativeBesselRieszZero_norm_le (m : V) (u : H^{0}(V,W)) :
    ‖nativeBesselRieszZero m u‖ ≤ ‖m‖ * ‖u‖ :=
  nativeBesselFourierValue_norm_le 0 (nativeBesselDirectionalSymbol m)
    (nativeBesselDirectionalSymbol_temperate m) ‖m‖ (norm_nonneg m)
    (nativeBesselDirectionalSymbol_norm_le m) u

def nativeBesselLaplacianFactor : ℂ := (((2*π)^2 : ℝ)⁻¹ : ℝ)
def nativeBesselFirstOrderConstant : ℝ :=
  ‖nativeBesselLaplacianFactor‖ * ‖(2*π*Complex.I : ℂ)‖

variable {ι : Type*} [Fintype ι]

/-- Explicit H⁰ expression for the weighted transform of a candidate
H¹ function, before imposing the derivative equality. -/
def nativeBesselFirstOrderReconstruction (b : OrthonormalBasis ι ℝ V)
    (u : H^{0}(V,W)) (du : ι → H^{0}(V,W)) : H^{0}(V,W) :=
  nativeBesselSmoothingZero u - nativeBesselLaplacianFactor •
    ∑ i, (2*π*Complex.I) • nativeBesselRieszZero (b i) (du i)

/-- The reconstruction is the original order-one Bessel operator
precisely when the supplied derivative classes are the original ones. -/
theorem nativeBesselFirstOrderReconstruction_toDistr
    (b : OrthonormalBasis ι ℝ V) (u : H^{0}(V,W)) (du : ι → H^{0}(V,W))
    (hdu : ∀ i, ∂_{b i} u.toDistr = (du i).toDistr) :
    (nativeBesselFirstOrderReconstruction b u du).toDistr =
      besselPotential V W 1 u.toDistr := by
  have htwo : besselPotential V W 2 u.toDistr =
      u.toDistr - nativeBesselLaplacianFactor • Δ u.toDistr := by
    simpa only [nativeBesselLaplacianFactor,Complex.coe_smul] using
      nativeBesselPotential_two_eq u.toDistr
  have hLap : Δ u.toDistr = ∑ i, ∂_{b i} (du i).toDistr := by
    rw [TemperedDistribution.laplacian_eq_sum b]
    simp only [hdu]
  have hreg (i : ι) : besselPotential V W (-1) (∂_{b i} (du i).toDistr) =
      (2*π*Complex.I) • (nativeBesselRieszZero (b i) (du i)).toDistr :=
    besselPotential_neg_one_lineDerivOp_eq (du i).toDistr
  calc
    (nativeBesselFirstOrderReconstruction b u du).toDistr =
        besselPotential V W (-1) u.toDistr - nativeBesselLaplacianFactor •
          ∑ i, (2*π*Complex.I) • (nativeBesselRieszZero (b i) (du i)).toDistr := by
      simp only [nativeBesselFirstOrderReconstruction,BesselPotentialSpace.toDistr_sub,
        BesselPotentialSpace.toDistr_smul,nativeBessel_toDistr_sum,
        nativeBesselSmoothingZero_toDistr]
    _ = besselPotential V W (-1) u.toDistr - nativeBesselLaplacianFactor •
        ∑ i, besselPotential V W (-1) (∂_{b i} (du i).toDistr) := by
      simp only [hreg]
    _ = besselPotential V W (-1)
        (u.toDistr-nativeBesselLaplacianFactor • Δ u.toDistr) := by
      rw [hLap,map_sub,map_smul,map_sum]
    _ = besselPotential V W (-1) (besselPotential V W 2 u.toDistr) := by rw [htwo]
    _ = besselPotential V W 1 u.toDistr := by
      rw [besselPotential_besselPotential_apply]
      norm_num

/-- The same actual distribution admitted into H¹ with the explicit
weighted L² witness from its own H⁰ derivatives. -/
def nativeBesselFirstOrderValue (b : OrthonormalBasis ι ℝ V)
    (u : H^{0}(V,W)) (du : ι → H^{0}(V,W))
    (hdu : ∀ i, ∂_{b i} u.toDistr = (du i).toDistr) : H^{1}(V,W) where
  toDistr := u.toDistr
  toLp := (nativeBesselFirstOrderReconstruction b u du).toLp
  bessel_toDistr_eq_toLp := by
    rw [← nativeBesselFirstOrderReconstruction_toDistr b u du hdu]
    simpa only [besselPotential_zero,ContinuousLinearMap.id_apply] using
      (nativeBesselFirstOrderReconstruction b u du).bessel_toDistr_eq_toLp

@[simp]
theorem nativeBesselFirstOrderValue_toDistr (b : OrthonormalBasis ι ℝ V)
    (u : H^{0}(V,W)) (du : ι → H^{0}(V,W))
    (hdu : ∀ i, ∂_{b i} u.toDistr = (du i).toDistr) :
    (nativeBesselFirstOrderValue b u du hdu).toDistr = u.toDistr := rfl

/-- The actual H¹ norm is controlled by the same H⁰ function and
coordinate derivative norms, with an explicit dimension-independent
factor before the finite sum. -/
theorem nativeBesselFirstOrderValue_norm_le (b : OrthonormalBasis ι ℝ V)
    (u : H^{0}(V,W)) (du : ι → H^{0}(V,W))
    (hdu : ∀ i, ∂_{b i} u.toDistr = (du i).toDistr) :
    ‖nativeBesselFirstOrderValue b u du hdu‖ ≤
      ‖u‖ + nativeBesselFirstOrderConstant * ∑ i, ‖du i‖ := by
  change ‖nativeBesselFirstOrderReconstruction b u du‖ ≤ _
  have hsum : ‖∑ i, (2*π*Complex.I) • nativeBesselRieszZero (b i) (du i)‖ ≤
      ‖(2*π*Complex.I : ℂ)‖ * ∑ i, ‖du i‖ := by
    calc
      _ ≤ ∑ i, ‖(2*π*Complex.I) • nativeBesselRieszZero (b i) (du i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖(2*π*Complex.I : ℂ)‖ * ‖du i‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [b.norm_eq_one i,one_mul] using nativeBesselRieszZero_norm_le (b i) (du i)
      _ = _ := (Finset.mul_sum _ _ _).symm
  calc
    _ ≤ ‖nativeBesselSmoothingZero u‖ +
        ‖nativeBesselLaplacianFactor •
          ∑ i, (2*π*Complex.I) • nativeBesselRieszZero (b i) (du i)‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + ‖nativeBesselLaplacianFactor‖ *
        (‖(2*π*Complex.I : ℂ)‖ * ∑ i, ‖du i‖) := by
      rw [norm_smul]
      exact add_le_add (nativeBesselSmoothingZero_norm_le u)
        (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
    _ = _ := by simp only [nativeBesselFirstOrderConstant,mul_assoc]

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

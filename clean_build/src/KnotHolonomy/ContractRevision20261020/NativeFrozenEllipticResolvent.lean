import KnotHolonomy.ContractRevision20261020.NativeFrozenEllipticSymbols
import KnotHolonomy.ContractRevision20261020.NativeBesselFirstOrderEstimate
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Exact distributional inverse identities for the genuine constant
elliptic Laplacian determined by an invertible real frame. These are
identities of the original Fourier multipliers, with the actual Fourier
normalization, before any regularity conclusion is inferred. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution FourierTransform
open scoped Topology BesselPotentialSpace SchwartzMap Real BigOperators LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {ι : Type*} [Fintype ι]

def nativeFrozenFrameDirections (A : V ≃L[ℝ] V) (b : OrthonormalBasis ι ℝ V) (i : ι) : V :=
  A.toContinuousLinearMap.adjoint (b i)

theorem nativeFrozenFrameDirections_sq_sum (A : V ≃L[ℝ] V)
    (b : OrthonormalBasis ι ℝ V) (x : V) :
    (∑ i, (inner ℝ x (nativeFrozenFrameDirections A b i))^2) = ‖A x‖^2 := by
  simp only [nativeFrozenFrameDirections,ContinuousLinearMap.adjoint_inner_right]
  exact b.sum_sq_inner_left (A x)

def nativeFrozenLaplacian (A : V ≃L[ℝ] V) (b : OrthonormalBasis ι ℝ V)
    (f : 𝓢'(V,W)) : 𝓢'(V,W) :=
  ∑ i, ∂_{nativeFrozenFrameDirections A b i} (∂_{nativeFrozenFrameDirections A b i} f)

theorem nativeFrozenLaplacian_fourierSymbol (A : V ≃L[ℝ] V)
    (b : OrthonormalBasis ι ℝ V) (f : 𝓢'(V,W)) :
    nativeFrozenLaplacian A b f =
      (-(2*π)^2 : ℝ) • fourierMultiplierCLM W (fun x => ((‖A x‖^2 : ℝ) : ℂ)) f := by
  have hs : (fun x : V => ((‖A x‖^2 : ℝ) : ℂ)) =
      fun x : V => ∑ i, ((inner ℝ x (nativeFrozenFrameDirections A b i) : ℝ) : ℂ)^2 := by
    funext x
    simp only [Finset.sum_apply,← Complex.ofReal_pow,← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (nativeFrozenFrameDirections_sq_sum A b x).symm
  have ht : ∀ i ∈ (Finset.univ : Finset ι),
      (fun x : V => ((inner ℝ x (nativeFrozenFrameDirections A b i) : ℝ) : ℂ)^2).HasTemperateGrowth := by
    intro i hi
    fun_prop
  rw [hs,fourierMultiplierCLM_sum W ht,sum_apply,Finset.smul_sum]
  unfold nativeFrozenLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [lineDeriv_eq_fourierMultiplierCLM,map_smul,smul_smul]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
    ← Complex.coe_smul (-(2*π)^2)]
  congr 1
  · ring_nf
    simp
  · congr 1
    apply congrArg (fourierMultiplierCLM W)
    funext x
    simp only [Pi.mul_apply,pow_two]

/-- The actual inverse of one minus the normalized genuine frozen
Laplacian; no hypothetical elliptic estimate occurs in the statement. -/
theorem nativeFrozenResolvent_inverse (A : V ≃L[ℝ] V)
    (b : OrthonormalBasis ι ℝ V) (f : 𝓢'(V,W)) :
    fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
      (f-nativeBesselLaplacianFactor • nativeFrozenLaplacian A b f) = f := by
  have hfactor : ((2*π)^2)⁻¹ * (-(2*π)^2) = -(1 : ℝ) := by
    rw [mul_neg,inv_mul_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero))]
  have hq : (fun x : V => ((‖A x‖^2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((Function.hasTemperateGrowth_norm_sq V).comp A.hasTemperateGrowth)
  have hconst : (fun _ : V => (1 : ℂ)).HasTemperateGrowth := by fun_prop
  have hsplit : f-nativeBesselLaplacianFactor • nativeFrozenLaplacian A b f =
      fourierMultiplierCLM W
        ((fun _ : V => (1 : ℂ)) + fun x => ((‖A x‖^2 : ℝ) : ℂ)) f := by
    simp only [nativeBesselLaplacianFactor,Complex.coe_smul]
    rw [nativeFrozenLaplacian_fourierSymbol,smul_smul,hfactor,neg_one_smul,sub_neg_eq_add,
      nativeFourierMultiplier_add hconst hq,fourierMultiplierCLM_const]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,one_smul]
  rw [hsplit,fourierMultiplierCLM_fourierMultiplierCLM_apply
    (hconst.add hq) (nativeFrozenResolventSymbol_temperate A)]
  have hi : (((fun _ : V => (1 : ℂ)) + fun x => ((‖A x‖^2 : ℝ) : ℂ)) *
      nativeFrozenResolventSymbol A) = fun _ => (1 : ℂ) := by
    funext x
    change (1+((‖A x‖^2 : ℝ) : ℂ)) * (((1+‖A x‖^2)^(-1 : ℝ) : ℝ) : ℂ) = 1
    rw [Real.rpow_neg_one,← Complex.ofReal_one,← Complex.ofReal_add,
      ← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity : (1+‖A x‖^2 : ℝ) ≠ 0)]
  rw [hi,fourierMultiplierCLM_const]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,one_smul]

theorem nativeFrozenResolvent_firstDerivative (A : V ≃L[ℝ] V)
    (m : V) (f : 𝓢'(V,W)) :
    fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (∂_{m} f) =
      (2*π*Complex.I) • fourierMultiplierCLM W (nativeFrozenFirstSymbol A m) f := by
  rw [lineDeriv_eq_fourierMultiplierCLM,map_smul,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (by fun_prop) (nativeFrozenResolventSymbol_temperate A)]
  rfl

theorem nativeFrozenResolvent_secondDerivative (A : V ≃L[ℝ] V)
    (m l : V) (f : 𝓢'(V,W)) :
    fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (∂_{m} (∂_{l} f)) =
      (2*π*Complex.I)^2 • fourierMultiplierCLM W (nativeFrozenSecondSymbol A m l) f := by
  rw [nativeFrozenResolvent_firstDerivative A m (∂_{l} f),
    lineDeriv_eq_fourierMultiplierCLM,map_smul,smul_smul,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (by fun_prop) (nativeFrozenFirstSymbol_temperate A m)]
  congr 1
  · ring
  · congr 1
    apply congrArg (fourierMultiplierCLM W)
    funext x
    simp only [Pi.mul_apply,nativeFrozenFirstSymbol,nativeFrozenSecondSymbol,Complex.ofReal_mul]
    ring

def nativeFrozenResolventTwo (A : V ≃L[ℝ] V) : H^{0}(V,W) →L[ℂ] H^{2}(V,W) :=
  nativeBesselFourierGain 0 2 (nativeFrozenResolventSymbol A)
    (nativeFrozenResolventSymbol_temperate A) (1+(nativeFrozenInverseFrameNorm A)^2)
    (by positivity) (nativeFrozenResolventSymbol_weighted_two_bound A)

@[simp]
theorem nativeFrozenResolventTwo_toDistr (A : V ≃L[ℝ] V) (u : H^{0}(V,W)) :
    (nativeFrozenResolventTwo A u).toDistr =
      fourierMultiplierCLM W (nativeFrozenResolventSymbol A) u.toDistr :=
  nativeBesselFourierGain_toDistr _ _ _ _ _ _ _ _

def nativeFrozenFirstResolventOne (A : V ≃L[ℝ] V) (m : V) :
    H^{0}(V,W) →L[ℂ] H^{1}(V,W) :=
  nativeBesselFourierGain 0 1 (nativeFrozenFirstSymbol A m)
    (nativeFrozenFirstSymbol_temperate A m)
    ((nativeFrozenInverseFrameNorm A+(nativeFrozenInverseFrameNorm A)^2)*‖m‖)
    (mul_nonneg (add_nonneg (nativeFrozenInverseFrameNorm_nonneg A) (sq_nonneg _)) (norm_nonneg _))
    (nativeFrozenFirstSymbol_weighted_one_bound A m)

@[simp]
theorem nativeFrozenFirstResolventOne_toDistr (A : V ≃L[ℝ] V) (m : V) (u : H^{0}(V,W)) :
    (nativeFrozenFirstResolventOne A m u).toDistr =
      fourierMultiplierCLM W (nativeFrozenFirstSymbol A m) u.toDistr :=
  nativeBesselFourierGain_toDistr _ _ _ _ _ _ _ _

def nativeFrozenSecondResolvent (A : V ≃L[ℝ] V) (s : ℝ) (m l : V) :
    H^{s}(V,W) →L[ℂ] H^{s}(V,W) :=
  nativeBesselFourierOperator s (nativeFrozenSecondSymbol A m l)
    (nativeFrozenSecondSymbol_temperate A m l)
    ((nativeFrozenInverseFrameNorm A)^2*‖m‖*‖l‖)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (nativeFrozenSecondSymbol_norm_le A m l)

@[simp]
theorem nativeFrozenSecondResolvent_toDistr (A : V ≃L[ℝ] V) (s : ℝ)
    (m l : V) (u : H^{s}(V,W)) :
    (nativeFrozenSecondResolvent A s m l u).toDistr =
      fourierMultiplierCLM W (nativeFrozenSecondSymbol A m l) u.toDistr := rfl

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

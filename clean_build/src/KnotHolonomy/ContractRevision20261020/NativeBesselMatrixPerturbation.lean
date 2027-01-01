import KnotHolonomy.ContractRevision20261020.NativeBesselPhysicalMultiplierOperator
import KnotHolonomy.ContractRevision20261020.NativeTwoLevelNeumannRegularity

/-! Finite systems of actual physical coefficient multipliers followed
by bounded Fourier multipliers. These are the precise order-zero
operators produced when a constant elliptic inverse is applied to the
small variable principal coefficients. All components remain the same
tempered distributions under the H¹-to-H⁰ inclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution
open scoped Topology BesselPotentialSpace BigOperators Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

def nativeBesselPiInclusion :
    (ι → H^{1}(V,W)) →L[ℂ] (ι → H^{0}(V,W)) :=
  ContinuousLinearMap.pi fun i =>
    (nativeBesselInclusion 1 0 zero_le_one) ∘L ContinuousLinearMap.proj i

@[simp]
theorem nativeBesselPiInclusion_apply (u : ι → H^{1}(V,W)) (i : ι) :
    nativeBesselPiInclusion u i = nativeBesselInclusion 1 0 zero_le_one (u i) := rfl

theorem nativeBesselPiInclusion_norm_le (u : ι → H^{1}(V,W)) :
    ‖nativeBesselPiInclusion u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
  intro i
  exact (nativeBesselInclusion_norm_le 1 0 zero_le_one (u i)).trans (norm_le_pi_norm u i)

def nativeBesselMatrixSize (ι κ : Type*) [Fintype ι] [Fintype κ] : ℝ :=
  (Fintype.card ι : ℝ) * Fintype.card κ

theorem nativeBesselMatrixSize_nonneg : 0 ≤ nativeBesselMatrixSize ι κ := by
  unfold nativeBesselMatrixSize
  positivity

variable
  (b : OrthonormalBasis δ ℝ V)
  (sigma eps : ι → ι → κ → V → ℂ)
  (hsigma : ∀ i j k, (sigma i j k).HasTemperateGrowth)
  (heps : ∀ i j k, (eps i j k).HasTemperateGrowth)
  (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C)
  (hsy : ∀ i j k x, ‖sigma i j k x‖ ≤ K)
  (hep : ∀ i j k x, ‖eps i j k x‖ ≤ C)
  (B : δ → ℝ) (hB : ∀ d, 0 ≤ B d)
  (hgrad : ∀ i j k d x, ‖fderiv ℝ (eps i j k) x (b d)‖ ≤ B d)

def nativeBesselMatrixPerturbationZero :
    (ι → H^{0}(V,W)) →L[ℂ] (ι → H^{0}(V,W)) :=
  ContinuousLinearMap.pi fun i => ∑ j, ∑ k,
    ((nativeBesselFourierOperator 0 (sigma i j k) (hsigma i j k) K hK (hsy i j k)) ∘L
      nativeBesselPhysicalOperatorZero (eps i j k) (heps i j k) C hC (hep i j k)) ∘L
        ContinuousLinearMap.proj j

def nativeBesselMatrixPerturbationOne :
    (ι → H^{1}(V,W)) →L[ℂ] (ι → H^{1}(V,W)) :=
  ContinuousLinearMap.pi fun i => ∑ j, ∑ k,
    ((nativeBesselFourierOperator 1 (sigma i j k) (hsigma i j k) K hK (hsy i j k)) ∘L
      nativeBesselPhysicalOperatorOne b (eps i j k) (heps i j k) C hC (hep i j k)
        B hB (hgrad i j k)) ∘L ContinuousLinearMap.proj j

theorem nativeBesselMatrixPerturbationZero_toDistr
    (u : ι → H^{0}(V,W)) (i : ι) :
    ((nativeBesselMatrixPerturbationZero sigma eps hsigma heps K C hK hC hsy hep u) i).toDistr =
      ∑ j, ∑ k, fourierMultiplierCLM W (sigma i j k)
        (smulLeftCLM W (eps i j k) (u j).toDistr) := by
  simp only [nativeBesselMatrixPerturbationZero,ContinuousLinearMap.pi_apply,
    sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  change (∑ j, ∑ k, nativeBesselFourierOperator 0 (sigma i j k) (hsigma i j k)
    K hK (hsy i j k) (nativeBesselPhysicalOperatorZero (eps i j k) (heps i j k)
      C hC (hep i j k) (u j))).toDistr = _
  simp only [nativeBessel_toDistr_sum,nativeBesselFourierOperator_toDistr,
    nativeBesselPhysicalOperatorZero_toDistr]

theorem nativeBesselMatrixPerturbationOne_toDistr
    (u : ι → H^{1}(V,W)) (i : ι) :
    ((nativeBesselMatrixPerturbationOne b sigma eps hsigma heps K C hK hC hsy hep
      B hB hgrad u) i).toDistr =
      ∑ j, ∑ k, fourierMultiplierCLM W (sigma i j k)
        (smulLeftCLM W (eps i j k) (u j).toDistr) := by
  simp only [nativeBesselMatrixPerturbationOne,ContinuousLinearMap.pi_apply,
    sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  change (∑ j, ∑ k, nativeBesselFourierOperator 1 (sigma i j k) (hsigma i j k)
    K hK (hsy i j k) (nativeBesselPhysicalOperatorOne b (eps i j k) (heps i j k)
      C hC (hep i j k) B hB (hgrad i j k) (u j))).toDistr = _
  simp only [nativeBessel_toDistr_sum,nativeBesselFourierOperator_toDistr,
    nativeBesselPhysicalOperatorOne_toDistr]

/-- Compatibility is proved by equality of the original distributions
in every component. -/
theorem nativeBesselMatrixPerturbation_inclusion (u : ι → H^{1}(V,W)) :
    nativeBesselPiInclusion
      (nativeBesselMatrixPerturbationOne b sigma eps hsigma heps K C hK hC hsy hep B hB hgrad u) =
    nativeBesselMatrixPerturbationZero sigma eps hsigma heps K C hK hC hsy hep
      (nativeBesselPiInclusion u) := by
  funext i
  apply BesselPotentialSpace.ext
  simp only [nativeBesselPiInclusion_apply,nativeBesselInclusion_toDistr,
    nativeBesselMatrixPerturbationZero_toDistr,nativeBesselMatrixPerturbationOne_toDistr]

theorem nativeBesselMatrixPerturbationZero_norm_le (u : ι → H^{0}(V,W)) :
    ‖nativeBesselMatrixPerturbationZero sigma eps hsigma heps K C hK hC hsy hep u‖ ≤
      (nativeBesselMatrixSize ι κ * K * C) * ‖u‖ := by
  have ht (i j : ι) (k : κ) :
      ‖nativeBesselFourierOperator 0 (sigma i j k) (hsigma i j k) K hK (hsy i j k)
        (nativeBesselPhysicalOperatorZero (eps i j k) (heps i j k) C hC (hep i j k) (u j))‖ ≤
        K * C * ‖u‖ := by
    apply (nativeBesselFourierValue_norm_le 0 (sigma i j k) (hsigma i j k)
      K hK (hsy i j k) _).trans
    calc
      _ ≤ K * (C * ‖u j‖) := mul_le_mul_of_nonneg_left
        (nativeBesselPhysicalValueZero_norm_le (eps i j k) (heps i j k)
          C hC (hep i j k) (u j)) hK
      _ ≤ K * (C * ‖u‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) hC) hK
      _ = _ := by ring
  apply (pi_norm_le_iff_of_nonneg (by
    exact mul_nonneg (mul_nonneg (mul_nonneg nativeBesselMatrixSize_nonneg hK) hC)
      (norm_nonneg u))).2
  intro i
  simp only [nativeBesselMatrixPerturbationZero,ContinuousLinearMap.pi_apply,
    sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  change ‖∑ j, ∑ k, nativeBesselFourierOperator 0 (sigma i j k) (hsigma i j k)
    K hK (hsy i j k) (nativeBesselPhysicalOperatorZero (eps i j k) (heps i j k)
      C hC (hep i j k) (u j))‖ ≤ _
  calc
    _ ≤ ∑ j, ∑ k, ‖nativeBesselFourierOperator 0 (sigma i j k) (hsigma i j k)
        K hK (hsy i j k) (nativeBesselPhysicalOperatorZero (eps i j k) (heps i j k)
          C hC (hep i j k) (u j))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j : ι, ∑ k : κ, K*C*‖u‖ :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ht i j k
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nativeBesselMatrixSize]; ring

/-- The same finite operator has a small amplitude in H¹ and a
separate, arbitrary finite lower-order cost. -/
theorem nativeBesselMatrixPerturbationOne_norm_le (u : ι → H^{1}(V,W)) :
    ‖nativeBesselMatrixPerturbationOne b sigma eps hsigma heps K C hK hC hsy hep B hB hgrad u‖ ≤
      (nativeBesselMatrixSize ι κ * K * nativeBesselMultiplierAmplitudeConstant δ * C) * ‖u‖ +
      (nativeBesselMatrixSize ι κ * K * nativeBesselMultiplierGradientConstant B) *
        ‖nativeBesselPiInclusion u‖ := by
  let A : ℝ := nativeBesselMultiplierAmplitudeConstant δ
  let D : ℝ := nativeBesselMultiplierGradientConstant B
  have hA : 0 ≤ A := nativeBesselMultiplierAmplitudeConstant_nonneg
  have hD : 0 ≤ D := nativeBesselMultiplierGradientConstant_nonneg B hB
  have ht (i j : ι) (k : κ) :
      ‖nativeBesselFourierOperator 1 (sigma i j k) (hsigma i j k) K hK (hsy i j k)
        (nativeBesselPhysicalOperatorOne b (eps i j k) (heps i j k) C hC (hep i j k)
          B hB (hgrad i j k) (u j))‖ ≤
      K * (A*C*‖u‖ + D*‖nativeBesselPiInclusion u‖) := by
    apply (nativeBesselFourierValue_norm_le 1 (sigma i j k) (hsigma i j k)
      K hK (hsy i j k) _).trans
    apply mul_le_mul_of_nonneg_left _ hK
    apply (nativeBesselPhysicalValueOne_twoLevel_norm_le b (eps i j k) (heps i j k)
      C hC (hep i j k) B hB (hgrad i j k) (u j)).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (mul_nonneg hA hC))
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (nativeBesselPiInclusion u) j) hD)
  apply (pi_norm_le_iff_of_nonneg (by
    change 0 ≤ (nativeBesselMatrixSize ι κ*K*A*C)*‖u‖ +
      (nativeBesselMatrixSize ι κ*K*D)*‖nativeBesselPiInclusion u‖
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg nativeBesselMatrixSize_nonneg hK) hA) hC)
        (norm_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg nativeBesselMatrixSize_nonneg hK) hD)
        (norm_nonneg _)))).2
  intro i
  simp only [nativeBesselMatrixPerturbationOne,ContinuousLinearMap.pi_apply,
    sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  change ‖∑ j, ∑ k, nativeBesselFourierOperator 1 (sigma i j k) (hsigma i j k)
    K hK (hsy i j k) (nativeBesselPhysicalOperatorOne b (eps i j k) (heps i j k)
      C hC (hep i j k) B hB (hgrad i j k) (u j))‖ ≤ _
  calc
    _ ≤ ∑ j, ∑ k, ‖nativeBesselFourierOperator 1 (sigma i j k) (hsigma i j k)
        K hK (hsy i j k) (nativeBesselPhysicalOperatorOne b (eps i j k) (heps i j k)
          C hC (hep i j k) B hB (hgrad i j k) (u j))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j : ι, ∑ k : κ, K * (A*C*‖u‖ + D*‖nativeBesselPiInclusion u‖) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ht i j k
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nativeBesselMatrixSize]
      dsimp only [A,D]
      ring

include hsigma heps hK hC hsy hep hB hgrad in
/-- This explicitly specified variable-coefficient Fourier equation
gains one order for its SAME weak solution. The smallness assumptions
concern only coefficient amplitudes; all coefficient gradients are
allowed arbitrary uniform finite bounds. -/
theorem nativeBesselMatrixPerturbation_regularizes
    (hsmall₀ : nativeBesselMatrixSize ι κ * K * C < 1)
    (hsmall₁ : nativeBesselMatrixSize ι κ * K * nativeBesselMultiplierAmplitudeConstant δ * C < 1)
    (f : ι → H^{1}(V,W)) (u : ι → H^{0}(V,W))
    (hu : ∀ i, (u i).toDistr =
      (∑ j, ∑ k, fourierMultiplierCLM W (sigma i j k)
        (smulLeftCLM W (eps i j k) (u j).toDistr)) + (f i).toDistr) :
    ∃ v : ι → H^{1}(V,W), ∀ i, (v i).toDistr = (u i).toDistr := by
  let T₀ : (ι → H^{0}(V,W)) →L[ℂ] (ι → H^{0}(V,W)) :=
    nativeBesselMatrixPerturbationZero sigma eps hsigma heps K C hK hC hsy hep
  let T₁ : (ι → H^{1}(V,W)) →L[ℂ] (ι → H^{1}(V,W)) :=
    nativeBesselMatrixPerturbationOne b sigma eps hsigma heps K C hK hC hsy hep B hB hgrad
  have heq : u = T₀ u + nativeBesselPiInclusion f := by
    funext i
    apply BesselPotentialSpace.ext
    simpa only [Pi.add_apply,BesselPotentialSpace.toDistr_add,
      nativeBesselMatrixPerturbationZero_toDistr,nativeBesselPiInclusion_apply,
      nativeBesselInclusion_toDistr,T₀] using hu i
  obtain ⟨v,hv,hfix⟩ := nativeTwoLevelNeumann_regularizes nativeBesselPiInclusion T₀ T₁
    (nativeBesselMatrixPerturbation_inclusion b sigma eps hsigma heps K C hK hC hsy hep B hB hgrad)
    (nativeBesselMatrixSize ι κ*K*nativeBesselMultiplierAmplitudeConstant δ*C)
    (nativeBesselMatrixSize ι κ*K*C)
    (nativeBesselMatrixSize ι κ*K*nativeBesselMultiplierGradientConstant B)
    (mul_nonneg (mul_nonneg (mul_nonneg nativeBesselMatrixSize_nonneg hK)
      nativeBesselMultiplierAmplitudeConstant_nonneg) hC)
    (mul_nonneg (mul_nonneg nativeBesselMatrixSize_nonneg hK) hC)
    (mul_nonneg (mul_nonneg nativeBesselMatrixSize_nonneg hK)
      (nativeBesselMultiplierGradientConstant_nonneg B hB))
    hsmall₁ hsmall₀
    (nativeBesselMatrixPerturbationZero_norm_le sigma eps hsigma heps K C hK hC hsy hep)
    (nativeBesselMatrixPerturbationOne_norm_le b sigma eps hsigma heps K C hK hC hsy hep B hB hgrad)
    f u heq
  refine ⟨v,fun i => ?_⟩
  simpa only [nativeBesselPiInclusion_apply,nativeBesselInclusion_toDistr] using
    congrArg BesselPotentialSpace.toDistr (congrFun hv i)

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

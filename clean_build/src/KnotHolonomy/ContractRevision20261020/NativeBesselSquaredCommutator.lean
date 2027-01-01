import KnotHolonomy.ContractRevision20261020.NativeBesselPhysicalMultiplierOne

/-! The actual order-two Bessel potential and a genuine compact smooth
physical coefficient. Its commutator contains exactly the first and
second derivatives of that same coefficient. Consequently it has H¹
regularity on the SAME H² distribution, without requiring small
coefficient derivatives or replacing the distribution by another object. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution FourierTransform
open scoped Topology ContDiff BesselPotentialSpace SchwartzMap LineDeriv Laplacian BigOperators Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open LineDeriv

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {ι : Type*} [Fintype ι]

/-- The genuine Bessel potential commutes with every actual constant
directional derivative, with the pinned Fourier normalization retained. -/
theorem nativeBesselPotential_lineDeriv_comm (s : ℝ) (m : V) (u : 𝓢'(V,W)) :
    besselPotential V W s (∂_{m} u) = ∂_{m} (besselPotential V W s u) := by
  have hm : (fun x : V => ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hs : (fun x : V => (((1+‖x‖^2)^(s/2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  simp only [besselPotential,lineDeriv_eq_fourierMultiplierCLM,map_smul]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hm hs,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hs hm]
  rw [mul_comm (fun x : V => ((inner ℝ x m : ℝ) : ℂ))
    (fun x : V => (((1+‖x‖^2)^(s/2) : ℝ) : ℂ))]

theorem nativeBesselPotential_two_eq_complex (u : 𝓢'(V,W)) :
    besselPotential V W 2 u = u-nativeBesselLaplacianFactor • Δ u := by
  simpa only [nativeBesselLaplacianFactor,Complex.coe_smul] using
    nativeBesselPotential_two_eq u

/-- The second product rule is an identity of the actual tempered
distributions, with both occurrences of the first derivative present. -/
theorem nativeDistribution_smulLeft_second_directional
    (g : V → ℂ) (hg : g.HasTemperateGrowth) (m : V) (u : 𝓢'(V,W)) :
    ∂_{m} (∂_{m} (smulLeftCLM W g u)) =
      smulLeftCLM W g (∂_{m} (∂_{m} u)) +
        ((2 : ℂ) • smulLeftCLM W (fun x => fderiv ℝ g x m) (∂_{m} u) +
          smulLeftCLM W (fun x => fderiv ℝ (fun y => fderiv ℝ g y m) x m) u) := by
  rw [nativeDistribution_smulLeft_directional g hg m u,lineDerivOp_add,
    nativeDistribution_smulLeft_directional g hg m (∂_{m} u),
    nativeDistribution_smulLeft_directional (fun x => fderiv ℝ g x m)
      (nativeTemperate_directional g hg m) m u,two_smul]
  abel

def nativeBesselTwoCoefficientCommutator (b : OrthonormalBasis ι ℝ V)
    (g : V → ℂ) (u : 𝓢'(V,W)) : 𝓢'(V,W) :=
  -(nativeBesselLaplacianFactor • ∑ i,
    ((2 : ℂ) • smulLeftCLM W (fun x => fderiv ℝ g x (b i)) (∂_{b i} u) +
      smulLeftCLM W
        (fun x => fderiv ℝ (fun y => fderiv ℝ g y (b i)) x (b i)) u))

/-- Exact commutation formula. The correction is retained as its
explicit differential expression on the SAME u. -/
theorem nativeBesselPotential_two_smulLeft
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (u : 𝓢'(V,W)) :
    besselPotential V W 2 (smulLeftCLM W g u) =
      smulLeftCLM W g (besselPotential V W 2 u) +
        nativeBesselTwoCoefficientCommutator b g u := by
  have hLap : Δ (smulLeftCLM W g u) = smulLeftCLM W g (Δ u) +
      ∑ i, ((2 : ℂ) • smulLeftCLM W (fun x => fderiv ℝ g x (b i)) (∂_{b i} u) +
        smulLeftCLM W
          (fun x => fderiv ℝ (fun y => fderiv ℝ g y (b i)) x (b i)) u) := by
    rw [TemperedDistribution.laplacian_eq_sum b,TemperedDistribution.laplacian_eq_sum b,map_sum]
    simp only [nativeDistribution_smulLeft_second_directional g hg,
      Finset.sum_add_distrib]
  rw [nativeBesselPotential_two_eq_complex,nativeBesselPotential_two_eq_complex,hLap]
  simp only [map_sub,map_smul,smul_add,nativeBesselTwoCoefficientCommutator]
  abel

/-- Compact smooth multiplication preserves H¹ by the proved genuine
product rule. The amplitude and gradient bounds are obtained from the
same compact coefficient itself. -/
theorem nativeCompactSmooth_smulLeft_memSobolev_one
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (u : 𝓢'(V,W)) (hu : MemSobolev 1 2 u) :
    MemSobolev 1 2 (smulLeftCLM W g u) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨D,hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hg.continuous_fderiv (by simp))
  have hgrad (i : ι) (x : V) : ‖fderiv ℝ g x (b i)‖ ≤ D*‖b i‖ :=
    ((fderiv ℝ g x).le_opNorm (b i)).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))
  let v : H^{1}(V,W) := nativeBesselPhysicalValueOne b g
    (hc.hasTemperateGrowth hg) C hC (fun i => D*‖b i‖) hgrad hu.toBesselPotentialSpace
  have hv := v.memSobolev_toDistr
  simpa only [v,nativeBesselPhysicalValueOne_toDistr,
    MemSobolev.toBesselPotentialSpace_toDistr] using hv

/-- The actual commutator of BP² with a compact smooth coefficient is
one order lower: the SAME H² input gives its explicit correction in H¹. -/
theorem nativeBesselTwoCoefficientCommutator_memSobolev_one
    (b : OrthonormalBasis ι ℝ V) (g : V → ℂ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (u : 𝓢'(V,W)) (hu : MemSobolev 2 2 u) :
    MemSobolev 1 2 (nativeBesselTwoCoefficientCommutator b g u) := by
  have hu1 : MemSobolev 1 2 u := hu.mono (by norm_num)
  have hterm (i : ι) : MemSobolev 1 2
      ((2 : ℂ) • smulLeftCLM W (fun x => fderiv ℝ g x (b i)) (∂_{b i} u) +
        smulLeftCLM W
          (fun x => fderiv ℝ (fun y => fderiv ℝ g y (b i)) x (b i)) u) := by
    let dg : V → ℂ := fun x => fderiv ℝ g x (b i)
    have hdg : ContDiff ℝ ∞ dg :=
      (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have hdc : HasCompactSupport dg := hc.fderiv_apply (𝕜 := ℝ) (b i)
    have hdu : MemSobolev 1 2 (∂_{b i} u) := by
      simpa only [show (2 : ℝ)-1 = 1 by norm_num] using hu.lineDerivOp (m := b i)
    exact ((nativeCompactSmooth_smulLeft_memSobolev_one b dg hdg hdc
      (∂_{b i} u) hdu).smul 2).add
      (nativeCompactSmooth_smulLeft_memSobolev_one b
        (fun x => fderiv ℝ dg x (b i))
        ((hdg.fderiv_right (by simp)).clm_apply contDiff_const)
        (hdc.fderiv_apply (𝕜 := ℝ) (b i)) u hu1)
  have hsum := nativeSobolev_finsetSum Finset.univ 1
    (fun i => (2 : ℂ) • smulLeftCLM W (fun x => fderiv ℝ g x (b i)) (∂_{b i} u) +
      smulLeftCLM W
        (fun x => fderiv ℝ (fun y => fderiv ℝ g y (b i)) x (b i)) u)
    (fun i _ => hterm i)
  exact (hsum.smul nativeBesselLaplacianFactor).neg

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

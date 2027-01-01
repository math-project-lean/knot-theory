import KnotHolonomy.ContractRevision20261020.NativeFourierSobolevContinuity
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
Finite C1 representative in dimension three, used only for the actual
boundary scalar weak-equation route. The same-distribution Fourier pairing
is reused; the dimension threshold is checked at 3 < 6. No smoothness of
an actual kernel member is assumed. SOURCE DRAFT until kernel-on receipt.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory FourierTransform TemperedDistribution
open scoped Topology ContDiff SchwartzMap BoundedContinuousFunction

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryFiniteC1
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

private theorem weighted_L1_of_distribution
    (v w : Lp ℂ 1 (volume : Measure (Model 3))) (a : Model 3 → ℂ)
    (ha : a.HasTemperateGrowth)
    (heq : smulLeftCLM ℂ a (v : 𝓢'(Model 3,ℂ)) = (w : 𝓢'(Model 3,ℂ))) :
    Integrable (fun x => a x*v x) volume := by
  have hlocal : LocallyIntegrable (fun x => a x*v x) volume :=
    LocallyIntegrable.continuous_mul ha.1.continuous
      (L1.integrable_coeFn v).locallyIntegrable
  have hae : (fun x => a x*v x) =ᵐ[volume] w := by
    apply ae_eq_of_integral_contDiff_smul_eq hlocal (L1.integrable_coeFn w).locallyIntegrable
    intro test htest hcompact
    have hc : HasCompactSupport (Complex.ofRealCLM ∘ test) := hcompact.comp_left rfl
    have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ test) := by fun_prop
    let t : 𝓢(Model 3,ℂ) := hc.toSchwartzMap hd
    calc
      (∫ x, test x • (a x*v x)) =
          (smulLeftCLM ℂ a (v : 𝓢'(Model 3,ℂ))) t := by
        rw [smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards with x
        simp [t,ha,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm]
      _ = (w : 𝓢'(Model 3,ℂ)) t := congrArg (fun T => T t) heq
      _ = ∫ x, test x • w x := by simp [t]
  exact (L1.integrable_coeFn w).congr hae.symm

/-- Moments through order one of the SAME L1 Fourier representative is
integrable. No differentiability of the rough original function is used. -/
private theorem H5_fourier_moments
    (u : 𝓢'(Model 3,ℂ))
    (hu : MemSobolev 5 2 u)
    (v : Lp ℂ 1 (volume : Measure (Model 3))) (hv : 𝓕 u = v) :
    ∀ n : ℕ, n ≤ 1 → Integrable (fun x => ‖x‖^n*‖v x‖) volume := by
  intro n hn
  have horder : 2*(n : ℝ)+3 ≤ 5 := by exact_mod_cast (by omega : 2*n+3 ≤ 5)
  have hb : MemSobolev 3 2 (besselPotential (Model 3) ℂ (2*(n : ℝ)) u) :=
    memSobolev_besselPotential_iff.mpr (hu.mono horder)
  obtain ⟨w,hw⟩ := hb.fourier_memL1 (by norm_num)
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,hv] at hw
  have ha : (fun x : Model 3 => Complex.ofReal ((1+‖x‖^2)^n)).HasTemperateGrowth := by
    fun_prop
  have hi : Integrable (fun x : Model 3 =>
      Complex.ofReal ((1+‖x‖^2)^n)*v x) volume := by
    apply weighted_L1_of_distribution v w _ ha
    have hncast : (2*(n : ℝ))/2 = (n : ℝ) := by ring
    simpa only [hncast,Real.rpow_natCast] using hw
  have hinorm : Integrable (fun x : Model 3 => (1+‖x‖^2)^n*‖v x‖) volume := by
    have hnorm : (fun x : Model 3 => ‖Complex.ofReal ((1+‖x‖^2)^n)*v x‖) =
        (fun x : Model 3 => (1+‖x‖^2)^n*‖v x‖) := by
      funext x
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hnorm ▸ hi.norm
  apply hinorm.mono'
    (((continuous_norm.pow n).aestronglyMeasurable).mul (Lp.memLp v).aestronglyMeasurable.norm)
  filter_upwards with x
  change ‖‖x‖^n * ‖v x‖‖ ≤ (1+‖x‖^2)^n * ‖v x‖
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) n) (norm_nonneg (v x)))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  nlinarith [sq_nonneg (‖x‖-(1/2 : ℝ))]

/-- A real C1 representative of exactly the same distribution. Only the
finite order needed for the boundary weak-parallel route is asserted. -/
theorem real_H5_exists_C1
    (f : Model 3 → ℝ)
    (hf : MemLp (fun x => (f x : ℂ)) 2 volume)
    (hs : MemSobolev 5 2
      (hf.toLp (fun x => (f x : ℂ)) : 𝓢'(Model 3,ℂ))) :
    ∃ g : Model 3 → ℝ, ContDiff ℝ 1 g ∧ f =ᵐ[volume] g := by
  let u : 𝓢'(Model 3,ℂ) := hf.toLp (fun x => (f x : ℂ))
  have hs3 : MemSobolev 3 2 u := hs.mono (by norm_num)
  obtain ⟨v,hv⟩ := hs3.fourier_memL1 (by norm_num)
  have hm := H5_fourier_moments u hs v hv
  have hFourier : ContDiff ℝ (1 : ℕ∞) (𝓕⁻ (v : Model 3 → ℂ)) := by
    change ContDiff ℝ (1 : ℕ∞)
      (VectorFourier.fourierIntegral 𝐞 volume (-innerSL ℝ).toLinearMap₁₂
        (v : Model 3 → ℂ))
    apply VectorFourier.contDiff_fourierIntegral
    intro n hn
    exact hm n (by exact_mod_cast hn)
  let G : Model 3 →ᵇ ℂ := Real.Lp.fourierTransformInv v
  have hG : ContDiff ℝ 1 (fun x => G x) := by
    simpa [G,Real.Lp.coe_fourierTransformInv] using hFourier
  have hdist : u = 𝓕⁻ (v : 𝓢'(Model 3,ℂ)) := by
    rw [← hv,fourierInv_fourier_eq]
  have hAE : (hf.toLp (fun x => (f x : ℂ)) : Model 3 → ℂ) =ᵐ[volume] G := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) G.continuous.locallyIntegrable
    intro test htest hcompact
    have hc : HasCompactSupport (Complex.ofRealCLM ∘ test) := hcompact.comp_left rfl
    have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ test) := by fun_prop
    let t : 𝓢(Model 3,ℂ) := hc.toSchwartzMap hd
    calc
      (∫ x, test x • hf.toLp (fun x => (f x : ℂ)) x) = u t := by simp [u,t]
      _ = (𝓕⁻ (v : 𝓢'(Model 3,ℂ))) t := congrArg (fun T => T t) hdist
      _ = ∫ x, test x • G x := by
        rw [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,
          ← nativeInverseFourier_L1_testPairing v t]
        simp [t,G]
  refine ⟨fun x => (G x).re,Complex.reCLM.contDiff.comp hG,?_⟩
  filter_upwards [hf.coeFn_toLp.symm.trans hAE] with x hx
  simpa only [Complex.ofReal_re] using congrArg Complex.re hx

#print axioms real_H5_exists_C1
end KnotHolonomy.ContractRevision20261031.ActualBoundaryFiniteC1
end

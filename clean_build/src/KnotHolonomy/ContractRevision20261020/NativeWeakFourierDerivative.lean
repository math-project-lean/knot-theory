import KnotHolonomy.ContractRevision20261020.NativeScalarWeakLocalization
import Mathlib.Analysis.Distribution.TemperedDistribution

/-! Actual localized weak scalar derivatives as derivatives of the SAME
L² function in tempered distributions. The original compact cutoff itself
makes every smooth test admissible; no density limit or additional
regularity of the native function is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

/-- The cutoff itself gives compact support to the tested product, so the
same genuine weak derivative identity holds for every smooth test. -/
theorem nativeLocalWeakDirectional_cutoff_allSmooth_test_identity
    (U : Set (Model n)) (f df : Model n → ℝ) (v : Model n)
    (hf : LocallyL2 U f) (hdf : LocallyL2 U df)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df z * test z) = -(∫ z, f z * fderiv ℝ test z v))
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hcompact : HasCompactSupport psi) (hsub : tsupport psi ⊆ U)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test) :
    (∫ z, (psi z * df z + fderiv ℝ psi z v * f z) * test z) =
      -(∫ z, (psi z * f z) * fderiv ℝ test z v) := by
  have hDpsi : Continuous (fun z => fderiv ℝ psi z v) :=
    (hpsi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDtest : Continuous (fun z => fderiv ℝ test z v) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI1 : Integrable (fun z => df z * (psi z * test z)) :=
    nativeLocalL2_testPairing_integrable U df hdf (tsupport psi) hcompact hsub
      (fun z => psi z * test z) (hpsi.continuous.mul htest.continuous).continuousOn
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
  have hI2 : Integrable (fun z => f z * (fderiv ℝ psi z v * test z)) :=
    nativeLocalL2_testPairing_integrable U f hf (tsupport psi) hcompact hsub
      (fun z => fderiv ℝ psi z v * test z) (hDpsi.mul htest.continuous).continuousOn
      (fun z hz => by rw [fderiv_of_notMem_tsupport ℝ hz]; simp only [zero_apply, zero_mul])
  have hI3 : Integrable (fun z => f z * (psi z * fderiv ℝ test z v)) :=
    nativeLocalL2_testPairing_integrable U f hf (tsupport psi) hcompact hsub
      (fun z => psi z * fderiv ℝ test z v) (hpsi.continuous.mul hDtest).continuousOn
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
  have hprod := hweak (psi * test) (hpsi.mul htest) hcompact.mul_right
    (tsupport_mul_subset_left.trans hsub)
  have hderivative : (fun z => f z * fderiv ℝ (psi * test) z v) =
      (fun z => f z * (psi z * fderiv ℝ test z v) +
        f z * (fderiv ℝ psi z v * test z)) := by
    funext z
    rw [fderiv_mul (hpsi.differentiable (by simp) z) (htest.differentiable (by simp) z)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Pi.add_apply]
    ring
  rw [hderivative, integral_add hI3 hI2] at hprod
  have hleft : (fun z => (psi z * df z + fderiv ℝ psi z v * f z) * test z) =
      (fun z => df z * (psi z * test z) + f z * (fderiv ℝ psi z v * test z)) := by
    funext z
    ring
  calc
    _ = (∫ z, df z * (psi z * test z)) +
        (∫ z, f z * (fderiv ℝ psi z v * test z)) := by
      rw [hleft, integral_add hI1 hI2]
    _ = -(∫ z, f z * (psi z * fderiv ℝ test z v)) := by
      change (∫ z, df z * (psi z * test z)) = _ at hprod
      linarith
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by ring)

/-- The actual complexification of a real L² function, with the canonical
Lp embedding into tempered distributions. This retains its original a.e.
class and makes no Fourier Sobolev membership assumption. -/
def nativeRealL2Distribution (f : Model n → ℝ) (hf : MemLp f 2 volume) :
    𝓢'(Model n,ℂ) :=
  let hfc : MemLp (fun z => (f z : ℂ)) 2 volume := hf.ofReal
  (hfc.toLp (fun z => (f z : ℂ)) : 𝓢'(Model n,ℂ))

/-- Every Schwartz pairing is the integral of that same real function's
literal complexification. -/
theorem nativeRealL2Distribution_apply (f : Model n → ℝ)
    (hf : MemLp f 2 volume) (test : 𝓢(Model n,ℂ)) :
    nativeRealL2Distribution f hf test = ∫ z, test z*(f z : ℂ) := by
  have hfc : MemLp (fun z => (f z : ℂ)) 2 volume := hf.ofReal
  change (hfc.toLp (fun z => (f z : ℂ)) : 𝓢'(Model n,ℂ)) test = _
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hfc.coeFn_toLp] with z hz
  rw [hz]
  rfl

/-- Actual a.e. equality of the original real functions yields equality
of their actual tempered distributions. -/
theorem nativeRealL2Distribution_ae_congr (f g : Model n → ℝ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : f =ᵐ[volume] g) :
    nativeRealL2Distribution f hf = nativeRealL2Distribution g hg := by
  ext test
  rw [nativeRealL2Distribution_apply, nativeRealL2Distribution_apply]
  apply integral_congr_ae
  filter_upwards [hfg] with z hz
  rw [hz]

/-- Genuine real weak test identities identify the actual derivative in
tempered distributions. Real and imaginary parts of every Schwartz test
are treated by the given identity, and both complex pairings are L¹. -/
theorem nativeRealL2Distribution_lineDeriv
    (f df : Model n → ℝ) (v : Model n)
    (hf : MemLp f 2 volume) (hdf : MemLp df 2 volume)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test →
      (∫ z, df z*test z) = -(∫ z, f z*fderiv ℝ test z v)) :
    ∂_{v} (nativeRealL2Distribution f hf) = nativeRealL2Distribution df hdf := by
  ext test
  have hfc : MemLp (fun z => (f z : ℂ)) 2 volume := hf.ofReal
  have hdfc : MemLp (fun z => (df z : ℂ)) 2 volume := hdf.ofReal
  have hI1 : Integrable (fun z => test z*(df z : ℂ)) := by
    convert (test.memLp 2 (volume : Measure (Model n))).integrable_mul hdfc using 1 <;> rfl
  have hI2 : Integrable (fun z => (∂_{v} test) z*(f z : ℂ)) := by
    convert ((∂_{v} test).memLp 2 (volume : Measure (Model n))).integrable_mul hfc using 1 <;> rfl
  have hRe (z : Model n) :
      fderiv ℝ (fun y => (test y).re) z v = ((∂_{v} test) z).re := by
    have h : HasFDerivAt (fun y => (test y).re)
        (Complex.reCLM.comp (fderiv ℝ test z)) z :=
      Complex.reCLM.hasFDerivAt.comp z (test.hasFDerivAt z)
    simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
      using congrArg (fun L : Model n →L[ℝ] ℝ => L v) h.fderiv
  have hIm (z : Model n) :
      fderiv ℝ (fun y => (test y).im) z v = ((∂_{v} test) z).im := by
    have h : HasFDerivAt (fun y => (test y).im)
        (Complex.imCLM.comp (fderiv ℝ test z)) z :=
      Complex.imCLM.hasFDerivAt.comp z (test.hasFDerivAt z)
    simpa only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
      using congrArg (fun L : Model n →L[ℝ] ℝ => L v) h.fderiv
  have hreal := hweak (fun z => (test z).re)
    (by simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.contDiff.comp (test.smooth ⊤))
  have himag := hweak (fun z => (test z).im)
    (by simpa only [Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.contDiff.comp (test.smooth ⊤))
  simp_rw [hRe] at hreal
  simp_rw [hIm] at himag
  have hcomplex : (∫ z, test z*(df z : ℂ)) =
      -(∫ z, (∂_{v} test) z*(f z : ℂ)) := by
    apply Complex.ext
    · have h1 := integral_re hI1
      have h2 := integral_re hI2
      simp only [RCLike.re_eq_complex_re] at h1 h2
      rw [Complex.neg_re, ← h1, ← h2]
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, mul_comm] using hreal
    · have h1 := integral_im hI1
      have h2 := integral_im hI2
      simp only [RCLike.im_eq_complex_im] at h1 h2
      rw [Complex.neg_im, ← h1, ← h2]
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, zero_add, add_zero, mul_comm] using himag
  rw [TemperedDistribution.lineDerivOp_apply_apply,
    nativeRealL2Distribution_apply, nativeRealL2Distribution_apply]
  change (∫ z, -((∂_{v} test) z)*(f z : ℂ)) = _
  simpa only [neg_mul, integral_neg] using hcomplex.symm

/-- The SAME actual localized weak coefficient and corrected partial
produce the exact derivative of its L² tempered distribution. -/
theorem nativeLocalWeakDirectional_cutoff_distribution
    (U : Set (Model n)) (f df : Model n → ℝ) (v : Model n)
    (hf : LocallyL2 U f) (hdf : LocallyL2 U df)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df z*test z) = -(∫ z, f z*fderiv ℝ test z v))
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hcompact : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) :
    let hLp := nativeLocalWeakDirectional_cutoff_memLp U f df v hf hdf
      psi hpsi hcompact hsub
    ∂_{v} (nativeRealL2Distribution (fun z => psi z*f z) hLp.1) =
      nativeRealL2Distribution (fun z => psi z*df z+fderiv ℝ psi z v*f z) hLp.2 := by
  dsimp only
  apply nativeRealL2Distribution_lineDeriv
  intro test htest
  exact nativeLocalWeakDirectional_cutoff_allSmooth_test_identity U f df v hf hdf hweak
    psi hpsi hcompact hsub test htest

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

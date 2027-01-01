import KnotHolonomy.ContractRevision20261020.NativeRealL2DistributionAlgebra

/-! Finite systems of genuine real weak test identities become exactly
the corresponding sum of derivatives of the SAME L² distributions.
The real and imaginary parts of every actual Schwartz test are handled
with the original integral identities. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ}

theorem nativeRealL2Distribution_apply_re
    (f : Model n → ℝ) (hf : MemLp f 2 volume) (test : 𝓢(Model n,ℂ)) :
    (nativeRealL2Distribution f hf test).re = ∫ z, f z*(test z).re := by
  have hfc : MemLp (fun z => (f z : ℂ)) 2 volume := hf.ofReal
  have hI : Integrable (fun z => test z*(f z : ℂ)) := by
    convert (test.memLp 2 (volume : Measure (Model n))).integrable_mul hfc using 1 <;> rfl
  have h := integral_re hI
  simp only [RCLike.re_eq_complex_re] at h
  rw [nativeRealL2Distribution_apply,← h]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring

theorem nativeRealL2Distribution_apply_im
    (f : Model n → ℝ) (hf : MemLp f 2 volume) (test : 𝓢(Model n,ℂ)) :
    (nativeRealL2Distribution f hf test).im = ∫ z, f z*(test z).im := by
  have hfc : MemLp (fun z => (f z : ℂ)) 2 volume := hf.ofReal
  have hI : Integrable (fun z => test z*(f z : ℂ)) := by
    convert (test.memLp 2 (volume : Measure (Model n))).integrable_mul hfc using 1 <;> rfl
  have h := integral_im hI
  simp only [RCLike.im_eq_complex_im] at h
  rw [nativeRealL2Distribution_apply,← h]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    ring

theorem nativeSchwartz_fderiv_re (test : 𝓢(Model n,ℂ)) (z v : Model n) :
    fderiv ℝ (fun y => (test y).re) z v = ((∂_{v} test) z).re := by
  have h : HasFDerivAt (fun y => (test y).re)
      (Complex.reCLM.comp (fderiv ℝ test z)) z :=
    Complex.reCLM.hasFDerivAt.comp z (test.hasFDerivAt z)
  simpa only [ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv] using
    congrArg (fun L : Model n →L[ℝ] ℝ => L v) h.fderiv

theorem nativeSchwartz_fderiv_im (test : 𝓢(Model n,ℂ)) (z v : Model n) :
    fderiv ℝ (fun y => (test y).im) z v = ((∂_{v} test) z).im := by
  have h : HasFDerivAt (fun y => (test y).im)
      (Complex.imCLM.comp (fderiv ℝ test z)) z :=
    Complex.imCLM.hasFDerivAt.comp z (test.hasFDerivAt z)
  simpa only [ContinuousLinearMap.comp_apply,Complex.imCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv] using
    congrArg (fun L : Model n →L[ℝ] ℝ => L v) h.fderiv

theorem nativeRealL2Distribution_lineDeriv_apply_re
    (f : Model n → ℝ) (hf : MemLp f 2 volume) (v : Model n) (test : 𝓢(Model n,ℂ)) :
    ((∂_{v} (nativeRealL2Distribution f hf)) test).re =
      -(∫ z, f z*fderiv ℝ (fun y => (test y).re) z v) := by
  rw [TemperedDistribution.lineDerivOp_apply_apply,nativeRealL2Distribution_apply_re]
  simp only [SchwartzMap.neg_apply,Complex.neg_re,mul_neg,integral_neg,
    nativeSchwartz_fderiv_re]

theorem nativeRealL2Distribution_lineDeriv_apply_im
    (f : Model n → ℝ) (hf : MemLp f 2 volume) (v : Model n) (test : 𝓢(Model n,ℂ)) :
    ((∂_{v} (nativeRealL2Distribution f hf)) test).im =
      -(∫ z, f z*fderiv ℝ (fun y => (test y).im) z v) := by
  rw [TemperedDistribution.lineDerivOp_apply_apply,nativeRealL2Distribution_apply_im]
  simp only [SchwartzMap.neg_apply,Complex.neg_im,mul_neg,integral_neg,
    nativeSchwartz_fderiv_im]

/-- An actual finite first-order system, identified by all genuine
smooth real tests, is the SAME sum of distributional derivatives. -/
theorem nativeRealL2Distribution_sum_lineDeriv
    {ι : Type*} [Fintype ι] (f : ι → Model n → ℝ) (v : ι → Model n) (g : Model n → ℝ)
    (hf : ∀ i, MemLp (f i) 2 volume) (hg : MemLp g 2 volume)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test →
      (∑ i, -(∫ z, f i z*fderiv ℝ test z (v i))) = ∫ z, g z*test z) :
    (∑ i, ∂_{v i} (nativeRealL2Distribution (f i) (hf i))) =
      nativeRealL2Distribution g hg := by
  ext test
  simp only [sum_apply]
  change (∑ i, (∂_{v i} (nativeRealL2Distribution (f i) (hf i))) test) =
    nativeRealL2Distribution g hg test
  apply Complex.ext
  · change Complex.reCLM (∑ i, (∂_{v i} (nativeRealL2Distribution (f i) (hf i))) test) =
      Complex.reCLM (nativeRealL2Distribution g hg test)
    rw [map_sum]
    simp only [Complex.reCLM_apply,nativeRealL2Distribution_lineDeriv_apply_re,
      nativeRealL2Distribution_apply_re]
    exact hweak (fun z => (test z).re)
      (by simpa only [Function.comp_def,Complex.reCLM_apply] using
        Complex.reCLM.contDiff.comp (test.smooth ⊤))
  · change Complex.imCLM (∑ i, (∂_{v i} (nativeRealL2Distribution (f i) (hf i))) test) =
      Complex.imCLM (nativeRealL2Distribution g hg test)
    rw [map_sum]
    simp only [Complex.imCLM_apply,nativeRealL2Distribution_lineDeriv_apply_im,
      nativeRealL2Distribution_apply_im]
    exact hweak (fun z => (test z).im)
      (by simpa only [Function.comp_def,Complex.imCLM_apply] using
        Complex.imCLM.contDiff.comp (test.smooth ⊤))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

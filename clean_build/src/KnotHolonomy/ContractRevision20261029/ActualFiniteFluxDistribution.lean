import KnotHolonomy.ContractRevision20261020.NativeWeakFourierDerivative

/-! A full finite weak divergence equation identifies the same actual
L2 distributions. No component derivative is assumed to be L2, and the
whole source and every flux term are retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualFiniteFluxDistribution
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem actualRealL2Distribution_divergence
    (flux : ι → Model n → ℝ) (source : Model n → ℝ) (v : ι → Model n)
    (hf : ∀ i, MemLp (flux i) 2 volume) (hs : MemLp source 2 volume)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test →
      (∫ z, source z*test z) = -(∑ i, ∫ z, flux i z*fderiv ℝ test z (v i))) :
    (∑ i, ∂_{v i} (nativeRealL2Distribution (flux i) (hf i))) =
      nativeRealL2Distribution source hs := by
  classical
  ext test
  have hI1 : Integrable (fun z => test z*(source z : ℂ)) := by
    convert (test.memLp 2 (volume : Measure (Model n))).integrable_mul hs.ofReal using 1 <;> rfl
  have hI2 (i : ι) : Integrable (fun z => (∂_{v i} test) z*(flux i z : ℂ)) := by
    convert ((∂_{v i} test).memLp 2 (volume : Measure (Model n))).integrable_mul
      (hf i).ofReal using 1 <;> rfl
  have hRe (i : ι) (z : Model n) :
      fderiv ℝ (fun y => (test y).re) z (v i) = ((∂_{v i} test) z).re := by
    have h : HasFDerivAt (fun y => (test y).re)
        (Complex.reCLM.comp (fderiv ℝ test z)) z :=
      Complex.reCLM.hasFDerivAt.comp z (test.hasFDerivAt z)
    simpa only [ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      congrArg (fun L : Model n →L[ℝ] ℝ => L (v i)) h.fderiv
  have hIm (i : ι) (z : Model n) :
      fderiv ℝ (fun y => (test y).im) z (v i) = ((∂_{v i} test) z).im := by
    have h : HasFDerivAt (fun y => (test y).im)
        (Complex.imCLM.comp (fderiv ℝ test z)) z :=
      Complex.imCLM.hasFDerivAt.comp z (test.hasFDerivAt z)
    simpa only [ContinuousLinearMap.comp_apply,Complex.imCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      congrArg (fun L : Model n →L[ℝ] ℝ => L (v i)) h.fderiv
  have hreal := hweak (fun z => (test z).re)
    (by simpa only [Function.comp_def,Complex.reCLM_apply] using
      Complex.reCLM.contDiff.comp (test.smooth ⊤))
  have himag := hweak (fun z => (test z).im)
    (by simpa only [Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.contDiff.comp (test.smooth ⊤))
  simp_rw [hRe] at hreal
  simp_rw [hIm] at himag
  have hcomplex : (∫ z, test z*(source z : ℂ)) =
      -(∑ i, ∫ z, (∂_{v i} test) z*(flux i z : ℂ)) := by
    apply Complex.ext
    · have h1 := integral_re hI1
      have h2 (i : ι) := integral_re (hI2 i)
      simp only [RCLike.re_eq_complex_re] at h1 h2
      have hsum :
          (∑ i, ∫ z, (∂_{v i} test) z*(flux i z : ℂ)).re =
            ∑ i, (∫ z, (∂_{v i} test) z*(flux i z : ℂ)).re := by
        simpa only [Complex.reCLM_apply] using
          map_sum Complex.reCLM (fun i => ∫ z, (∂_{v i} test) z*(flux i z : ℂ)) Finset.univ
      rw [Complex.neg_re,hsum,← h1]
      simp_rw [← h2]
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,zero_mul,sub_zero,mul_comm] using hreal
    · have h1 := integral_im hI1
      have h2 (i : ι) := integral_im (hI2 i)
      simp only [RCLike.im_eq_complex_im] at h1 h2
      have hsum :
          (∑ i, ∫ z, (∂_{v i} test) z*(flux i z : ℂ)).im =
            ∑ i, (∫ z, (∂_{v i} test) z*(flux i z : ℂ)).im := by
        simpa only [Complex.imCLM_apply] using
          map_sum Complex.imCLM (fun i => ∫ z, (∂_{v i} test) z*(flux i z : ℂ)) Finset.univ
      rw [Complex.neg_im,hsum,← h1]
      simp_rw [← h2]
      simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,zero_mul,zero_add,add_zero,mul_comm] using himag
  simp only [sum_apply,TemperedDistribution.lineDerivOp_apply_apply,
    nativeRealL2Distribution_apply]
  change (∑ i, ∫ z, -((∂_{v i} test) z)*(flux i z : ℂ)) =
    ∫ z, test z*(source z : ℂ)
  simpa only [neg_mul,integral_neg,Finset.sum_neg_distrib] using hcomplex.symm

#print axioms actualRealL2Distribution_divergence
end KnotHolonomy.ContractRevision20261029.ActualFiniteFluxDistribution
end

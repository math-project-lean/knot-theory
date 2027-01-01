import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The actual Fourier Sobolev embedding into bounded continuous
representatives, with equality to the SAME original L² function proved by
compact smooth tests. This is an analytic bridge for localized original
coefficient functions; it does not identify the native jets with Fourier
Sobolev data by definition and does not assert critical H² continuity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform
open scoped Topology ContDiff ENNReal SchwartzMap BoundedContinuousFunction

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The actual inverse Fourier integral of an L¹ function pairs with each
Schwartz test by the original inverse Fourier operator. Both integrability
premises of the Fubini identity are explicitly supplied. -/
theorem nativeInverseFourier_L1_testPairing
    (v : Lp W 1 (volume : Measure V)) (test : 𝓢(V,ℂ)) :
    (∫ x, test x • Real.Lp.fourierTransformInv v x) =
      ∫ x, (𝓕⁻ test) x • v x := by
  have hflip : (-innerₗ V).flip = -innerₗ V := by
    ext x y
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply, real_inner_comm]
  have hinner : Continuous (fun p : V × V => inner ℝ p.1 p.2) :=
    continuous_fst.inner continuous_snd
  have hminus : Continuous (fun p : V × V => (-innerₗ V) p.1 p.2) := by
    convert hinner.neg using 1 <;> rfl
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure V)) (ν := (volume : Measure V))
    (f := (test : V → ℂ)) (g := (v : V → W))
    (L := -innerₗ V) Real.continuous_fourierChar hminus
    test.integrable (L1.integrable_coeFn v)
  rw [hflip] at h
  simp only [Real.Lp.fourierTransformInv_apply, SchwartzMap.fourierInv_coe]
  change (∫ x, test x • VectorFourier.fourierIntegral Real.fourierChar volume
      (-innerₗ V) (v : V → W) x) =
    ∫ x, VectorFourier.fourierIntegral Real.fourierChar volume
      (-innerₗ V) (test : V → ℂ) x • v x
  exact h.symm

/-- Above the actual dimension/2 threshold, an L² function with the
proved Fourier Sobolev property has a bounded continuous representative
equal a.e. to that SAME L² function. -/
theorem nativeSobolev_L2_exists_boundedContinuous
    (s : ℝ) (hs : (Module.finrank ℝ V : ℝ) < 2*s)
    (u : Lp W 2 (volume : Measure V))
    (hu : TemperedDistribution.MemSobolev s 2 (u : 𝓢'(V,W))) :
    ∃ f : V →ᵇ W, (u : V → W) =ᵐ[volume] f := by
  obtain ⟨v,hv⟩ := hu.fourier_memL1 hs
  let f : V →ᵇ W := Real.Lp.fourierTransformInv v
  have hdist : (u : 𝓢'(V,W)) = 𝓕⁻ (v : 𝓢'(V,W)) := by
    rw [← hv, FourierTransform.fourierInv_fourier_eq]
  refine ⟨f,?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num)) f.continuous.locallyIntegrable
  intro test htest hsupp
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ test) := hsupp.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ test) := by fun_prop
  let t : 𝓢(V,ℂ) := hc.toSchwartzMap hd
  calc
    (∫ x, test x • u x) = (u : 𝓢'(V,W)) t := by
      simp [t]
    _ = (𝓕⁻ (v : 𝓢'(V,W))) t := by rw [hdist]
    _ = ∫ x, test x • f x := by
      rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
        ← nativeInverseFourier_L1_testPairing v t]
      simp [t,f]

/-- The same assertion for the actual unbundled function, retaining its
given values up to the genuine original a.e. relation. -/
theorem nativeSobolev_function_exists_boundedContinuous
    (s : ℝ) (hs : (Module.finrank ℝ V : ℝ) < 2*s)
    (f : V → W) (hf : MemLp f 2 (volume : Measure V))
    (hSobolev : TemperedDistribution.MemSobolev s 2
      (hf.toLp f : 𝓢'(V,W))) :
    ∃ g : V →ᵇ W, f =ᵐ[volume] g := by
  obtain ⟨g,hg⟩ := nativeSobolev_L2_exists_boundedContinuous s hs (hf.toLp f) hSobolev
  exact ⟨g,hf.coeFn_toLp.symm.trans hg⟩

/-- Real scalar chart coefficients use their literal complexification;
the output is real, continuous and bounded, and agrees a.e. with the
original coefficient itself. -/
theorem nativeRealSobolev_exists_continuous_bounded
    (s : ℝ) (hs : (Module.finrank ℝ V : ℝ) < 2*s)
    (f : V → ℝ) (hf : MemLp (fun x => (f x : ℂ)) 2 (volume : Measure V))
    (hSobolev : TemperedDistribution.MemSobolev s 2
      (hf.toLp (fun x => (f x : ℂ)) : 𝓢'(V,ℂ))) :
    ∃ g : V → ℝ, Continuous g ∧ f =ᵐ[volume] g ∧
      ∃ B : ℝ, ∀ x, |g x| ≤ B := by
  obtain ⟨g,hg⟩ := nativeSobolev_function_exists_boundedContinuous s hs
    (fun x => (f x : ℂ)) hf hSobolev
  refine ⟨fun x => (g x).re, Complex.continuous_re.comp g.continuous,?_,‖g‖,?_⟩
  · filter_upwards [hg] with x hx
    simpa only [Complex.ofReal_re] using congrArg Complex.re hx
  · intro x
    exact (Complex.abs_re_le_norm (g x)).trans (g.norm_coe_le_norm x)

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

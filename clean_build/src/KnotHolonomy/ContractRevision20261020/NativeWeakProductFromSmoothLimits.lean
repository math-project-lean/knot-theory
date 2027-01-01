import KnotHolonomy.ContractRevision20261020.NativeLocalL2ProductLimits
import KnotHolonomy.ContractRevision20261020.NativeLocalL2LimitMembership
import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests

/-! The genuine product rule passes from one pair of smooth approximating
functions and their ACTUAL derivatives to the same four local L² limits.
Only L¹ compact-test convergence of the products is needed. In particular,
no L∞ convergence of the approximating functions is imposed at the highest
derivative; L² membership of the final polynomial is a separate estimate
on that same explicit limit polynomial. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

/-- Literal product integration by parts for actual locally smooth
functions. Derivatives outside the genuine test support are unused. -/
theorem nativeLocalSmooth_product_test_identity
    (U : Set (Model n)) (hU : IsOpen U) (f g : Model n → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (v : Model n)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (hsub : tsupport test ⊆ U) :
    (∫ z, (fderiv ℝ f z v*g z + f z*fderiv ℝ g z v)*test z) =
      -(∫ z, (f z*g z)*fderiv ℝ test z v) := by
  have h := nativeLocalSmooth_partial_test_identity U hU (f*g) (hf.mul hg) v
    test htest hcompact hsub
  have heq : (fun z => fderiv ℝ (f*g) z v*test z) =
      (fun z => (fderiv ℝ f z v*g z + f z*fderiv ℝ g z v)*test z) := by
    funext z
    by_cases ht : test z = 0
    · simp only [ht,mul_zero]
    · have hzU := hsub (subset_tsupport test ht)
      have hfd := ((hf z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
      have hgd := ((hg z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
      rw [fderiv_mul hfd hgd]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      ring
  rw [heq] at h
  exact h

/-- The exact weak derivative of the SAME product of limits. All four
limits are identified by actual local L² convergence, and the derivative
identities of the approximants use their literal Fréchet derivatives. -/
theorem nativeLocalWeak_product_of_smooth_limits
    (U : Set (Model n)) (hU : IsOpen U)
    (fN gN : ℕ → Model n → ℝ) (f g df dg : Model n → ℝ) (v : Model n)
    (hfN : ∀ N, ContDiffOn ℝ ∞ (fN N) U)
    (hgN : ∀ N, ContDiffOn ℝ ∞ (gN N) U)
    (hconvF : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (fN N-f) 2 (volume.restrict C)) atTop (𝓝 0))
    (hconvG : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (gN N-g) 2 (volume.restrict C)) atTop (𝓝 0))
    (hconvDF : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm ((fun z => fderiv ℝ (fN N) z v)-df) 2
        (volume.restrict C)) atTop (𝓝 0))
    (hconvDG : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm ((fun z => fderiv ℝ (gN N) z v)-dg) 2
        (volume.restrict C)) atTop (𝓝 0)) :
    ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U →
      (∫ z, (df z*g z + f z*dg z)*test z) =
        -(∫ z, (f z*g z)*fderiv ℝ test z v) := by
  have hfN2 (N : ℕ) : LocallyL2 U (fN N) := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC _ ((hfN N).continuousOn.mono hCU)
  have hgN2 (N : ℕ) : LocallyL2 U (gN N) := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC _ ((hgN N).continuousOn.mono hCU)
  have hdfN2 (N : ℕ) : LocallyL2 U (fun z => fderiv ℝ (fN N) z v) := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC _
      (((hfN N).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
        continuousOn_const |>.mono hCU)
  have hdgN2 (N : ℕ) : LocallyL2 U (fun z => fderiv ℝ (gN N) z v) := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC _
      (((hgN N).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
        continuousOn_const |>.mono hCU)
  have hf := nativeLocallyL2_of_eLpNorm_sub_tendsto U fN f hfN2 hconvF
  have hg := nativeLocallyL2_of_eLpNorm_sub_tendsto U gN g hgN2 hconvG
  have hdf := nativeLocallyL2_of_eLpNorm_sub_tendsto U
    (fun N z => fderiv ℝ (fN N) z v) df hdfN2 hconvDF
  have hdg := nativeLocallyL2_of_eLpNorm_sub_tendsto U
    (fun N z => fderiv ℝ (gN N) z v) dg hdgN2 hconvDG
  intro test htest hcompact hsub
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have hDtest : Continuous (fun z => fderiv ℝ test z v) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDzero : ∀ z, z ∉ tsupport test → fderiv ℝ test z v = 0 := by
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have h1 := nativeLocalL2_product_test_tendsto U
    (fun N z => fderiv ℝ (fN N) z v) gN df g hdfN2 hgN2 hdf hg hconvDF hconvG
    (tsupport test) hcompact hsub test htest.continuous.continuousOn hzero
  have h2 := nativeLocalL2_product_test_tendsto U fN
    (fun N z => fderiv ℝ (gN N) z v) f dg hfN2 hdgN2 hf hdg hconvF hconvDG
    (tsupport test) hcompact hsub test htest.continuous.continuousOn hzero
  have h3 := nativeLocalL2_product_test_tendsto U fN gN f g hfN2 hgN2 hf hg hconvF hconvG
    (tsupport test) hcompact hsub (fun z => fderiv ℝ test z v) hDtest.continuousOn hDzero
  have hexpand (a b c d : Model n → ℝ) :
      (fun z => (a z*b z+c z*d z)*test z) =
        (fun z => (a z*b z)*test z)+(fun z => (c z*d z)*test z) := by
    funext z
    simp only [Pi.add_apply,add_mul]
  have hidentity (N : ℕ) :
      (∫ z, (fderiv ℝ (fN N) z v*gN N z)*test z) +
        (∫ z, (fN N z*fderiv ℝ (gN N) z v)*test z) +
        (∫ z, (fN N z*gN N z)*fderiv ℝ test z v) = 0 := by
    have h := nativeLocalSmooth_product_test_identity U hU (fN N) (gN N)
      (hfN N) (hgN N) v test htest hcompact hsub
    have hI1 := nativeLocalL2_product_test_integrable U
      (fun z => fderiv ℝ (fN N) z v) (gN N) (hdfN2 N) (hgN2 N)
      (tsupport test) hcompact hsub test htest.continuous.continuousOn hzero
    have hI2 := nativeLocalL2_product_test_integrable U
      (fN N) (fun z => fderiv ℝ (gN N) z v) (hfN2 N) (hdgN2 N)
      (tsupport test) hcompact hsub test htest.continuous.continuousOn hzero
    rw [hexpand,integral_add' hI1 hI2] at h
    linarith
  have hsum := tendsto_nhds_unique ((h1.add h2).add h3)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun N => (hidentity N).symm)))
  have hI1 := nativeLocalL2_product_test_integrable U df g hdf hg
    (tsupport test) hcompact hsub test htest.continuous.continuousOn hzero
  have hI2 := nativeLocalL2_product_test_integrable U f dg hf hdg
    (tsupport test) hcompact hsub test htest.continuous.continuousOn hzero
  rw [hexpand,integral_add' hI1 hI2]
  linarith

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

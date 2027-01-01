import KnotHolonomy.ContractRevision20261020.NativeRealWeakSystemDistribution
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev

/-! A genuine compact cutoff of a finite local first-order weak system.
All cutoff derivatives occur explicitly in its SAME scalar source, and
the resulting global distribution identity retains those terms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open NativeFourierRegularity

variable {n : ℕ} {ι : Type*} [Fintype ι]

def nativeLocalWeakSystemCutoffSource
    (f : ι → Model n → ℝ) (v : ι → Model n) (g psi : Model n → ℝ) (z : Model n) : ℝ :=
  psi z*g z + ∑ i, fderiv ℝ psi z (v i)*f i z

theorem nativeLocalWeakSystem_cutoff_memLp
    (U : Set (Model n)) (f : ι → Model n → ℝ) (v : ι → Model n) (g : Model n → ℝ)
    (hf : ∀ i, LocallyL2 U (f i)) (hg : LocallyL2 U g)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) :
    (∀ i, MemLp (fun z => psi z*f i z) 2 volume) ∧
      MemLp (nativeLocalWeakSystemCutoffSource f v g psi) 2 volume := by
  have hfirst (i : ι) : MemLp (fun z => psi z*f i z) 2 volume :=
    nativeLocallyL2_compact_mul_memLp U (f i) psi (hf i) (tsupport psi) hc hsub
      hpsi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hgcut : MemLp (fun z => psi z*g z) 2 volume :=
    nativeLocallyL2_compact_mul_memLp U g psi hg (tsupport psi) hc hsub
      hpsi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hdcut (i : ι) : MemLp (fun z => fderiv ℝ psi z (v i)*f i z) 2 volume :=
    nativeLocallyL2_compact_mul_memLp U (f i) (fun z => fderiv ℝ psi z (v i)) (hf i)
      (tsupport psi) hc hsub
      ((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      (fun z hz => by rw [fderiv_of_notMem_tsupport ℝ hz]; rfl)
  exact ⟨hfirst,hgcut.add (memLp_finsetSum Finset.univ (fun i _ => hdcut i))⟩

/-- The original compact test identity applied to psi*test gives the
full corrected source against every smooth test. All split integrals
are established integrable first. -/
theorem nativeLocalWeakSystem_cutoff_allSmooth_test
    (U : Set (Model n)) (f : ι → Model n → ℝ) (v : ι → Model n) (g : Model n → ℝ)
    (hf : ∀ i, LocallyL2 U (f i)) (hg : LocallyL2 U g)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U →
      (∑ i, -(∫ z, f i z*fderiv ℝ test z (v i))) = ∫ z, g z*test z)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test) :
    (∑ i, -(∫ z, (psi z*f i z)*fderiv ℝ test z (v i))) =
      ∫ z, nativeLocalWeakSystemCutoffSource f v g psi z*test z := by
  have hIg : Integrable (fun z => g z*(psi z*test z)) :=
    nativeLocalL2_testPairing_integrable U g hg (tsupport psi) hc hsub
      (fun z => psi z*test z) (hpsi.continuous.mul htest.continuous).continuousOn
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,zero_mul])
  have hId (i : ι) : Integrable (fun z => f i z*(fderiv ℝ psi z (v i)*test z)) :=
    nativeLocalL2_testPairing_integrable U (f i) (hf i) (tsupport psi) hc hsub
      (fun z => fderiv ℝ psi z (v i)*test z)
      (((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const).mul htest.continuous).continuousOn
      (fun z hz => by rw [fderiv_of_notMem_tsupport ℝ hz]; simp only [zero_apply,zero_mul])
  have hIt (i : ι) : Integrable (fun z => f i z*(psi z*fderiv ℝ test z (v i))) :=
    nativeLocalL2_testPairing_integrable U (f i) (hf i) (tsupport psi) hc hsub
      (fun z => psi z*fderiv ℝ test z (v i))
      (hpsi.continuous.mul ((htest.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousOn
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,zero_mul])
  have hder (i : ι) : (fun z => f i z*fderiv ℝ (psi*test) z (v i)) =
      (fun z => f i z*(psi z*fderiv ℝ test z (v i)) +
        f i z*(fderiv ℝ psi z (v i)*test z)) := by
    funext z
    rw [fderiv_mul (hpsi.differentiable (by simp) z) (htest.differentiable (by simp) z)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Pi.add_apply]
    ring
  have hint (i : ι) : (∫ z, f i z*fderiv ℝ (psi*test) z (v i)) =
      (∫ z, f i z*(psi z*fderiv ℝ test z (v i))) +
        (∫ z, f i z*(fderiv ℝ psi z (v i)*test z)) := by
    rw [hder i,integral_add (hIt i) (hId i)]
  have hprod := hweak (psi*test) (hpsi.mul htest) hc.mul_right
    (tsupport_mul_subset_left.trans hsub)
  simp only [hint,neg_add,Finset.sum_add_distrib,Finset.sum_neg_distrib,Pi.mul_apply] at hprod
  have hsource : (fun z => nativeLocalWeakSystemCutoffSource f v g psi z*test z) =
      (fun z => g z*(psi z*test z) + ∑ i, f i z*(fderiv ℝ psi z (v i)*test z)) := by
    funext z
    simp only [nativeLocalWeakSystemCutoffSource,add_mul,Finset.sum_mul]
    apply congrArg₂ (· + ·)
    · ring
    · apply Finset.sum_congr rfl
      intro i hi
      ring
  have hsumI := integrable_finsetSum Finset.univ (fun i _ => hId i)
  rw [hsource,integral_add hIg hsumI,integral_finsetSum Finset.univ (fun i _ => hId i)]
  have hcut (i : ι) : (∫ z, (psi z*f i z)*fderiv ℝ test z (v i)) =
      ∫ z, f i z*(psi z*fderiv ℝ test z (v i)) := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by ring)
  simp only [hcut,Finset.sum_neg_distrib]
  linarith

/-- The actual global distribution identity for the same localized
system and its exact cutoff-corrected source. -/
theorem nativeLocalWeakSystem_cutoff_distribution
    (U : Set (Model n)) (f : ι → Model n → ℝ) (v : ι → Model n) (g : Model n → ℝ)
    (hf : ∀ i, LocallyL2 U (f i)) (hg : LocallyL2 U g)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U →
      (∑ i, -(∫ z, f i z*fderiv ℝ test z (v i))) = ∫ z, g z*test z)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) :
    let hLp := nativeLocalWeakSystem_cutoff_memLp U f v g hf hg psi hpsi hc hsub
    (∑ i, ∂_{v i} (nativeRealL2Distribution (fun z => psi z*f i z) (hLp.1 i))) =
      nativeRealL2Distribution (nativeLocalWeakSystemCutoffSource f v g psi) hLp.2 := by
  dsimp only
  apply nativeRealL2Distribution_sum_lineDeriv
  intro test htest
  exact nativeLocalWeakSystem_cutoff_allSmooth_test U f v g hf hg hweak psi hpsi hc hsub test htest

/-- The exact corrected source inherits the original local Fourier
order, since each genuine derivative of the compact cutoff is itself an
admissible cutoff for the same coefficient. -/
theorem nativeLocalWeakSystemCutoffSource_memSobolev
    (U : Set (Model n)) (f : ι → Model n → ℝ) (v : ι → Model n) (g : Model n → ℝ) (s : ℝ)
    (hf : ∀ i, nativeLocalFourierSobolev U (f i) s) (hg : nativeLocalFourierSobolev U g s)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U)
    (hLp : MemLp (nativeLocalWeakSystemCutoffSource f v g psi) 2 volume) :
    MemSobolev s 2 (nativeRealL2Distribution (nativeLocalWeakSystemCutoffSource f v g psi) hLp) := by
  let dp : ι → Model n → ℝ := fun i z => fderiv ℝ psi z (v i)
  have hdp (i : ι) : ContDiff ℝ ∞ (dp i) :=
    (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
  have hdpc (i : ι) : HasCompactSupport (dp i) := hc.fderiv_apply (𝕜 := ℝ) (v i)
  have hdpsub (i : ι) : tsupport (dp i) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (v i)).trans hsub
  have hglp := nativeLocalFourierSobolev_cutoff_memLp hg psi hpsi hc hsub
  have hflp (i : ι) := nativeLocalFourierSobolev_cutoff_memLp (hf i) (dp i) (hdp i) (hdpc i) (hdpsub i)
  change MemSobolev s 2 (nativeRealL2Distribution
    ((fun z => psi z*g z)+(fun z => ∑ i, dp i z*f i z))
    (hglp.add (memLp_finsetSum Finset.univ (fun i _ => hflp i))))
  rw [nativeRealL2Distribution_add (fun z => psi z*g z)
    (fun z => ∑ i, dp i z*f i z) hglp (memLp_finsetSum Finset.univ (fun i _ => hflp i)),
    nativeRealL2Distribution_finsetSum Finset.univ (fun i z => dp i z*f i z) hflp]
  exact (hg.2 psi hpsi hc hsub hglp).add
    (nativeSobolev_finsetSum Finset.univ s _ (fun i _ =>
      (hf i).2 (dp i) (hdp i) (hdpc i) (hdpsub i) (hflp i)))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

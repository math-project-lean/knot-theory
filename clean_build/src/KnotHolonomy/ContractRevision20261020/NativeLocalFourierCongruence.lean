import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev

/-! Local Fourier regularity depends only on the SAME a.e. class on the
actual domain. The compact cutoff removes all off-domain values before
the canonical L² distribution embeddings are compared. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ}

theorem nativeLocalFourierSobolev_mono_domain
    {U V : Set (Model n)} {f : Model n → ℝ} {s : ℝ}
    (hf : nativeLocalFourierSobolev U f s) (hVU : V ⊆ U) :
    nativeLocalFourierSobolev V f s := by
  refine ⟨fun C hC hCV => hf.1 C hC (hCV.trans hVU),?_⟩
  intro psi hpsi hcompact hsub hLp
  exact hf.2 psi hpsi hcompact (hsub.trans hVU) hLp

/-- A change on an actual domain-null set preserves every indicated
Fourier order of the same distribution. -/
theorem nativeLocalFourierSobolev_of_ae_eq
    {U : Set (Model n)} {f g : Model n → ℝ} {s : ℝ}
    (hf : nativeLocalFourierSobolev U f s)
    (hfg : f =ᵐ[volume.restrict U] g) :
    nativeLocalFourierSobolev U g s := by
  refine ⟨?_,?_⟩
  · intro C hC hCU
    have hCeq := ae_restrict_of_ae_restrict_of_subset hCU hfg
    exact (memLp_congr_ae hCeq).mp (hf.1 C hC hCU)
  · intro psi hpsi hcompact hsub hLp
    have hfLp := nativeLocalFourierSobolev_cutoff_memLp hf psi hpsi hcompact hsub
    have hcut : (fun z => psi z*f z) =ᵐ[volume] (fun z => psi z*g z) := by
      filter_upwards [ae_imp_of_ae_restrict hfg] with z hz
      by_cases hp : psi z = 0
      · simp only [hp,zero_mul]
      · rw [hz (hsub (subset_tsupport psi hp))]
    have hd := nativeRealL2Distribution_ae_congr
      (fun z => psi z*f z) (fun z => psi z*g z) hfLp hLp hcut
    rw [← hd]
    exact hf.2 psi hpsi hcompact hsub hfLp

theorem nativeLocalFourierSobolev_congr_ae
    {U : Set (Model n)} {f g : Model n → ℝ} {s : ℝ}
    (hfg : f =ᵐ[volume.restrict U] g) :
    nativeLocalFourierSobolev U f s ↔ nativeLocalFourierSobolev U g s :=
  ⟨fun hf => nativeLocalFourierSobolev_of_ae_eq hf hfg,
    fun hg => nativeLocalFourierSobolev_of_ae_eq hg hfg.symm⟩

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

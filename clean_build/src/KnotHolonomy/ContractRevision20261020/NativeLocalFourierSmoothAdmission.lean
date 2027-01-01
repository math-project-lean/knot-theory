import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev

/-! A coefficient smooth on its actual open chart belongs to every local
Fourier Sobolev space. Only its genuine compact cutoff is turned into a
Schwartz function; no off-chart smoothness or measurability is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ}

/-- Literal local smoothness implies all local Fourier orders for the
SAME scalar function. This applies in particular to the same Fref's
already verified original fixed-chart coefficients. -/
theorem nativeLocalFourierSobolev_of_contDiffOn
    (U : Set (Model n)) (hU : IsOpen U) (f : Model n → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (s : ℝ) :
    nativeLocalFourierSobolev U f s := by
  refine ⟨?_,?_⟩
  · intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC f (hf.continuousOn.mono hCU)
  · intro psi hpsi hcompact hsub hLp
    let fc : Model n → ℂ := fun z => ((psi z*f z : ℝ) : ℂ)
    have hlocal := nativeLocalCutoff_contDiff U hU f hf psi hpsi hsub
    have hfc : ContDiff ℝ ∞ fc := by
      change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ (fun z => psi z*f z))
      exact Complex.ofRealCLM.contDiff.comp hlocal
    have hfcCompact : HasCompactSupport fc := by
      change HasCompactSupport (Complex.ofRealCLM ∘ (fun z => psi z*f z))
      exact hcompact.mul_right.comp_left rfl
    let t : 𝓢(Model n,ℂ) := hfcCompact.toSchwartzMap hfc
    have hdist : nativeRealL2Distribution (fun z => psi z*f z) hLp =
        (t : 𝓢'(Model n,ℂ)) := by
      ext test
      rw [nativeRealL2Distribution_apply]
      simp only [SchwartzMap.toTemperedDistributionCLM_apply_apply]
      rfl
    rw [hdist]
    exact t.memSobolev

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev
import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs

/-! Recover actual real weak partial derivatives from the proved H1
membership of the SAME real L2 function. The witness is the real part
of the actual L2 distributional derivative, and the original compact
smooth integral test relation is proved, not assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualFourierWeakDerivatives
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ}

theorem actualRealH1_hasWeakDirectionalDerivative
    (f : Model n → ℝ) (hf : MemLp f 2 volume)
    (hH1 : MemSobolev 1 2 (nativeRealL2Distribution f hf)) (v : Model n) :
    ∃ g : Model n → ℝ, MemLp g 2 volume ∧
      ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
        (∫ z, g z*test z) = -(∫ z, f z*fderiv ℝ test z v) := by
  have hD : MemSobolev 0 2 (∂_{v} (nativeRealL2Distribution f hf)) := by
    simpa only [sub_self] using (hH1.lineDerivOp (m := v))
  obtain ⟨G,hG⟩ := memSobolev_zero_iff.mp hD
  let g : Model n → ℝ := fun z => (G z).re
  have hg : MemLp g 2 volume := Complex.reCLM.comp_memLp' (Lp.memLp G)
  refine ⟨g,hg,?_⟩
  intro test htest hcompact
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ test) := hcompact.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ test) := Complex.ofRealCLM.contDiff.comp htest
  let t : 𝓢(Model n,ℂ) := hc.toSchwartzMap hd
  have ht (z : Model n) : t z = (test z : ℂ) := rfl
  have htD (z : Model n) : (∂_{v} t) z = (fderiv ℝ test z v : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (Complex.ofRealCLM ∘ test) z v = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp z (htest.differentiable (by simp) z).hasFDerivAt).fderiv]
    rfl
  have hI1 : Integrable (fun z => (test z : ℂ)*G z) := by
    exact (t.memLp 2 (volume : Measure (Model n))).integrable_mul (Lp.memLp G)
  have hI2 : Integrable (fun z => (fderiv ℝ test z v : ℂ)*(f z : ℂ)) := by
    have hm : Integrable (fun z => (∂_{v} t) z*(f z : ℂ)) :=
      ((∂_{v} t).memLp 2 (volume : Measure (Model n))).integrable_mul hf.ofReal
    simpa only [htD] using hm
  have hpair := congrArg (fun T : 𝓢'(Model n,ℂ) => T t) hG
  rw [TemperedDistribution.lineDerivOp_apply_apply,nativeRealL2Distribution_apply,
    Lp.toTemperedDistribution_apply] at hpair
  have hcomplex : (∫ z, (test z : ℂ)*G z) =
      -(∫ z, (fderiv ℝ test z v : ℂ)*(f z : ℂ)) := by
    simpa only [ht,SchwartzMap.neg_apply,htD,neg_mul,integral_neg,smul_eq_mul] using hpair.symm
  have hreal := congrArg Complex.re hcomplex
  have hRe1 := integral_re hI1
  have hRe2 := integral_re hI2
  simp only [RCLike.re_eq_complex_re] at hRe1 hRe2
  rw [Complex.neg_re,← hRe1,← hRe2] at hreal
  simpa only [g,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    sub_zero,mul_comm] using hreal

/-- Every actual compact cutoff of an already proved local H1 value
has genuine L2 weak partials, for all coordinate directions at once. -/
theorem actualLocalH1_cutoff_weak_partials
    (U : Set (Model n)) (f : Model n → ℝ) (hH1 : nativeLocalFourierSobolev U f 1)
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) :
    ∃ g : Fin n → Model n → ℝ, (∀ i, MemLp (g i) 2 volume) ∧
      ∀ (i : Fin n) (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
        (∫ z, g i z*test z) =
          -(∫ z, (chi z*f z)*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  have hLp := nativeLocalFourierSobolev_cutoff_memLp hH1 chi hchi hc hsub
  have hSob := hH1.2 chi hchi hc hsub hLp
  have h (i : Fin n) := actualRealH1_hasWeakDirectionalDerivative (fun z => chi z*f z)
    hLp hSob (EuclideanSpace.basisFun (Fin n) ℝ i)
  choose g hg hw using h
  exact ⟨g,hg,hw⟩

/-- A smaller genuine open neighborhood is selected before every H1
function. The actual value itself then has L2 weak partial witnesses on
that neighborhood; only an auxiliary cutoff was used to construct them. -/
theorem actualLocalH1_exists_weak_partial_patch
    (U : Set (Model n)) (hU : IsOpen U) (x : Model n) (hx : x ∈ U) :
    ∃ V : Set (Model n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ f : Model n → ℝ, nativeLocalFourierSobolev U f 1 →
        ∃ g : Fin n → Model n → ℝ, (∀ i, MemLp (g i) 2 volume) ∧
          ∀ (i : Fin n) (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
            tsupport test ⊆ V → (∫ z, g i z*test z) =
              -(∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  obtain ⟨D,hD,hxD,hDU⟩ := exists_compact_between (isCompact_singleton (x := x)) hU
    (singleton_subset_iff.mpr hx)
  obtain ⟨chi,hchi,hc,hchiU,hchiD,_⟩ := nativeCompactCutoff_exists D U hD hU hDU
  refine ⟨interior D,isOpen_interior,hxD (mem_singleton x),interior_subset.trans hDU,?_⟩
  intro f hf
  obtain ⟨g,hg,hweak⟩ := actualLocalH1_cutoff_weak_partials U f hf chi hchi hc hchiU
  refine ⟨g,hg,?_⟩
  intro i test htest htc hts
  have he : (fun z => (chi z*f z)*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      fun z => f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    funext z
    by_cases hz : z ∈ interior D
    · rw [hchiD z (interior_subset hz),one_mul]
    · rw [fderiv_of_notMem_tsupport ℝ (fun hh => hz (hts hh))]
      simp only [ContinuousLinearMap.zero_apply,mul_zero]
  simpa only [he] using hweak i test htest htc

#print axioms actualRealH1_hasWeakDirectionalDerivative
#print axioms actualLocalH1_cutoff_weak_partials
#print axioms actualLocalH1_exists_weak_partial_patch
end KnotHolonomy.ContractRevision20261029.ActualFourierWeakDerivatives
end

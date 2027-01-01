import KnotHolonomy.ContractRevision20261029.ActualFiniteWeakSourceIdentification

/-!
SOURCE_ONLY: not elaborated or kernel checked.

One local smooth-core integration-by-parts statement. Only the test is
compactly supported; the actual core field need not have compact support
inside this chart. This avoids adding an artificial support hypothesis
to the original dense family.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261030.FiniteLocalSmoothFormalTranspose
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualFiniteFormalAdjointIdentification ActualFiniteWeakSourceIdentification

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem finiteFormalTranspose_localSmooth_test_identity
    (U : Set (Model n)) (hU : IsOpen U)
    (a : ι → κ → Model n → ℝ) (ha : ∀ i d, ContDiffOn ℝ ∞ (a i d) U)
    (b f : ι → Model n → ℝ) (hb : ∀ i, ContinuousOn (b i) U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (v : κ → Model n)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpc : HasCompactSupport psi) (hps : tsupport psi ⊆ U) :
    (∫ z, ∑ i, f i z*finiteFormalTranspose (a i) (b i) psi v z) =
      ∫ z, finiteWeakFirstOrderValue a b f
        (fun i d z => fderiv ℝ (f i) z (v d)) z*psi z := by
  have hfL (i : ι) : LocallyL2 U (f i) := by
    intro P hP hPU
    exact nativeContinuousOn_compact_memLp P hP _ ((hf i).continuousOn.mono hPU)
  have hG (i : ι) (d : κ) : LocallyL2 U (fun z => fderiv ℝ (f i) z (v d)) := by
    intro P hP hPU
    exact nativeContinuousOn_compact_memLp P hP _
      ((((hf i).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
        continuousOn_const).mono hPU)
  exact finiteFormalTranspose_weak_of_partials U hU a ha b f hb _ hfL hG v
    (fun i d test ht hc hs =>
      nativeLocalSmooth_partial_test_identity U hU (f i) (hf i) (v d) test ht hc hs)
    psi hpsi hpc hps

theorem finiteFormalTranspose_zero_off_testSupport
    (a : κ → Model n → ℝ) (b psi : Model n → ℝ) (v : κ → Model n)
    (z : Model n) (hz : z ∉ tsupport psi) :
    finiteFormalTranspose a b psi v z = 0 := by
  have hzpsi := image_eq_zero_of_notMem_tsupport hz
  have hzprod (d : κ) : z ∉ tsupport (fun x => a d x*psi x) :=
    fun h => hz (tsupport_mul_subset_right h)
  simp only [finiteFormalTranspose,hzpsi,mul_zero]
  have he (d : κ) : fderiv ℝ (fun x => a d x*psi x) z (v d) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (hzprod d)]
    rfl
  simp only [he,Finset.sum_const_zero,sub_zero]

#print axioms finiteFormalTranspose_localSmooth_test_identity
#print axioms finiteFormalTranspose_zero_off_testSupport
end KnotHolonomy.ContractRevision20261030.FiniteLocalSmoothFormalTranspose
end

import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Identify the formal transpose from the actual Green identity on
smooth compact comparison fields. This analytic receiver differentiates
only fixed smooth coefficients and tests. No derivative or smoothness of
the later rough unknown is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualFiniteFormalAdjointIdentification
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem continuousOn_testPairing_integrable
    (U : Set (Model n)) (a : Model n → ℝ) (ha : ContinuousOn a U)
    (C : Set (Model n)) (hC : IsCompact C) (hCU : C ⊆ U)
    (f : Model n → ℝ) (hf : ContinuousOn f C) (hfC : ∀ z ∉ C, f z = 0) :
    Integrable (fun z => a z*f z) := by
  apply nativeLocalL2_testPairing_integrable U a _ C hC hCU f hf hfC
  intro P hP hPU
  exact nativeContinuousOn_compact_memLp P hP a (ha.mono hPU)

def finiteFormalTranspose
    (a : ι → Model n → ℝ) (b psi : Model n → ℝ) (v : ι → Model n) (z : Model n) : ℝ :=
  b z*psi z - ∑ d : ι, fderiv ℝ (fun x => a d x*psi x) z (v d)

theorem finiteFormalTranspose_continuousOn
    (U : Set (Model n)) (hU : IsOpen U)
    (a : ι → Model n → ℝ) (ha : ∀ d, ContDiffOn ℝ ∞ (a d) U)
    (b psi : Model n → ℝ) (hb : ContinuousOn b U) (hpsi : ContDiff ℝ ∞ psi)
    (v : ι → Model n) : ContinuousOn (finiteFormalTranspose a b psi v) U := by
  apply (hb.mul hpsi.continuous.continuousOn).sub
  apply continuousOn_finset_sum
  intro d _
  exact (((ha d).mul hpsi.contDiffOn).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
    continuousOn_const

theorem finiteFormalTranspose_test_identity
    (U : Set (Model n)) (hU : IsOpen U)
    (a : ι → Model n → ℝ) (ha : ∀ d, ContDiffOn ℝ ∞ (a d) U)
    (b psi : Model n → ℝ) (hb : ContinuousOn b U) (hpsi : ContDiff ℝ ∞ psi)
    (v : ι → Model n)
    (f : Model n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) :
    (∫ z, f z*finiteFormalTranspose a b psi v z) =
      ∫ z, psi z*((∑ d : ι, a d z*fderiv ℝ f z (v d))+b z*f z) := by
  have hfzero : ∀ z ∉ tsupport f, f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hbI : Integrable (fun z => (b z*psi z)*f z) :=
    continuousOn_testPairing_integrable U _ (hb.mul hpsi.continuous.continuousOn)
      (tsupport f) hfc hfU f hf.continuous.continuousOn hfzero
  have hdcont (d : ι) : ContinuousOn (fun z => fderiv ℝ (fun x => a d x*psi x) z (v d)) U :=
    (((ha d).mul hpsi.contDiffOn).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hdI (d : ι) : Integrable (fun z => fderiv ℝ (fun x => a d x*psi x) z (v d)*f z) :=
    continuousOn_testPairing_integrable U _ (hdcont d)
      (tsupport f) hfc hfU f hf.continuous.continuousOn hfzero
  have hdtestcont (d : ι) : Continuous (fun z => fderiv ℝ f z (v d)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have haI (d : ι) : Integrable (fun z => (a d z*psi z)*fderiv ℝ f z (v d)) := by
    apply continuousOn_testPairing_integrable U _ ((ha d).continuousOn.mul hpsi.continuous.continuousOn)
      (tsupport f) hfc hfU _ (hdtestcont d).continuousOn
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have hpart (d : ι) := nativeLocalSmooth_partial_test_identity U hU
    (fun x => a d x*psi x) ((ha d).mul hpsi.contDiffOn) (v d) f hf hfc hfU
  calc
    _ = (∫ z, (b z*psi z)*f z) -
        ∑ d : ι, ∫ z, fderiv ℝ (fun x => a d x*psi x) z (v d)*f z := by
      simp only [finiteFormalTranspose,mul_sub,Finset.mul_sum]
      simp_rw [mul_comm (f _)]
      rw [integral_sub hbI (integrable_finset_sum _ (fun d _ => hdI d)),
        integral_finset_sum _ (fun d _ => hdI d)]
    _ = (∫ z, (b z*psi z)*f z) +
        ∑ d : ι, ∫ z, (a d z*psi z)*fderiv ℝ f z (v d) := by
      simp only [hpart,Finset.sum_neg_distrib,sub_neg_eq_add]
    _ = ∫ z, (b z*psi z)*f z +
        ∑ d : ι, (a d z*psi z)*fderiv ℝ f z (v d) := by
      rw [integral_add hbI (integrable_finset_sum _ (fun d _ => haI d)),
        integral_finset_sum _ (fun d _ => haI d)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [mul_add,Finset.mul_sum]
      rw [add_comm ((b z*psi z)*f z)]
      congr 1
      · apply Finset.sum_congr rfl
        intro d _
        ring
      · ring

/-- A smooth-comparison Green identity determines the continuous actual
transpose pointwise on U. The caller supplies that identity from the
original Green theorem; the rough field never enters this uniqueness step. -/
theorem finiteFormalTranspose_eq_of_test_identity
    (U : Set (Model n)) (hU : IsOpen U)
    (a : ι → Model n → ℝ) (ha : ∀ d, ContDiffOn ℝ ∞ (a d) U)
    (b psi R : Model n → ℝ) (hb : ContinuousOn b U) (hpsi : ContDiff ℝ ∞ psi)
    (hR : ContinuousOn R U) (v : ι → Model n)
    (hidentity : ∀ f : Model n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → (∫ z, f z*R z) =
        ∫ z, psi z*((∑ d : ι, a d z*fderiv ℝ f z (v d))+b z*f z)) :
    EqOn R (finiteFormalTranspose a b psi v) U := by
  have hF := finiteFormalTranspose_continuousOn U hU a ha b psi hb hpsi v
  have hD : LocallyL2 U (fun z => R z-finiteFormalTranspose a b psi v z) := by
    intro P hP hPU
    exact nativeContinuousOn_compact_memLp P hP _ ((hR.sub hF).mono hPU)
  have hz := nativeLocallyL2_ae_zero_of_test_identity U hU
    (fun z => R z-finiteFormalTranspose a b psi v z) hD (by
      intro f hf hfc hfU
      have hfzero : ∀ z ∉ tsupport f, f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
      have hRI := continuousOn_testPairing_integrable U R hR (tsupport f) hfc hfU f
        hf.continuous.continuousOn hfzero
      have hFI := continuousOn_testPairing_integrable U _ hF (tsupport f) hfc hfU f
        hf.continuous.continuousOn hfzero
      simp_rw [mul_sub]
      rw [integral_sub (by simpa only [mul_comm] using hRI) (by simpa only [mul_comm] using hFI),
        hidentity f hf hfc hfU,finiteFormalTranspose_test_identity U hU a ha b psi hb hpsi v f hf hfc hfU,
        sub_self])
  apply MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := volume) _ hU hR hF
  filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem hU.measurableSet] with z hz hzU
  exact sub_eq_zero.mp (hz hzU)

#print axioms finiteFormalTranspose_test_identity
#print axioms finiteFormalTranspose_eq_of_test_identity
end KnotHolonomy.ContractRevision20261029.ActualFiniteFormalAdjointIdentification
end

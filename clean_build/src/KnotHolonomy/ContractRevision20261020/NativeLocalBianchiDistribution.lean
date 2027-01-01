import KnotHolonomy.ContractRevision20261020.NativeLocalWeakSystemCutoff
import KnotHolonomy.ContractRevision20261020.NativeEuclideanHodgeDistribution

/-! Genuine localization of the same scalar two-form Bianchi system.
The distributional exterior derivative of every localized coefficient
is identified with its exact cutoff-corrected source. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open NativeFourierRegularity LineDeriv

variable {n : ℕ}

def nativeLocalBianchiFields (f : Fin n → Fin n → Model n → ℝ) (i j k : Fin n) :
    Fin 3 → Model n → ℝ := ![f j k,-f i k,f i j]

def nativeLocalBianchiDirections (i j k : Fin n) : Fin 3 → Model n :=
  ![EuclideanSpace.basisFun (Fin n) ℝ i,EuclideanSpace.basisFun (Fin n) ℝ j,
    EuclideanSpace.basisFun (Fin n) ℝ k]

def nativeLocalBianchiCutoffSource (f : Fin n → Fin n → Model n → ℝ)
    (g : Fin n → Fin n → Fin n → Model n → ℝ) (psi : Model n → ℝ) (i j k : Fin n) :
    Model n → ℝ :=
  nativeLocalWeakSystemCutoffSource (nativeLocalBianchiFields f i j k)
    (nativeLocalBianchiDirections i j k) (g i j k) psi

def nativeLocalizedTwoFormDistribution (U : Set (Model n))
    (f : Fin n → Fin n → Model n → ℝ) (hf : ∀ i j, LocallyL2 U (f i j))
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) :
    Fin n → Fin n → 𝓢'(Model n,ℂ) := fun i j =>
  nativeRealL2Distribution (fun z => psi z*f i j z)
    (nativeLocalFourierSobolev_cutoff_memLp
      (nativeLocalFourierSobolev_order_zero U (f i j) (hf i j)) psi hpsi hc hsub)

theorem nativeLocalBianchiFields_locallyL2 (U : Set (Model n))
    (f : Fin n → Fin n → Model n → ℝ) (hf : ∀ i j, LocallyL2 U (f i j))
    (i j k : Fin n) : ∀ r, LocallyL2 U (nativeLocalBianchiFields f i j k r) := by
  intro r
  fin_cases r
  · exact hf j k
  · exact fun C hC hCU => (hf i k C hC hCU).neg
  · exact hf i j

theorem nativeLocalBianchiFields_localFourier (U : Set (Model n))
    (f : Fin n → Fin n → Model n → ℝ) (s : ℝ)
    (hf : ∀ i j, nativeLocalFourierSobolev U (f i j) s)
    (i j k : Fin n) : ∀ r, nativeLocalFourierSobolev U (nativeLocalBianchiFields f i j k r) s := by
  intro r
  fin_cases r
  · exact hf j k
  · exact nativeLocalFourierSobolev_neg (hf i k)
  · exact hf i j

/-- This is the actual exterior derivative of the same localized two-form,
including every derivative of the genuine cutoff in its source. -/
theorem nativeLocalBianchi_cutoff_distribution
    (U : Set (Model n)) (f : Fin n → Fin n → Model n → ℝ)
    (g : Fin n → Fin n → Fin n → Model n → ℝ)
    (hf : ∀ i j, LocallyL2 U (f i j)) (hg : ∀ i j k, LocallyL2 U (g i j k))
    (hweak : ∀ (i j k : Fin n) (test : Model n → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      -(∫ z, f j k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) +
        (∫ z, f i k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ j)) -
        (∫ z, f i j z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ k)) =
          ∫ z, g i j k z*test z)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) (i j k : Fin n) :
    ∃ hLp : MemLp (nativeLocalBianchiCutoffSource f g psi i j k) 2 volume,
      nativeDistributionExteriorTwo
        (nativeLocalizedTwoFormDistribution U f hf psi hpsi hc hsub) i j k =
          nativeRealL2Distribution (nativeLocalBianchiCutoffSource f g psi i j k) hLp := by
  let fs := nativeLocalBianchiFields f i j k
  let vs := nativeLocalBianchiDirections i j k
  have hfs : ∀ r, LocallyL2 U (fs r) := nativeLocalBianchiFields_locallyL2 U f hf i j k
  have hw : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U →
      (∑ r : Fin 3, -(∫ z, fs r z*fderiv ℝ test z (vs r))) = ∫ z, g i j k z*test z := by
    intro test ht hct hst
    have h := hweak i j k test ht hct hst
    simp only [fs,vs,nativeLocalBianchiFields,nativeLocalBianchiDirections,
      Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
      Matrix.cons_val_fin_one,Fin.sum_univ_zero,add_zero,Pi.neg_apply,neg_mul,integral_neg,neg_neg]
    linarith
  have hLp := nativeLocalWeakSystem_cutoff_memLp U fs vs (g i j k) hfs (hg i j k)
    psi hpsi hc hsub
  have heq := nativeLocalWeakSystem_cutoff_distribution U fs vs (g i j k) hfs (hg i j k)
    hw psi hpsi hc hsub
  have hpos : MemLp (fun z => psi z*f i k z) 2 volume :=
    nativeLocalFourierSobolev_cutoff_memLp
      (nativeLocalFourierSobolev_order_zero U (f i k) (hf i k)) psi hpsi hc hsub
  have hneg : nativeRealL2Distribution (fun z => psi z*fs 1 z) (hLp.1 1) =
      -nativeRealL2Distribution (fun z => psi z*f i k z) hpos := by
    have h := nativeRealL2Distribution_ae_congr
      (fun z => psi z*fs 1 z) (-(fun z => psi z*f i k z)) (hLp.1 1) hpos.neg
      (Eventually.of_forall (fun z => by
        simp only [fs,nativeLocalBianchiFields,Matrix.cons_val_one,Matrix.cons_val_zero,Pi.neg_apply,mul_neg]))
    rw [h,nativeRealL2Distribution_neg]
  refine ⟨hLp.2,?_⟩
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    Fin.succ_zero_eq_one,Fin.succ_one_eq_two] at heq
  rw [hneg,lineDerivOp_neg] at heq
  change nativeDistributionExteriorTwo
      (nativeLocalizedTwoFormDistribution U f hf psi hpsi hc hsub) i j k = _
  simpa only [fs,vs,nativeLocalBianchiFields,nativeLocalBianchiDirections,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    Matrix.tail_cons,Matrix.head_cons,Matrix.cons_val_fin_one,nativeLocalBianchiCutoffSource,
    nativeLocalizedTwoFormDistribution,nativeDistributionExteriorTwo,sub_eq_add_neg,add_assoc]
    using heq

/-- The SAME localized exterior derivative keeps the original Fourier
order supplied by the actual Bianchi source and actual coefficients. -/
theorem nativeLocalBianchi_cutoff_exterior_memSobolev
    (U : Set (Model n)) (f : Fin n → Fin n → Model n → ℝ)
    (g : Fin n → Fin n → Fin n → Model n → ℝ) (s : ℝ)
    (hf : ∀ i j, nativeLocalFourierSobolev U (f i j) s)
    (hg : ∀ i j k, nativeLocalFourierSobolev U (g i j k) s)
    (hweak : ∀ (i j k : Fin n) (test : Model n → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      -(∫ z, f j k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) +
        (∫ z, f i k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ j)) -
        (∫ z, f i j z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ k)) =
          ∫ z, g i j k z*test z)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) (i j k : Fin n) :
    MemSobolev s 2 (nativeDistributionExteriorTwo
      (nativeLocalizedTwoFormDistribution U f (fun i j => (hf i j).1)
        psi hpsi hc hsub) i j k) := by
  obtain ⟨hLp,heq⟩ := nativeLocalBianchi_cutoff_distribution U f g
    (fun i j => (hf i j).1) (fun i j k => (hg i j k).1) hweak psi hpsi hc hsub i j k
  rw [heq]
  exact nativeLocalWeakSystemCutoffSource_memSobolev U
    (nativeLocalBianchiFields f i j k) (nativeLocalBianchiDirections i j k) (g i j k) s
    (nativeLocalBianchiFields_localFourier U f s hf i j k) (hg i j k) psi hpsi hc hsub hLp

theorem nativeLocalizedTwoFormDistribution_memSobolev
    (U : Set (Model n)) (f : Fin n → Fin n → Model n → ℝ) (s : ℝ)
    (hf : ∀ i j, nativeLocalFourierSobolev U (f i j) s)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) (i j : Fin n) :
    MemSobolev s 2 (nativeLocalizedTwoFormDistribution U f (fun i j => (hf i j).1)
      psi hpsi hc hsub i j) :=
  (hf i j).2 psi hpsi hc hsub _

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

import KnotHolonomy.ContractRevision20261029.ActualFormalTransposeFiniteFlux
import KnotHolonomy.ContractRevision20261020.NativeLocalSobolevFour

/-! Identify a coupled source with the actual weak first derivatives of
the SAME value. Original weak partials supply a formal-transpose identity;
uniqueness of local L2 distributions cancels the identical full lower and
coefficient-gradient corrections. No pointwise rough derivative is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualFiniteWeakSourceIdentification
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualFiniteFormalAdjointIdentification ActualFormalTransposeFiniteFlux

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

def finiteWeakFirstOrderValue (a : ι → κ → Model n → ℝ)
    (b f : ι → Model n → ℝ) (G : ι → κ → Model n → ℝ) (z : Model n) : ℝ :=
  (∑ i, ∑ d, a i d z*G i d z) + ∑ i, b i z*f i z

theorem finiteWeakFirstOrderValue_locallyL2
    (U : Set (Model n)) (a : ι → κ → Model n → ℝ)
    (b f : ι → Model n → ℝ) (G : ι → κ → Model n → ℝ)
    (ha : ∀ i d, ContinuousOn (a i d) U) (hb : ∀ i, ContinuousOn (b i) U)
    (hf : ∀ i, LocallyL2 U (f i)) (hG : ∀ i d, LocallyL2 U (G i d)) :
    LocallyL2 U (finiteWeakFirstOrderValue a b f G) := by
  intro P hP hPU
  exact (memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun d _ =>
    nativeCompactContinuous_mul_memLp P hP (G i d) (a i d) (hG i d P hP hPU)
      ((ha i d).mono hPU)))).add
    (memLp_finsetSum _ (fun i _ => nativeCompactContinuous_mul_memLp P hP
      (f i) (b i) (hf i P hP hPU) ((hb i).mono hPU)))

theorem finiteFormalTranspose_weak_of_partials
    (U : Set (Model n)) (hU : IsOpen U)
    (a : ι → κ → Model n → ℝ) (ha : ∀ i d, ContDiffOn ℝ ∞ (a i d) U)
    (b f : ι → Model n → ℝ) (hb : ∀ i, ContinuousOn (b i) U)
    (G : ι → κ → Model n → ℝ)
    (hf : ∀ i, LocallyL2 U (f i)) (hG : ∀ i d, LocallyL2 U (G i d))
    (v : κ → Model n)
    (hweak : ∀ i d (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, G i d z*test z) = -(∫ z, f i z*fderiv ℝ test z (v d)))
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hpc : HasCompactSupport psi)
    (hps : tsupport psi ⊆ U) :
    (∫ z, ∑ i, f i z*finiteFormalTranspose (a i) (b i) psi v z) =
      ∫ z, finiteWeakFirstOrderValue a b f G z*psi z := by
  let p := fun i d z => a i d z*psi z
  have hp (i : ι) (d : κ) : ContDiff ℝ ∞ (p i d) := by
    simpa only [p,mul_comm] using nativeLocalCutoff_contDiff U hU (a i d) (ha i d)
      psi hpsi hps
  have hpcs (i : ι) (d : κ) : tsupport (p i d) ⊆ tsupport psi := tsupport_mul_subset_right
  have hpcp (i : ι) (d : κ) : HasCompactSupport (p i d) := hpc.mul_left
  have hzero : ∀ z ∉ tsupport psi, psi z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hbL (i : ι) := nativeLocallyL2_mul_continuousOn U (f i) (b i) (hf i) (hb i)
  have hIb (i : ι) := nativeLocalL2_testPairing_integrable U _ (hbL i) (tsupport psi)
    hpc hps psi hpsi.continuous.continuousOn hzero
  have haG (i : ι) (d : κ) := nativeLocallyL2_mul_continuousOn U (G i d) (a i d)
    (hG i d) (ha i d).continuousOn
  have hIG (i : ι) (d : κ) := nativeLocalL2_testPairing_integrable U _ (haG i d)
    (tsupport psi) hpc hps psi hpsi.continuous.continuousOn hzero
  have hID (i : ι) (d : κ) : Integrable (fun z => f i z*fderiv ℝ (p i d) z (v d)) := by
    apply nativeLocalL2_testPairing_integrable U _ (hf i) (tsupport (p i d))
      (hpcp i d) ((hpcs i d).trans hps) _
      (((hp i d).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have he (i : ι) (d : κ) : (∫ z, f i z*fderiv ℝ (p i d) z (v d)) =
      -(∫ z, (a i d z*G i d z)*psi z) := by
    have h := hweak i d (p i d) (hp i d) (hpcp i d) ((hpcs i d).trans hps)
    have hmul : (fun z => G i d z*p i d z) = fun z => (a i d z*G i d z)*psi z := by
      funext z
      dsimp only [p]
      ring
    rw [hmul] at h
    linarith
  have hBI := integrable_finsetSum Finset.univ (fun i _ => hIb i)
  have hDI := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun d _ => hID i d))
  have hGI := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun d _ => hIG i d))
  have hleft : (fun z => ∑ i, f i z*finiteFormalTranspose (a i) (b i) psi v z) =
      fun z => (∑ i, (b i z*f i z)*psi z) - ∑ i, ∑ d, f i z*fderiv ℝ (p i d) z (v d) := by
    funext z
    simp only [finiteFormalTranspose,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,p]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : (fun z => finiteWeakFirstOrderValue a b f G z*psi z) =
      fun z => (∑ i, ∑ d, (a i d z*G i d z)*psi z) + ∑ i, (b i z*f i z)*psi z := by
    funext z
    simp only [finiteWeakFirstOrderValue,add_mul,Finset.sum_mul]
  rw [hleft,hright,integral_sub hBI hDI,integral_add hGI hBI,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun d _ => hID i d)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun d _ => hIG i d))]
  simp_rw [integral_finsetSum _ (fun d _ => hID _ d),
    integral_finsetSum _ (fun d _ => hIG _ d),he,Finset.sum_neg_distrib]
  ring

/-- The displayed whole-source divergence equation and actual weak
partials identify its original uncorrected source with the SAME first
order value almost everywhere, retaining every lower coefficient. -/
theorem finiteWeakFirstOrder_source_ae
    (U : Set (Model n)) (hU : IsOpen U)
    (a : ι → κ → Model n → ℝ) (ha : ∀ i d, ContDiffOn ℝ ∞ (a i d) U)
    (b f : ι → Model n → ℝ) (hb : ∀ i, ContinuousOn (b i) U)
    (G : ι → κ → Model n → ℝ)
    (hf : ∀ i, LocallyL2 U (f i)) (hG : ∀ i d, LocallyL2 U (G i d))
    (v : κ → Model n)
    (hweak : ∀ i d (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, G i d z*test z) = -(∫ z, f i z*fderiv ℝ test z (v d)))
    (source : Model n → ℝ) (hs : LocallyL2 U source)
    (hflux : ∀ psi : Model n → ℝ, ContDiff ℝ ∞ psi → HasCompactSupport psi → tsupport psi ⊆ U →
      (∫ z, finiteCorrectedSource a b f source v z*psi z) =
        -(∑ i, ∑ d, ∫ z, (a i d z*f i z)*fderiv ℝ psi z (v d))) :
    ∀ᵐ z ∂(volume : Measure (Model n)), z ∈ U → source z = finiteWeakFirstOrderValue a b f G z := by
  let R := finiteWeakFirstOrderValue a b f G
  have hR := finiteWeakFirstOrderValue_locallyL2 U a b f G (fun i d => (ha i d).continuousOn) hb hf hG
  have hsc := finiteCorrectedSource_locallyL2 U hU a ha b f hb hf source hs v
  have hRc := finiteCorrectedSource_locallyL2 U hU a ha b f hb hf R hR v
  have hdiff : LocallyL2 U (fun z => source z-R z) := fun P hP hPU => (hs P hP hPU).sub (hR P hP hPU)
  have hz := nativeLocallyL2_ae_zero_of_test_identity U hU (fun z => source z-R z) hdiff (by
    intro psi hpsi hpc hps
    have hpred := finiteFormalTranspose_weak_flux U hU a ha b f hb hf R hR v psi hpsi hpc hps
      (finiteFormalTranspose_weak_of_partials U hU a ha b f hb G hf hG v hweak psi hpsi hpc hps)
    have hactual := hflux psi hpsi hpc hps
    have hsi := nativeLocalL2_testPairing_integrable U _ hsc (tsupport psi) hpc hps
      psi hpsi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
    have hRi := nativeLocalL2_testPairing_integrable U _ hRc (tsupport psi) hpc hps
      psi hpsi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
    have he : (fun z => psi z*(source z-R z)) = fun z =>
        finiteCorrectedSource a b f source v z*psi z-finiteCorrectedSource a b f R v z*psi z := by
      funext z
      dsimp only [finiteCorrectedSource]
      ring
    rw [he,integral_sub hsi hRi,hactual,hpred,sub_self])
  filter_upwards [hz] with z hz
  intro hzU
  exact sub_eq_zero.mp (hz hzU)

#print axioms finiteFormalTranspose_weak_of_partials
#print axioms finiteWeakFirstOrder_source_ae
end KnotHolonomy.ContractRevision20261029.ActualFiniteWeakSourceIdentification
end

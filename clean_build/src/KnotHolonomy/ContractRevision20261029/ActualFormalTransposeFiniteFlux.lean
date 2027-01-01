import KnotHolonomy.ContractRevision20261029.ActualFiniteFormalAdjointIdentification
import KnotHolonomy.ContractRevision20261020.NativeWeakPartialLocalL2

/-! The exact finite-flux source obtained from the formal transpose:
source minus the full lower term PLUS the coefficient-derivative term.
All integrability follows from local L2 values and smooth coefficients.
Only fixed coefficients and test functions are differentiated. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualFormalTransposeFiniteFlux
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualFiniteFormalAdjointIdentification

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

def finiteCorrectedSource (a : ι → κ → Model n → ℝ) (b u : ι → Model n → ℝ)
    (g : Model n → ℝ) (v : κ → Model n) (z : Model n) : ℝ :=
  g z - (∑ i : ι, b i z*u i z) +
    ∑ i : ι, ∑ d : κ, fderiv ℝ (a i d) z (v d)*u i z

theorem finiteCorrectedSource_locallyL2
    (U : Set (Model n)) (hU : IsOpen U)
    (a : ι → κ → Model n → ℝ) (ha : ∀ i d, ContDiffOn ℝ ∞ (a i d) U)
    (b u : ι → Model n → ℝ) (hb : ∀ i, ContinuousOn (b i) U)
    (hu : ∀ i, LocallyL2 U (u i)) (g : Model n → ℝ) (hg : LocallyL2 U g)
    (v : κ → Model n) : LocallyL2 U (finiteCorrectedSource a b u g v) := by
  have hder (i : ι) (d : κ) := nativeLocallyL2_mul_continuousOn U (u i)
    (fun z => fderiv ℝ (a i d) z (v d)) (hu i)
    (((ha i d).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  intro P hP hPU
  exact ((hg P hP hPU).sub (memLp_finsetSum _ (fun i _ =>
    nativeCompactContinuous_mul_memLp P hP (u i) (b i) (hu i P hP hPU) ((hb i).mono hPU)))).add
    (memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun d _ => hder i d P hP hPU)))

theorem finiteFormalTranspose_value_product
    (U : Set (Model n)) (hU : IsOpen U)
    (a : κ → Model n → ℝ) (ha : ∀ d, ContDiffOn ℝ ∞ (a d) U)
    (b u psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsiU : tsupport psi ⊆ U) (v : κ → Model n) (z : Model n) :
    u z*finiteFormalTranspose a b psi v z =
      (b z*u z)*psi z -
      (∑ d : κ, (fderiv ℝ (a d) z (v d)*u z)*psi z) -
      ∑ d : κ, (a d z*u z)*fderiv ℝ psi z (v d) := by
  by_cases hz : z ∈ tsupport psi
  · have hp (d : κ) : fderiv ℝ (fun x => a d x*psi x) z (v d) =
        a d z*fderiv ℝ psi z (v d) + fderiv ℝ (a d) z (v d)*psi z := by
      have had := ((ha d).contDiffAt (hU.mem_nhds (hpsiU hz))).differentiableAt (by simp)
      rw [fderiv_fun_mul had (hpsi.differentiable (by simp) z)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    simp only [finiteFormalTranspose,hp,Finset.sum_add_distrib,mul_sub,mul_add,
      Finset.mul_sum]
    have h1 : (∑ d : κ, u z*(a d z*fderiv ℝ psi z (v d))) =
        ∑ d : κ, (a d z*u z)*fderiv ℝ psi z (v d) := by
      apply Finset.sum_congr rfl
      intro d _
      ring
    have h2 : (∑ d : κ, u z*(fderiv ℝ (a d) z (v d)*psi z)) =
        ∑ d : κ, (fderiv ℝ (a d) z (v d)*u z)*psi z := by
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [h1,h2]
    ring
  · have hp0 := image_eq_zero_of_notMem_tsupport hz
    have hd0 : fderiv ℝ psi z = 0 := fderiv_of_notMem_tsupport ℝ hz
    have hprod0 (d : κ) : fderiv ℝ (fun x => a d x*psi x) z = 0 := by
      apply fderiv_of_notMem_tsupport ℝ
      exact fun h => hz (tsupport_mul_subset_right h)
    simp only [finiteFormalTranspose,hp0,hd0,hprod0,ContinuousLinearMap.zero_apply,
      mul_zero,Finset.sum_const_zero,sub_zero]

/-- Exact weak divergence equation with the positive coefficient
correction. This receiver assumes the formal-transpose identity already
proved from actual Green; it does not claim the physical caller by itself. -/
theorem finiteFormalTranspose_weak_flux
    (U : Set (Model n)) (hU : IsOpen U)
    (a : ι → κ → Model n → ℝ) (ha : ∀ i d, ContDiffOn ℝ ∞ (a i d) U)
    (b u : ι → Model n → ℝ) (hb : ∀ i, ContinuousOn (b i) U)
    (hu : ∀ i, LocallyL2 U (u i)) (g : Model n → ℝ) (hg : LocallyL2 U g)
    (v : κ → Model n) (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpc : HasCompactSupport psi) (hpsiU : tsupport psi ⊆ U)
    (hweak : (∫ z, ∑ i : ι, u i z*finiteFormalTranspose (a i) (b i) psi v z) =
      ∫ z, g z*psi z) :
    (∫ z, finiteCorrectedSource a b u g v z*psi z) =
      -(∑ i : ι, ∑ d : κ, ∫ z, (a i d z*u i z)*fderiv ℝ psi z (v d)) := by
  have hpzero : ∀ z ∉ tsupport psi, psi z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hIg := nativeLocalL2_testPairing_integrable U g hg (tsupport psi) hpc hpsiU
    psi hpsi.continuous.continuousOn hpzero
  have hbL (i : ι) := nativeLocallyL2_mul_continuousOn U (u i) (b i) (hu i) (hb i)
  have hIb (i : ι) := nativeLocalL2_testPairing_integrable U _ (hbL i) (tsupport psi)
    hpc hpsiU psi hpsi.continuous.continuousOn hpzero
  have hdL (i : ι) (d : κ) := nativeLocallyL2_mul_continuousOn U (u i)
    (fun z => fderiv ℝ (a i d) z (v d)) (hu i)
    (((ha i d).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  have hId (i : ι) (d : κ) := nativeLocalL2_testPairing_integrable U _ (hdL i d) (tsupport psi)
    hpc hpsiU psi hpsi.continuous.continuousOn hpzero
  have haL (i : ι) (d : κ) := nativeLocallyL2_mul_continuousOn U (u i) (a i d) (hu i) (ha i d).continuousOn
  have hIa (i : ι) (d : κ) : Integrable (fun z => (a i d z*u i z)*fderiv ℝ psi z (v d)) := by
    apply nativeLocalL2_testPairing_integrable U _ (haL i d) (tsupport psi) hpc hpsiU
      (fun z => fderiv ℝ psi z (v d))
      (((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have hfun : (fun z => ∑ i : ι, u i z*finiteFormalTranspose (a i) (b i) psi v z) =
      (fun z => (∑ i : ι, (b i z*u i z)*psi z) -
        (∑ i : ι, ∑ d : κ, (fderiv ℝ (a i d) z (v d)*u i z)*psi z) -
        ∑ i : ι, ∑ d : κ, (a i d z*u i z)*fderiv ℝ psi z (v d)) := by
    funext z
    simp only [finiteFormalTranspose_value_product U hU _ (ha _) _ _ psi hpsi hpsiU v z,
      Finset.sum_sub_distrib]
  have hBI := integrable_finsetSum Finset.univ (fun i _ => hIb i)
  have hDI := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun d _ => hId i d))
  have hAI := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun d _ => hIa i d))
  have hBDI : Integrable (fun z => (∑ i : ι, (b i z*u i z)*psi z) -
      ∑ i : ι, ∑ d : κ, (fderiv ℝ (a i d) z (v d)*u i z)*psi z) := hBI.sub hDI
  rw [hfun,integral_sub hBDI hAI,integral_sub hBI hDI,
    integral_finsetSum _ (fun i _ => hIb i),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun d _ => hId i d)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun d _ => hIa i d))] at hweak
  simp_rw [integral_finsetSum _ (fun d _ => hId _ d),
    integral_finsetSum _ (fun d _ => hIa _ d)] at hweak
  have hleft : (fun z => finiteCorrectedSource a b u g v z*psi z) =
      (fun z => g z*psi z - (∑ i : ι, (b i z*u i z)*psi z) +
        ∑ i : ι, ∑ d : κ, (fderiv ℝ (a i d) z (v d)*u i z)*psi z) := by
    funext z
    simp only [finiteCorrectedSource,add_mul,sub_mul,Finset.sum_mul]
  have hGBI : Integrable (fun z => g z*psi z - ∑ i : ι, (b i z*u i z)*psi z) := hIg.sub hBI
  rw [hleft,integral_add hGBI hDI,integral_sub hIg hBI,
    integral_finsetSum _ (fun i _ => hIb i),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun d _ => hId i d))]
  simp_rw [integral_finsetSum _ (fun d _ => hId _ d)]
  linarith

#print axioms finiteCorrectedSource_locallyL2
#print axioms finiteFormalTranspose_value_product
#print axioms finiteFormalTranspose_weak_flux
end KnotHolonomy.ContractRevision20261029.ActualFormalTransposeFiniteFlux
end

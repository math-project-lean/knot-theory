import KnotHolonomy.ContractRevision20261029.ActualFiniteFluxDistribution

/-! Compact localization of the SAME finite weak flux equation. Its
complete source is chi*source + sum (d chi)*flux; every product is proved
L2 and every integral split is justified. No component derivative or
local H1 is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualLocalFluxDistribution
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualFiniteFluxDistribution

variable {n : ℕ} {ι : Type*} [Fintype ι]

def actualLocalizedFluxSource (flux : ι → Model n → ℝ) (source : Model n → ℝ)
    (v : ι → Model n) (chi : Model n → ℝ) (z : Model n) : ℝ :=
  chi z*source z + ∑ i, fderiv ℝ chi z (v i)*flux i z

theorem actualLocalFlux_cutoff_memLp
    (U : Set (Model n)) (flux : ι → Model n → ℝ) (source : Model n → ℝ) (v : ι → Model n)
    (hf : ∀ i, LocallyL2 U (flux i)) (hs : LocallyL2 U source)
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hc : HasCompactSupport chi) (hsub : tsupport chi ⊆ U) :
    (∀ i, MemLp (fun z => chi z*flux i z) 2 volume) ∧
      MemLp (actualLocalizedFluxSource flux source v chi) 2 volume := by
  classical
  have hz (z : Model n) (h : z ∉ tsupport chi) : chi z = 0 :=
    image_eq_zero_of_notMem_tsupport h
  have hdcont (i : ι) : Continuous (fun z => fderiv ℝ chi z (v i)) :=
    (hchi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdzero (i : ι) (z : Model n) (h : z ∉ tsupport chi) :
      fderiv ℝ chi z (v i) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ h]
    rfl
  refine ⟨fun i => nativeLocallyL2_compact_mul_memLp U (flux i) chi (hf i)
    (tsupport chi) hc hsub hchi.continuous.continuousOn hz,?_⟩
  have hsource := nativeLocallyL2_compact_mul_memLp U source chi hs
    (tsupport chi) hc hsub hchi.continuous.continuousOn hz
  have hflux (i : ι) : MemLp (fun z => fderiv ℝ chi z (v i)*flux i z) 2 volume :=
    nativeLocallyL2_compact_mul_memLp U (flux i) (fun z => fderiv ℝ chi z (v i)) (hf i)
      (tsupport chi) hc hsub (hdcont i).continuousOn (hdzero i)
  exact hsource.add (memLp_finsetSum Finset.univ (fun i _ => hflux i))

theorem actualLocalFlux_cutoff_allSmooth
    (U : Set (Model n)) (flux : ι → Model n → ℝ) (source : Model n → ℝ) (v : ι → Model n)
    (hf : ∀ i, LocallyL2 U (flux i)) (hs : LocallyL2 U source)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U →
      (∫ z, source z*test z) = -(∑ i, ∫ z, flux i z*fderiv ℝ test z (v i)))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hc : HasCompactSupport chi) (hsub : tsupport chi ⊆ U)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test) :
    (∫ z, actualLocalizedFluxSource flux source v chi z*test z) =
      -(∑ i, ∫ z, (chi z*flux i z)*fderiv ℝ test z (v i)) := by
  classical
  have hDchi (i : ι) : Continuous (fun z => fderiv ℝ chi z (v i)) :=
    (hchi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDtest (i : ι) : Continuous (fun z => fderiv ℝ test z (v i)) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI1 : Integrable (fun z => source z*(chi z*test z)) :=
    nativeLocalL2_testPairing_integrable U source hs (tsupport chi) hc hsub
      (fun z => chi z*test z) (hchi.continuous.mul htest.continuous).continuousOn
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,zero_mul])
  have hI2 (i : ι) : Integrable (fun z => flux i z*(fderiv ℝ chi z (v i)*test z)) :=
    nativeLocalL2_testPairing_integrable U (flux i) (hf i) (tsupport chi) hc hsub
      (fun z => fderiv ℝ chi z (v i)*test z) ((hDchi i).mul htest.continuous).continuousOn
      (fun z hz => by rw [fderiv_of_notMem_tsupport ℝ hz]; simp only [zero_apply,zero_mul])
  have hI3 (i : ι) : Integrable (fun z => flux i z*(chi z*fderiv ℝ test z (v i))) :=
    nativeLocalL2_testPairing_integrable U (flux i) (hf i) (tsupport chi) hc hsub
      (fun z => chi z*fderiv ℝ test z (v i)) (hchi.continuous.mul (hDtest i)).continuousOn
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,zero_mul])
  have hprod := hweak (chi*test) (hchi.mul htest) hc.mul_right
    (tsupport_mul_subset_left.trans hsub)
  have hterm (i : ι) :
      (∫ z, flux i z*fderiv ℝ (chi*test) z (v i)) =
        (∫ z, flux i z*(chi z*fderiv ℝ test z (v i))) +
        (∫ z, flux i z*(fderiv ℝ chi z (v i)*test z)) := by
    have hfun : (fun z => flux i z*fderiv ℝ (chi*test) z (v i)) =
        (fun z => flux i z*(chi z*fderiv ℝ test z (v i)) +
          flux i z*(fderiv ℝ chi z (v i)*test z)) := by
      funext z
      rw [fderiv_mul (hchi.differentiable (by simp) z) (htest.differentiable (by simp) z)]
      simp only [ContinuousLinearMap.add_apply,smul_apply,smul_eq_mul,Pi.add_apply]
      ring
    rw [hfun,integral_add (hI3 i) (hI2 i)]
  simp_rw [hterm] at hprod
  rw [Finset.sum_add_distrib] at hprod
  have hleft : (fun z => actualLocalizedFluxSource flux source v chi z*test z) =
      (fun z => source z*(chi z*test z) +
        ∑ i, flux i z*(fderiv ℝ chi z (v i)*test z)) := by
    funext z
    simp only [actualLocalizedFluxSource,add_mul,Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i hi
      ring
  calc
    _ = (∫ z, source z*(chi z*test z)) +
        ∑ i, ∫ z, flux i z*(fderiv ℝ chi z (v i)*test z) := by
      rw [hleft,integral_add hI1 (integrable_finsetSum Finset.univ (fun i _ => hI2 i)),
        integral_finsetSum Finset.univ (fun i _ => hI2 i)]
    _ = -(∑ i, ∫ z, flux i z*(chi z*fderiv ℝ test z (v i))) := by
      change (∫ z, source z*(chi z*test z)) = _ at hprod
      linarith
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by ring)

/-- The compact weak equation becomes the exact global distributional
equation with the same fluxes and the full cutoff source. -/
theorem actualLocalFlux_cutoff_distribution
    (U : Set (Model n)) (flux : ι → Model n → ℝ) (source : Model n → ℝ) (v : ι → Model n)
    (hf : ∀ i, LocallyL2 U (flux i)) (hs : LocallyL2 U source)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U →
      (∫ z, source z*test z) = -(∑ i, ∫ z, flux i z*fderiv ℝ test z (v i)))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hc : HasCompactSupport chi) (hsub : tsupport chi ⊆ U) :
    let hLp := actualLocalFlux_cutoff_memLp U flux source v hf hs chi hchi hc hsub
    (∑ i, ∂_{v i} (nativeRealL2Distribution (fun z => chi z*flux i z) (hLp.1 i))) =
      nativeRealL2Distribution (actualLocalizedFluxSource flux source v chi) hLp.2 := by
  dsimp only
  apply actualRealL2Distribution_divergence
  intro test htest
  exact actualLocalFlux_cutoff_allSmooth U flux source v hf hs hweak chi hchi hc hsub test htest

#print axioms actualLocalFlux_cutoff_memLp
#print axioms actualLocalFlux_cutoff_allSmooth
#print axioms actualLocalFlux_cutoff_distribution
end KnotHolonomy.ContractRevision20261029.ActualLocalFluxDistribution
end

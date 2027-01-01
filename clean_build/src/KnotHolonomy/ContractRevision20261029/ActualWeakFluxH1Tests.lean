import KnotHolonomy.ContractRevision20261029.ActualLocalH1GraphApproximation

/-! Extend the proved local coupled weak flux equation to compact H1
tests using actual smooth graph approximants. All local L2 pairings are
absolute L1; no regularity of the flux and no new density hypothesis is
required. This is the local passage needed for maximal/maximal Green. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualWeakFluxH1Tests
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualLocalH1GraphApproximation L2WeakPairingLimit

variable {n : ℕ}

theorem actualSupportedPairing_indicator
    (P : Set (Model n)) (f g : Model n → ℝ) (hg : support g ⊆ P) :
    (fun z => inner ℝ (g z) (P.indicator f z)) = fun z => f z*g z := by
  classical
  funext z
  rw [Real.inner_apply]
  by_cases hz : z ∈ P
  · rw [indicator_of_mem hz,mul_comm]
  · have hg0 : g z = 0 := notMem_support.mp (fun hh => hz (hg hh))
    rw [hg0,mul_zero,zero_mul]

theorem actualSupportedLocalL2_pairing_integrable
    (P : Set (Model n)) (hP : MeasurableSet P) (f g : Model n → ℝ)
    (hf : MemLp f 2 (volume.restrict P)) (hg : MemLp g 2 volume)
    (hgs : support g ⊆ P) : Integrable (fun z => f z*g z) := by
  have hpi : MemLp (P.indicator f) 2 volume := (memLp_indicator_iff_restrict hP).mpr hf
  have h := memLp_two_inner_integrable (volume : Measure (Model n)) hg hpi
  rwa [actualSupportedPairing_indicator P f g hgs] at h

theorem actualSupportedLocalL2_pairing_tendsto
    (P : Set (Model n)) (hP : MeasurableSet P)
    (f : Model n → ℝ) (a : ℕ → Model n → ℝ) (g : Model n → ℝ)
    (hf : MemLp f 2 (volume.restrict P)) (ha : ∀ N, MemLp (a N) 2 volume)
    (hg : MemLp g 2 volume) (has : ∀ N, support (a N) ⊆ P) (hgs : support g ⊆ P)
    (hconv : Tendsto (fun N => eLpNorm (a N-g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ z, f z*a N z) atTop (𝓝 (∫ z, f z*g z)) := by
  have hpi : MemLp (P.indicator f) 2 volume := (memLp_indicator_iff_restrict hP).mpr hf
  have h := tendsto_integral_inner_of_eLpNorm (volume : Measure (Model n)) ha hg hpi hconv
  simpa only [actualSupportedPairing_indicator P f _ (has _),
    actualSupportedPairing_indicator P f g hgs] using h

/-- The SAME coupled local weak flux equation admits every compact
cutoff of a local H1 scalar as a test, with genuine L2 weak partials.
The finite directions are literal coordinate directions, allowing
repeated directions such as the original (j,d) flux index. -/
theorem actualLocalFlux_compact_H1_test
    {ι : Type*} [Fintype ι] (dir : ι → Fin n)
    (U : Set (Model n)) (hU : IsOpen U)
    (flux : ι → Model n → ℝ) (source : Model n → ℝ)
    (hflux : ∀ i, LocallyL2 U (flux i)) (hsource : LocallyL2 U source)
    (hweak : ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, source z*test z) =
        -(∑ i, ∫ z, flux i z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ (dir i))))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) (f : Model n → ℝ)
    (hf : nativeLocalFourierSobolev U f 1) :
    ∃ g : Fin n → Model n → ℝ,
      (∀ d, MemLp (g d) 2 volume) ∧
      (∀ d (test : Model n → ℝ), ContDiff ℝ ∞ test →
        (∫ z, g d z*test z) =
          -(∫ z, (chi z*f z)*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ d))) ∧
      Integrable (fun z => source z*(chi z*f z)) ∧
      (∀ i, Integrable (fun z => flux i z*g (dir i) z)) ∧
      (∫ z, source z*(chi z*f z)) = -(∑ i, ∫ z, flux i z*g (dir i) z) := by
  obtain ⟨P,hP,hPU,hchiP,happrox⟩ := exists_actualLocalH1_compact_graph_sequence U hU
    chi hchi hc hsub
  obtain ⟨a,g,ha,has,hac,haL,haD,hg,hgs,hconv,hconvD,hgw⟩ := happrox f hf
  have hFL := nativeLocalFourierSobolev_cutoff_memLp hf chi hchi hc hsub
  have hFs : support (fun z => chi z*f z) ⊆ P := by
    intro z hz
    apply hchiP
    apply subset_tsupport
    intro hh
    exact hz (by change chi z*f z = 0; rw [hh,zero_mul])
  have haDs (N : ℕ) (d : Fin n) :
      support (fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ d)) ⊆ P := by
    intro z hz
    by_contra hnot
    have hD : fderiv ℝ (a N) z = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun hh => hnot (has N hh))
    exact hz (by change fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ d) = 0; rw [hD]; rfl)
  have hleft := actualSupportedLocalL2_pairing_tendsto P hP.measurableSet source a
    (fun z => chi z*f z) (hsource P hP hPU) haL hFL
    (fun N z hz => has N (subset_tsupport (a N) hz)) hFs hconv
  have hright (i : ι) := actualSupportedLocalL2_pairing_tendsto P hP.measurableSet
    (flux i) (fun N z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ (dir i)))
    (g (dir i)) (hflux i P hP hPU) (fun N => haD N (dir i)) (hg (dir i))
    (fun N => haDs N (dir i)) (hgs (dir i)) (hconvD (dir i))
  have hsum := (tendsto_finset_sum Finset.univ (fun i _ => hright i)).neg
  have hsame (N : ℕ) := hweak (a N) (ha N) (hac N) ((has N).trans hPU)
  refine ⟨g,hg,hgw,?_,?_,?_⟩
  · exact actualSupportedLocalL2_pairing_integrable P hP.measurableSet source _
      (hsource P hP hPU) hFL hFs
  · intro i
    exact actualSupportedLocalL2_pairing_integrable P hP.measurableSet (flux i) _
      (hflux i P hP hPU) (hg (dir i)) (hgs (dir i))
  · exact tendsto_nhds_unique hleft (by simpa only [← hsame] using hsum)

#print axioms actualSupportedLocalL2_pairing_tendsto
#print axioms actualLocalFlux_compact_H1_test
end KnotHolonomy.ContractRevision20261029.ActualWeakFluxH1Tests
end

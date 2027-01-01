import KnotHolonomy.ContractRevision20261029.ActualLocalWeakGraphApproximation
import KnotHolonomy.ContractRevision20261029.ActualWeakFluxH1Tests

/-! Extend a coupled weak flux identity to the SAME prescribed genuine
weak partials of a rough test. The complete cutoff derivative is kept,
and actual common-support graph approximation supplies every passage
to the limit. There is no separate H1 or density premise. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualWeakFluxPrescribedTests
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualLocalWeakGraphApproximation ActualWeakFluxH1Tests

variable {n : ℕ}

theorem actualLocalFlux_compact_prescribed_test
    {ι : Type*} [Fintype ι] (dir : ι → Fin n)
    (U : Set (Model n)) (hU : IsOpen U)
    (flux : ι → Model n → ℝ) (source : Model n → ℝ)
    (hflux : ∀ i, LocallyL2 U (flux i)) (hsource : LocallyL2 U source)
    (hweak : ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, source z*test z) =
        -(∑ i, ∫ z, flux i z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ (dir i))))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) (f : Model n → ℝ) (df : Fin n → Model n → ℝ)
    (hf : LocallyL2 U f) (hdf : ∀ d, LocallyL2 U (df d))
    (hwf : ∀ d (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df d z*test z) =
        -(∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ d))) :
    Integrable (fun z => source z*(chi z*f z)) ∧
      (∀ i, Integrable (fun z => flux i z*(chi z*df (dir i) z+
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ (dir i))*f z))) ∧
      (∫ z, source z*(chi z*f z)) = -(∑ i, ∫ z, flux i z*(chi z*df (dir i) z+
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ (dir i))*f z)) := by
  obtain ⟨P,hP,hPU,hchiP,hseq⟩ := exists_actualLocalWeak_compact_graph_sequence U hU chi hchi hc hsub
  obtain ⟨a,ha,has,hac,haL,haD,hconv,hconvD⟩ := hseq f df hf hdf hwf
  let D := fun d z => chi z*df d z+fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ d)*f z
  have hF : MemLp (fun z => chi z*f z) 2 volume :=
    nativeLocallyL2_compact_mul_memLp U f chi hf (tsupport chi) hc hsub
      hchi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hD (d : Fin n) : MemLp (D d) 2 volume :=
    (nativeLocalWeakDirectional_cutoff_memLp U f (df d) (EuclideanSpace.basisFun (Fin n) ℝ d)
      hf (hdf d) chi hchi hc hsub).2
  have hFs : support (fun z => chi z*f z) ⊆ P := by
    intro z hz
    apply hchiP
    apply subset_tsupport
    intro hh
    exact hz (by change chi z*f z=0; rw [hh,zero_mul])
  have hDs (d : Fin n) : support (D d) ⊆ P := by
    intro z hz
    by_contra hzP
    have hzchi : z ∉ tsupport chi := fun h => hzP (hchiP h)
    apply hz
    dsimp only [D]
    rw [image_eq_zero_of_notMem_tsupport hzchi,fderiv_of_notMem_tsupport ℝ hzchi]
    simp
  have haDs (N : ℕ) (d : Fin n) : support (fun z => fderiv ℝ (a N) z
      (EuclideanSpace.basisFun (Fin n) ℝ d)) ⊆ P := by
    intro z hz
    by_contra hzP
    have hzts : z ∉ tsupport (a N) := fun h => hzP (has N h)
    apply hz
    change fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ d)=0
    rw [fderiv_of_notMem_tsupport ℝ hzts]
    rfl
  have hleft := actualSupportedLocalL2_pairing_tendsto P hP.measurableSet source a
    (fun z => chi z*f z) (hsource P hP hPU) haL hF
    (fun N z hz => has N (subset_tsupport (a N) hz)) hFs hconv
  have hright (i : ι) := actualSupportedLocalL2_pairing_tendsto P hP.measurableSet (flux i)
    (fun N z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ (dir i))) (D (dir i))
    (hflux i P hP hPU) (fun N => haD N (dir i)) (hD (dir i))
    (fun N => haDs N (dir i)) (hDs (dir i)) (hconvD (dir i))
  refine ⟨actualSupportedLocalL2_pairing_integrable P hP.measurableSet source _
    (hsource P hP hPU) hF hFs,?_,?_⟩
  · intro i
    exact actualSupportedLocalL2_pairing_integrable P hP.measurableSet (flux i) _
      (hflux i P hP hPU) (hD (dir i)) (hDs (dir i))
  · have hsum := (tendsto_finset_sum Finset.univ (fun i _ => hright i)).neg
    have hsame (N : ℕ) := hweak (a N) (ha N) (hac N) ((has N).trans hPU)
    exact tendsto_nhds_unique hleft (by simpa only [← hsame] using hsum)

#print axioms actualLocalFlux_compact_prescribed_test
end KnotHolonomy.ContractRevision20261029.ActualWeakFluxPrescribedTests
end

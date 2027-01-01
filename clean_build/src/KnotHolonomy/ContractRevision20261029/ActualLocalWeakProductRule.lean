import KnotHolonomy.ContractRevision20261029.ActualLocalWeakGraphApproximation
import KnotHolonomy.ContractRevision20261029.ActualWeakFluxH1Tests

/-! The local Green product rule for two actual rough weak fields.
Both derivatives are prescribed genuine local L2 weak partials. Compact
smooth approximation is proved, and the complete cutoff derivative term
remains. This is the scalar input to the original metric Green sum. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualLocalWeakProductRule
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualLocalWeakGraphApproximation ActualWeakFluxH1Tests

variable {n : ℕ}

theorem actualLocalWeak_product_test
    (U : Set (Model n)) (hU : IsOpen U) (f df g : Model n → ℝ)
    (dg : Fin n → Model n → ℝ) (i : Fin n)
    (hf : LocallyL2 U f) (hdf : LocallyL2 U df)
    (hg : LocallyL2 U g) (hdg : ∀ d, LocallyL2 U (dg d))
    (hwf : ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df z*test z) =
        -(∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)))
    (hwg : ∀ d (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, dg d z*test z) =
        -(∫ z, g z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ d)))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) :
    Integrable (fun z => df z*(chi z*g z)) ∧
      Integrable (fun z => f z*(chi z*dg i z+
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*g z)) ∧
      (∫ z, df z*(chi z*g z)) = -(∫ z, f z*(chi z*dg i z+
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*g z)) := by
  obtain ⟨P,hP,hPU,hchiP,hseq⟩ := exists_actualLocalWeak_compact_graph_sequence U hU chi hchi hc hsub
  obtain ⟨a,ha,has,hac,haL,haD,hconv,hconvD⟩ := hseq g dg hg hdg hwg
  let D := fun z => chi z*dg i z+fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*g z
  have hL := nativeLocalWeakDirectional_cutoff_memLp U g (dg i)
    (EuclideanSpace.basisFun (Fin n) ℝ i) hg (hdg i) chi hchi hc hsub
  have hgs : support (fun z => chi z*g z) ⊆ P := by
    intro z hz
    apply hchiP
    apply subset_tsupport
    intro hh
    exact hz (by change chi z*g z=0; rw [hh,zero_mul])
  have hDs : support D ⊆ P := by
    intro z hz
    by_contra hzP
    have hzchi : z ∉ tsupport chi := fun h => hzP (hchiP h)
    apply hz
    dsimp only [D]
    rw [image_eq_zero_of_notMem_tsupport hzchi,fderiv_of_notMem_tsupport ℝ hzchi]
    simp
  have haDs (N : ℕ) : support (fun z => fderiv ℝ (a N) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)) ⊆ P := by
    intro z hz
    by_contra hzP
    have hzts : z ∉ tsupport (a N) := fun h => hzP (has N h)
    apply hz
    change fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)=0
    rw [fderiv_of_notMem_tsupport ℝ hzts]
    rfl
  have hleft := actualSupportedLocalL2_pairing_tendsto P hP.measurableSet df a
    (fun z => chi z*g z) (hdf P hP hPU) haL hL.1
    (fun N z hz => has N (subset_tsupport (a N) hz)) hgs hconv
  have hright := (actualSupportedLocalL2_pairing_tendsto P hP.measurableSet f
    (fun N z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) D
    (hf P hP hPU) (fun N => haD N i) hL.2 haDs hDs (hconvD i)).neg
  refine ⟨actualSupportedLocalL2_pairing_integrable P hP.measurableSet df _
    (hdf P hP hPU) hL.1 hgs,
    actualSupportedLocalL2_pairing_integrable P hP.measurableSet f D
      (hf P hP hPU) hL.2 hDs,?_⟩
  have hsame (N : ℕ) := hwf (a N) (ha N) (hac N) ((has N).trans hPU)
  exact tendsto_nhds_unique hleft (by simpa only [← hsame] using hright)

theorem actualLocalWeak_product_rule
    (U : Set (Model n)) (hU : IsOpen U) (f df g : Model n → ℝ)
    (dg : Fin n → Model n → ℝ) (i : Fin n)
    (hf : LocallyL2 U f) (hdf : LocallyL2 U df)
    (hg : LocallyL2 U g) (hdg : ∀ d, LocallyL2 U (dg d))
    (hwf : ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df z*test z) =
        -(∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)))
    (hwg : ∀ d (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, dg d z*test z) =
        -(∫ z, g z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ d)))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) :
    Integrable (fun z => chi z*(df z*g z+f z*dg i z)) ∧
      Integrable (fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*(f z*g z)) ∧
      (∫ z, chi z*(df z*g z+f z*dg i z)) =
        -(∫ z, fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*(f z*g z)) := by
  obtain ⟨h1,hall,he⟩ := actualLocalWeak_product_test U hU f df g dg i hf hdf hg hdg hwf hwg chi hchi hc hsub
  have hcg : MemLp (fun z => chi z*dg i z) 2 volume :=
    nativeLocallyL2_compact_mul_memLp U (dg i) chi (hdg i) (tsupport chi) hc hsub
      hchi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hcs : support (fun z => chi z*dg i z) ⊆ tsupport chi := by
    intro z hz
    apply subset_tsupport
    intro hh
    exact hz (by change chi z*dg i z=0; rw [hh,zero_mul])
  have h2 := actualSupportedLocalL2_pairing_integrable (tsupport chi) (isClosed_tsupport chi).measurableSet
    f _ (hf (tsupport chi) hc hsub) hcg hcs
  have h3 : Integrable (fun z => f z*(fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*g z)) := by
    convert hall.sub h2 using 1
    funext z
    simp only [Pi.sub_apply]
    ring
  have hsum : (fun z => chi z*(df z*g z+f z*dg i z)) =
      fun z => df z*(chi z*g z)+f z*(chi z*dg i z) := by funext z; ring
  have hlast : (fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*(f z*g z)) =
      fun z => f z*(fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*g z) := by funext z; ring
  rw [hsum,hlast]
  refine ⟨h1.add h2,h3,?_⟩
  have hr : (fun z => f z*(chi z*dg i z+fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*g z)) =
      fun z => f z*(chi z*dg i z)+f z*(fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*g z) := by
    funext z
    ring
  rw [hr,integral_add h2 h3] at he
  rw [integral_add h1 h2]
  linarith only [he]

#print axioms actualLocalWeak_product_test
#print axioms actualLocalWeak_product_rule
end KnotHolonomy.ContractRevision20261029.ActualLocalWeakProductRule
end

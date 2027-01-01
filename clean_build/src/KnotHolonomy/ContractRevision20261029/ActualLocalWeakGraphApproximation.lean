import KnotHolonomy.ContractRevision20261029.ActualLocalH1GraphApproximation
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierDerivativeGain

/-! Compact graph approximation of the SAME prescribed genuine weak
partials. Distributional uniqueness identifies the derivatives obtained
from the Schwartz approximation with the literal cutoff product formula.
The common support is chosen before the value and its weak partials. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualLocalWeakGraphApproximation
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualLocalH1GraphApproximation

variable {n : ℕ}

theorem actualRealL2_weak_partial_unique
    (f g h : Model n → ℝ) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) (v : Model n)
    (hwg : ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      (∫ z, g z*test z) = -(∫ z, f z*fderiv ℝ test z v))
    (hwh : ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      (∫ z, h z*test z) = -(∫ z, f z*fderiv ℝ test z v)) :
    g =ᵐ[volume] h := by
  have hz := nativeLocallyL2_ae_zero_of_test_identity univ isOpen_univ (g-h)
    (fun P _ _ => (hg.sub hh).restrict P) (by
      intro test htest htc _
      have ht : MemLp test 2 volume := htest.continuous.memLp_of_hasCompactSupport htc
      have he : (fun z => test z*(g-h) z) = fun z => g z*test z-h z*test z := by
        funext z
        dsimp only [Pi.sub_apply]
        ring
      have hIg : Integrable (fun z => g z*test z) volume := hg.integrable_mul ht
      have hIh : Integrable (fun z => h z*test z) volume := hh.integrable_mul ht
      rw [he,integral_sub hIg hIh,hwg test htest htc,hwh test htest htc,sub_self])
  filter_upwards [hz] with z hz
  exact sub_eq_zero.mp (hz (mem_univ z))

theorem exists_actualLocalWeak_compact_graph_sequence
    (U : Set (Model n)) (hU : IsOpen U)
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) :
    ∃ P : Set (Model n), IsCompact P ∧ P ⊆ U ∧ tsupport chi ⊆ P ∧
      ∀ (f : Model n → ℝ) (df : Fin n → Model n → ℝ),
        LocallyL2 U f → (∀ i, LocallyL2 U (df i)) →
        (∀ i (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ U → (∫ z, df i z*test z) =
            -(∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))) →
        ∃ a : ℕ → Model n → ℝ,
          (∀ N, ContDiff ℝ ∞ (a N)) ∧ (∀ N, tsupport (a N) ⊆ P) ∧
          (∀ N, HasCompactSupport (a N)) ∧ (∀ N, MemLp (a N) 2 volume) ∧
          (∀ N i, MemLp (fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 volume) ∧
          Tendsto (fun N => eLpNorm (a N-(fun z => chi z*f z)) 2 volume) atTop (𝓝 0) ∧
          ∀ i, Tendsto (fun N => eLpNorm
            ((fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i))-
              (fun z => chi z*df i z+fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*f z))
            2 volume) atTop (𝓝 0) := by
  obtain ⟨P,hP,hPU,hchiP,hseq⟩ := exists_actualLocalH1_compact_graph_sequence U hU chi hchi hc hsub
  refine ⟨P,hP,hPU,hchiP,?_⟩
  intro f df hf hdf hweak
  have hH1 : nativeLocalFourierSobolev U f 1 := by
    simpa only [zero_add] using nativeLocalFourierSobolev_gain_of_weakPartials U f df 0
      (nativeLocalFourierSobolev_order_zero U f hf)
      (fun i => nativeLocalFourierSobolev_order_zero U (df i) (hdf i)) hweak
  obtain ⟨a,g,ha,has,hac,haL,haD,hg,hgs,hconv,hconvD,hwg⟩ := hseq f hH1
  refine ⟨a,ha,has,hac,haL,haD,hconv,?_⟩
  intro i
  let D : Model n → ℝ := fun z => chi z*df i z+
    fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*f z
  have hD : MemLp D 2 volume :=
    (nativeLocalWeakDirectional_cutoff_memLp U f (df i) (EuclideanSpace.basisFun (Fin n) ℝ i)
      hf (hdf i) chi hchi hc hsub).2
  have he : g i =ᵐ[volume] D := actualRealL2_weak_partial_unique
    (fun z => chi z*f z) (g i) D (hg i) hD (EuclideanSpace.basisFun (Fin n) ℝ i)
    (fun test htest _ => hwg i test htest)
    (fun test htest _ => nativeLocalWeakDirectional_cutoff_allSmooth_test_identity
      U f (df i) (EuclideanSpace.basisFun (Fin n) ℝ i) hf (hdf i) (hweak i)
      chi hchi hc hsub test htest)
  convert hconvD i using 1
  funext N
  apply eLpNorm_congr_ae
  filter_upwards [he] with z hz
  exact congrArg (fun t => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)-t) hz.symm

#print axioms actualRealL2_weak_partial_unique
#print axioms exists_actualLocalWeak_compact_graph_sequence
end KnotHolonomy.ContractRevision20261029.ActualLocalWeakGraphApproximation
end

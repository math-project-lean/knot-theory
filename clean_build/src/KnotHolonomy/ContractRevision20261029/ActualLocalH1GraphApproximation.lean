import KnotHolonomy.ContractRevision20261029.ActualCompactH1GraphApproximation

/-! A common compact support is selected inside the original open
domain before the rough H1 function. The same cutoff value then has an
actual smooth graph approximation supported in that common compact set. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualLocalH1GraphApproximation
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualCompactH1GraphApproximation

variable {n : ℕ}

theorem exists_actualLocalH1_compact_graph_sequence
    (U : Set (Model n)) (hU : IsOpen U)
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) :
    ∃ P : Set (Model n), IsCompact P ∧ P ⊆ U ∧ tsupport chi ⊆ P ∧
      ∀ f : Model n → ℝ, nativeLocalFourierSobolev U f 1 →
        ∃ (a : ℕ → Model n → ℝ) (g : Fin n → Model n → ℝ),
          (∀ N, ContDiff ℝ ∞ (a N)) ∧ (∀ N, tsupport (a N) ⊆ P) ∧
          (∀ N, HasCompactSupport (a N)) ∧ (∀ N, MemLp (a N) 2 volume) ∧
          (∀ N i, MemLp (fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 volume) ∧
          (∀ i, MemLp (g i) 2 volume) ∧ (∀ i, support (g i) ⊆ P) ∧
          Tendsto (fun N => eLpNorm (a N-(fun z => chi z*f z)) 2 volume) atTop (𝓝 0) ∧
          (∀ i, Tendsto (fun N => eLpNorm
            ((fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i))-g i) 2 volume)
              atTop (𝓝 0)) ∧
          (∀ i (test : Model n → ℝ), ContDiff ℝ ∞ test →
            (∫ z, g i z*test z) =
              -(∫ z, (chi z*f z)*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))) := by
  obtain ⟨eta,heta,hec,hes,heone,_⟩ := nativeCompactCutoff_exists (tsupport chi) U hc hU hsub
  have hchiP : tsupport chi ⊆ tsupport eta := by
    intro z hz
    apply subset_tsupport
    rw [mem_support,heone z hz]
    exact one_ne_zero
  refine ⟨tsupport eta,hec,hes,hchiP,?_⟩
  intro f hf
  have hLp := nativeLocalFourierSobolev_cutoff_memLp hf chi hchi hc hsub
  have hSob := hf.2 chi hchi hc hsub hLp
  obtain ⟨a,g,ha,has,hac,haL,haD,hg,hgs,hca,hcD,hweak⟩ :=
    actualRealH1_compact_graph_sequence (fun z => chi z*f z) hLp hSob eta heta hec
  have he : (fun z => eta z*(chi z*f z)) = fun z => chi z*f z := by
    funext z
    by_cases hz : z ∈ tsupport chi
    · rw [heone z hz,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,mul_zero]
  rw [he] at hca
  refine ⟨a,g,ha,has,hac,haL,haD,hg,hgs,hca,hcD,?_⟩
  intro i test htest
  have h := hweak i test htest
  change (∫ z, g i z*test z) = -(∫ z,
    (fun x => eta x*(chi x*f x)) z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) at h
  rw [he] at h
  exact h

#print axioms exists_actualLocalH1_compact_graph_sequence
end KnotHolonomy.ContractRevision20261029.ActualLocalH1GraphApproximation
end

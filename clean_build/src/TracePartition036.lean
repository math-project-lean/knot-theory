import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set Filter Topology MeasureTheory
open scoped BigOperators Topology

private theorem partition_image_compact {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    (e : OpenPartialHomeomorph X M) (he : e.source = univ) {K : Set X} (hk : IsCompact K) :
    IsCompact (e '' K) :=
  hk.image_of_continuousOn (e.continuousOn.mono (he.symm ▸ subset_univ K))

theorem partition_term {M X : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    (e : OpenPartialHomeomorph X M) (he : e.source = univ) (K : Set X) (hk : IsCompact K)
    (w : X → ℝ) (hw : Continuous w) (F : M → ℝ) (hf : Continuous F)
    (hF : ∀ p, F p ≠ 0 → p ∈ e '' K) :
    Continuous (fun p => w (e.symm p) * F p) := by
  have hImage : IsCompact (e '' K) := partition_image_compact e he hk
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p ∈ e.target
  · exact ((hw.comp_continuousOn e.continuousOn_symm).mul hf.continuousOn).continuousAt
      (e.open_target.mem_nhds hp)
  · have hpImage : p ∉ e '' K := by
      rintro ⟨x, _, rfl⟩
      exact hp (e.map_source (he.symm ▸ mem_univ x))
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hImage.isClosed.isOpen_compl.eventually_mem hpImage] with q hq
    have hZero : F q = 0 := by
      by_contra hne
      exact hq (hF q hne)
    simp only [hZero, mul_zero]

theorem partition_integral {M X ι : Type*} [TopologicalSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] [TopologicalSpace X] [Fintype ι]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (e : OpenPartialHomeomorph X M) (he : e.source = univ) (K : Set X) (hk : IsCompact K)
    (w : ι → X → ℝ) (hw : ∀ i, Continuous (w i)) (hs : ∀ p ∈ K, ∑ᶠ i, w i p = 1)
    (F : M → ℝ) (hf : Continuous F) (hF : ∀ p, F p ≠ 0 → p ∈ e '' K) :
    (∑ i, ∫ p, w i (e.symm p) * F p ∂μ) = ∫ p, F p ∂μ := by
  classical
  have hImage : IsCompact (e '' K) := partition_image_compact e he hk
  have hInt (i : ι) : Integrable (fun p => w i (e.symm p) * F p) μ := by
    apply (partition_term e he K hk (w i) (hw i) F hf hF).integrable_of_hasCompactSupport
    apply hImage.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hImage.isClosed
    intro p hp
    apply hF p
    intro hZero
    exact hp (by simp only [hZero, mul_zero])
  rw [← integral_finsetSum Finset.univ (fun i _ => hInt i)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun p => ?_)
  by_cases hp : F p = 0
  · simp only [hp, mul_zero, Finset.sum_const_zero]
  · obtain ⟨x, hx, hEq⟩ := hF p hp
    have hInv : e.symm p = x := by
      rw [← hEq]
      exact e.left_inv (he.symm ▸ mem_univ x)
    have hSum : (∑ i, w i x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using hs x hx
    dsimp only
    rw [hInv, ← Finset.sum_mul, hSum, one_mul]

#print axioms partition_term
#print axioms partition_integral

end Knot036.Tail
end

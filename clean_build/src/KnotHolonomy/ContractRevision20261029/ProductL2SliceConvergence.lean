import KnotHolonomy.ContractRevision20261029.ProductL2SliceNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A single subsequence retains every member of a finite family of
original product-L2 limits on almost every actual time slice. This is
used for the scalar and one-form outputs of the same native Hessian;
no change of measure or boundary domain is made. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ProductL2SliceConvergence
open ProductL2SliceNorm
variable {X T Y I : Type*} [MeasurableSpace X] [MeasurableSpace T]
  [NormedAddCommGroup Y] [Fintype I]
  (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]

theorem product_memLp_two_slices {f : X × T → Y} (hf : MemLp f 2 (mu.prod eta)) :
    ∀ᵐ t ∂eta, MemLp (fun x => f (x,t)) 2 mu := by
  have hs := hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  filter_upwards [hf.aestronglyMeasurable.prodMk_right,hs.prod_left_ae] with t hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

set_option maxHeartbeats 300000 in
/-- A common subsequence works simultaneously for every supplied
component, with genuine L2 classes of both limit and approximants on
the same full-measure set of time slices. -/
theorem productL2_exists_common_slice_subsequence
    (f : ℕ → I → X × T → Y) (g : I → X × T → Y)
    (hf : ∀ n i, MemLp (f n i) 2 (mu.prod eta))
    (hg : ∀ i, MemLp (g i) 2 (mu.prod eta))
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (f n i-g i) 2 (mu.prod eta)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ t ∂eta, ∀ i,
        MemLp (fun x => g i (x,t)) 2 mu ∧
        (∀ n, MemLp (fun x => f (s n) i (x,t)) 2 mu) ∧
        Tendsto (fun n => eLpNorm
          ((fun x => f (s n) i (x,t))-(fun x => g i (x,t))) 2 mu) atTop (𝓝 0) := by
  let L : ℕ → I → T → ℝ := fun n i => productSliceL2Norm mu (f n i-g i)
  let total : ℕ → T → ℝ := fun n => ∑ i, L n i
  have hL (n : ℕ) (i : I) : eLpNorm (L n i) 2 eta = eLpNorm (f n i-g i) 2 (mu.prod eta) :=
    productSliceL2Norm_eLpNorm_two mu eta ((hf n i).sub (hg i))
  have hupper : Tendsto (fun n => ∑ i, eLpNorm (L n i) 2 eta) atTop (𝓝 0) := by
    simp_rw [hL]
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun (i : I) _ => hlim i)
  have htotal : Tendsto (fun n => eLpNorm (total n) 2 eta) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => bot_le)
    intro n
    exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmeasure : TendstoInMeasure eta total atTop (0 : T → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simpa only [sub_zero] using htotal)
  obtain ⟨s,hs,hseq⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨s,hs,?_⟩
  have hfs : ∀ᵐ t ∂eta, ∀ n i, MemLp (fun x => f n i (x,t)) 2 mu :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun i => product_memLp_two_slices mu eta (hf n i)))
  have hgs : ∀ᵐ t ∂eta, ∀ i, MemLp (fun x => g i (x,t)) 2 mu :=
    ae_all_iff.mpr (fun i => product_memLp_two_slices mu eta (hg i))
  have hLe : ∀ᵐ t ∂eta, ∀ n i,
      L n i t = (eLpNorm (fun x => (f n i-g i) (x,t)) 2 mu).toReal :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun i =>
      productSliceL2Norm_eq_lpNorm_ae mu eta ((hf n i).sub (hg i))))
  filter_upwards [hseq,hfs,hgs,hLe] with t ht hft hgt hLt
  intro i
  refine ⟨hgt i,fun n => hft (s n) i,?_⟩
  have hsmall : Tendsto (fun n => L (s n) i t) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · intro n
      exact productSliceL2Norm_nonneg mu (f (s n) i-g i) t
    · intro n
      simp only [total,Finset.sum_apply]
      exact Finset.single_le_sum (fun j _ => productSliceL2Norm_nonneg mu (f (s n) j-g j) t)
        (Finset.mem_univ i)
  have he (n : ℕ) : eLpNorm
      ((fun x => f (s n) i (x,t))-(fun x => g i (x,t))) 2 mu = ENNReal.ofReal (L (s n) i t) := by
    rw [hLt]
    exact (ENNReal.ofReal_toReal ((hft (s n) i).sub (hgt i)).eLpNorm_ne_top).symm
  simp only [he]
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hsmall

#print axioms productL2_exists_common_slice_subsequence
end KnotHolonomy.ContractRevision20261029.ProductL2SliceConvergence
end

import RegularizedBoundary036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators

namespace Knot036.Chart

theorem root_balance {ι : Type*} [Fintype ι] (U : ι → Set Axis2)
    (b a d : ι → Axis2 → ℝ) (f : ι → Axis2 → Axis2) (Z : ι → Finset Axis2)
    (hu : ∀ i, IsOpen (U i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hk : ∀ i, HasCompactSupport (b i)) (hK : ∀ i, tsupport (b i) ⊆ U i)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (U i)) (hd : ∀ i, ContDiffOn ℝ ∞ (d i) (U i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (hZ : ∀ i, ∀ z ∈ Z i, z ∈ U i ∧ f i z = 0 ∧ Function.Bijective (fderiv ℝ (f i) z))
    (hs : ∀ i, ∀ z ∈ tsupport (b i), f i z = 0 → z ∈ Z i)
    (he : ∀ t : ℝ, 0 < t →
      (∑ i, ∫ x, movingBoundary (b i) (adjustedSlot t (f i) (a i) 0)
        (adjustedSlot t (f i) (d i) 1) x) = 0) :
    (∑ i, ∫ x, movingBoundary (b i) (a i) (d i) x / (-2 * Real.pi)) =
      ∑ i, ∑ z ∈ Z i, b i z * jacSign (f i) z := by
  let A (i : ι) := ∫ x, movingBoundary (b i) (a i) (d i) x
  let G (i : ι) (t : ℝ) := ∫ x, movingBoundary (b i) (adjustedSlot t (f i) (a i) 0)
    (adjustedSlot t (f i) (d i) 1) x
  let R : ℝ := ∑ i, ∑ z ∈ Z i, b i z * jacSign (f i) z
  have hLocal (i : ι) :
      Tendsto (G i) (𝓝[>] (0 : ℝ))
        (𝓝 (A i + ∑ z ∈ Z i, b i z * jacSign (f i) z * (2 * Real.pi))) :=
    adjusted_limit (hu i) (hb i) (hk i) (hK i) (ha i) (hd i) (hf i) (Z i) (hZ i) (hs i)
  have hTotal := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hLocal i)
  have hZeroLimit : Tendsto (fun t => ∑ i, G i t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (he t ht).symm
  have hZero := tendsto_nhds_unique hTotal hZeroLimit
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hZero
  change (∑ i, A i) + R * (2 * Real.pi) = 0 at hZero
  calc
    _ = ∑ i, A i / (-2 * Real.pi) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [A, div_eq_mul_inv, integral_mul_const]
    _ = (∑ i, A i) / (-2 * Real.pi) := by rw [Finset.sum_div]
    _ = R := (div_eq_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)).mpr
      (by linear_combination hZero)

theorem combine_roots {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → Axis2 → ℝ) (f : ι → Axis2 → Axis2) (Z : ι → Finset Axis2)
    (r : ∀ i, ↥(Z i) → κ) (hr : ∀ i, Function.Injective (r i))
    (w : ι → κ → ℝ) (sign : κ → ℝ)
    (hRead : ∀ (i) (z : ↥(Z i)),
      b i z = w i (r i z) ∧ jacSign (f i) z = sign (r i z))
    (hSupp : ∀ i k, w i k ≠ 0 → k ∈ Set.range (r i))
    (hw : ∀ k, ∑ i, w i k = 1) :
    (∑ i, ∑ z ∈ Z i, b i z * jacSign (f i) z) = ∑ k, sign k := by
  classical
  have hLocal (i : ι) :
      (∑ z ∈ Z i, b i z * jacSign (f i) z) = ∑ k, w i k * sign k := by
    let e : ↥(Z i) ↪ κ := ⟨r i, hr i⟩
    calc
      _ = ∑ z : ↥(Z i), b i z * jacSign (f i) z :=
        (Finset.sum_finset_coe (fun z => b i z * jacSign (f i) z) (Z i)).symm
      _ = ∑ z : ↥(Z i), w i (r i z) * sign (r i z) :=
        Finset.sum_congr rfl (fun z _ => congrArg₂ (· * ·) (hRead i z).1 (hRead i z).2)
      _ = ∑ k ∈ Finset.univ.map e, w i k * sign k := (Finset.sum_map Finset.univ e (fun k => w i k * sign k)).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hz : w i k = 0 := by
          by_contra hn
          obtain ⟨z,hz⟩ := hSupp i k hn
          exact hk (Finset.mem_map.mpr ⟨z,Finset.mem_univ _,hz⟩)
        rw [hz, zero_mul]
  calc
    _ = ∑ i, ∑ k, w i k * sign k := Finset.sum_congr rfl (fun i _ => hLocal i)
    _ = ∑ k, ∑ i, w i k * sign k := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul, hw k, one_mul]

#print axioms root_balance
#print axioms combine_roots

end Knot036.Chart

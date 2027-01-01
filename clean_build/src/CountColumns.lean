import WholeColumns
import RowSum

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500

open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace BigOperators

namespace Knot036.ShortIndex

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {α H : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (μ : Measure α) [SigmaFinite μ]

local notation "ν" => (Measure.count : Measure I).prod μ

private theorem count_prod_sum :
    (ν) = ∑ i : I, Measure.map (Prod.mk i) μ := by
  change (Measure.sum (fun i : I => Measure.dirac i)).prod μ = _
  rw [Measure.prod_sum_left, Measure.sum_fintype]
  exact Finset.sum_congr rfl (fun i _ => Measure.dirac_prod i)

theorem row_ae (p : I × α → Prop) :
    (∀ᵐ x ∂(ν), p x) ↔ ∀ i, ∀ᵐ z ∂μ, p (i, z) := by
  rw [count_prod_sum I μ, ae_finsetSum_measure_iff]
  constructor
  · intro h i
    exact (measurableEmbedding_prodMk_left i).ae_map_iff.mp (h i (Finset.mem_univ i))
  · intro h i _
    exact (measurableEmbedding_prodMk_left i).ae_map_iff.mpr (h i)

theorem memlp_rows (v : I × α → H) :
    MemLp v 2 (ν) ↔ ∀ i, MemLp (fun z => v (i, z)) 2 μ := by
  constructor
  · intro hv i
    have hRow : Measure.map (Prod.mk i) μ ≤ (ν) := by
      rw [← Measure.dirac_prod]
      exact Measure.prod_mono (Measure.le_sum (fun j : I => Measure.dirac j) i) le_rfl
    exact (measurableEmbedding_prodMk_left i).memLp_map_measure_iff.mp (hv.mono_measure hRow)
  · classical
    intro hv
    let part (i : I) : I × α → H :=
      (Prod.fst ⁻¹' ({i} : Set I)).indicator (fun p => v (i, p.2))
    have hPart (i : I) : MemLp (part i) 2 (ν) :=
      ((hv i).comp_snd (Measure.count : Measure I)).indicator
        (measurable_fst (measurableSet_singleton i))
    have hSum : MemLp (fun p => ∑ i : I, part i p) 2 (ν) :=
      memLp_finsetSum Finset.univ (fun i _ => hPart i)
    have hValue : (fun p => ∑ i : I, part i p) = v := by
      funext p
      rw [Finset.sum_eq_single p.1]
      · simp [part]
      · intro i _ hi
        simp [part, Ne.symm hi]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    exact hValue ▸ hSum

private theorem integral_count_rows (f : I × α → ℝ)
    (hf : ∀ i, Integrable (fun z => f (i, z)) μ) :
    (∫ p, f p ∂(ν)) = ∑ i, ∫ z, f (i, z) ∂μ := by
  let m (i : I) := Measure.map (Prod.mk i) μ
  have hm (i : I) : Integrable f (m i) :=
    (measurableEmbedding_prodMk_left i).integrable_map_iff.mpr (hf i)
  rw [count_prod_sum I μ]
  calc
    _ = ∑ i, ∫ p, f p ∂m i := integral_finsetSum_measure (fun i _ => hm i)
    _ = _ := Finset.sum_congr rfl (fun i _ => (measurableEmbedding_prodMk_left i).integral_map f)

private theorem real_lp_sq {β : Type*} [MeasurableSpace β] {m : Measure β}
    (x : Lp ℝ 2 m) : ‖x‖ ^ 2 = ∫ p, ‖x p‖ ^ 2 ∂m := by
  calc
    _ = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ p, ⟪x p, x p⟫_ℝ ∂m := L2.inner_def x x
    _ = _ := integral_congr_ae (ae_of_all m (fun p => real_inner_self_eq_norm_sq (x p)))

theorem whole_rows (v : I × α → H) (hv : MemLp v 2 (ν))
    (B : I → ℝ) (hb : ∀ i, 0 ≤ B i)
    (h : ∀ i, ‖whole μ (fun z => v (i, z)) ((memlp_rows I μ v).mp hv i)‖ ≤ B i) :
    ‖whole (ν) v hv‖ ≤ ∑ i, B i := by
  let T := whole (ν) v hv
  let Ti (i : I) := whole μ (fun z => v (i, z)) ((memlp_rows I μ v).mp hv i)
  have hNonneg : 0 ≤ ∑ i, B i := Finset.sum_nonneg (fun i _ => hb i)
  have hAdjoint : ‖adjoint T‖ ≤ ∑ i, B i := by
    apply (adjoint T).opNorm_le_bound hNonneg
    intro y
    let U := adjoint T y
    let W (i : I) := adjoint (Ti i) y
    have hWorld := (row_ae I μ (fun p => U p = ⟪v p, y⟫_ℝ)).mp
      (whole_adjoint (ν) v hv y)
    have hRead (i : I) : (fun z => U (i, z)) =ᵐ[μ] fun z => W i z := by
      filter_upwards [hWorld i, whole_adjoint μ (fun z => v (i, z))
        ((memlp_rows I μ v).mp hv i) y] with z hz hw
      exact hz.trans hw.symm
    have hSqRead (i : I) : (fun z => ‖U (i, z)‖ ^ 2) =ᵐ[μ] fun z => ‖W i z‖ ^ 2 :=
      (hRead i).mono (fun _ he => congrArg (fun a : ℝ => ‖a‖ ^ 2) he)
    have hInt (i : I) : Integrable (fun z => ‖U (i, z)‖ ^ 2) μ :=
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp (W i)).aestronglyMeasurable).mp
        (Lp.memLp (W i))).congr (hSqRead i).symm
    have hSq : ‖U‖ ^ 2 = ∑ i, ‖W i‖ ^ 2 := by
      calc
        _ = ∫ p, ‖U p‖ ^ 2 ∂(ν) := real_lp_sq U
        _ = ∑ i, ∫ z, ‖U (i, z)‖ ^ 2 ∂μ := integral_count_rows I μ _ hInt
        _ = _ := Finset.sum_congr rfl (fun i _ =>
          (integral_congr_ae (hSqRead i)).trans (real_lp_sq (W i)).symm)
    have hRow (i : I) : ‖W i‖ ≤ B i * ‖y‖ := by
      calc
        _ ≤ ‖adjoint (Ti i)‖ * ‖y‖ := (adjoint (Ti i)).le_opNorm y
        _ ≤ _ := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
    change ‖U‖ ≤ (∑ i, B i) * ‖y‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hNonneg (norm_nonneg _))).mp
    rw [hSq]
    calc
      _ ≤ ∑ i, (B i * ‖y‖) ^ 2 := Finset.sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hRow i) 2)
      _ ≤ (∑ i, B i * ‖y‖) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg
        (fun i _ => mul_nonneg (hb i) (norm_nonneg _))
      _ = _ := by rw [Finset.sum_mul]
  simpa only [LinearIsometryEquiv.norm_map] using hAdjoint

#print axioms memlp_rows
#print axioms whole_rows
#print axioms row_ae
end Knot036.ShortIndex

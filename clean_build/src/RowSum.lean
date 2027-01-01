import TimeFamily
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

def rowMeasure (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) : Measure ((I × Fin 12) × Z) :=
  Measure.count.prod μ

def rowValue {I Z : Type*} (v : I → Z → EuclideanSpace ℝ (Fin 12))
    (p : (I × Fin 12) × Z) : ℝ :=
  v p.1.1 p.2 p.1.2

variable {I Z : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace Z] (μ : Measure Z) [SigmaFinite μ]

private theorem row_measure_sum :
    rowMeasure I μ = ∑ q : I × Fin 12, Measure.map (Prod.mk q) μ := by
  change (Measure.sum (fun q : I × Fin 12 => Measure.dirac q)).prod μ = _
  rw [Measure.prod_sum_left, Measure.sum_fintype]
  exact Finset.sum_congr rfl (fun q _ => Measure.dirac_prod q)

theorem row_integral (f : (I × Fin 12) × Z → ℝ)
    (hf : ∀ i k, Integrable (fun z => f ((i,k),z)) μ) :
    Integrable f (rowMeasure I μ) ∧
      (∫ p, f p ∂(rowMeasure I μ)) = ∑ i, ∑ k : Fin 12, ∫ z, f ((i,k),z) ∂μ := by
  let ν : (I × Fin 12) → Measure ((I × Fin 12) × Z) := fun q => Measure.map (Prod.mk q) μ
  have hν (q : I × Fin 12) : Integrable f (ν q) :=
    (measurableEmbedding_prodMk_left q).integrable_map_iff.mpr (hf q.1 q.2)
  rw [row_measure_sum μ]
  refine ⟨integrable_finsetSum_measure.mpr (fun q _ => hν q), ?_⟩
  calc
    _ = ∑ q : I × Fin 12, ∫ p, f p ∂(ν q) :=
      integral_finsetSum_measure (fun q _ => hν q)
    _ = ∑ q : I × Fin 12, ∫ z, f (q,z) ∂μ :=
      Finset.sum_congr rfl (fun q _ => (measurableEmbedding_prodMk_left q).integral_map f)
    _ = _ := Fintype.sum_prod_type (fun q : I × Fin 12 => ∫ z, f (q,z) ∂μ)

theorem row_sum (v : I → Z → EuclideanSpace ℝ (Fin 12))
    (hv : ∀ i, MemLp (v i) 2 μ) :
    MemLp (rowValue v) 2 (rowMeasure I μ) ∧
      (∫ p, ‖rowValue v p‖ ^ 2 ∂(rowMeasure I μ)) = ∑ i, ∫ z, ‖v i z‖ ^ 2 ∂μ := by
  classical
  have hCoord (i : I) (k : Fin 12) : MemLp (fun z => v i z k) 2 μ :=
    (hv i).continuousLinearMap_comp (PiLp.proj (p := 2) (β := fun _ : Fin 12 => ℝ) (𝕜 := ℝ) k)
  let part (q : I × Fin 12) : (I × Fin 12) × Z → ℝ :=
    (Prod.fst ⁻¹' ({q} : Set (I × Fin 12))).indicator (fun p => v q.1 p.2 q.2)
  have hPart (q : I × Fin 12) : MemLp (part q) 2 (rowMeasure I μ) :=
    ((hCoord q.1 q.2).comp_snd (Measure.count : Measure (I × Fin 12))).indicator
      (measurable_fst (measurableSet_singleton q))
  have hParts : MemLp (fun p => ∑ q : I × Fin 12, part q p) 2 (rowMeasure I μ) :=
    memLp_finsetSum Finset.univ (fun q _ => hPart q)
  have hValue : (fun p => ∑ q : I × Fin 12, part q p) = rowValue v := by
    funext p
    rw [Finset.sum_eq_single p.1]
    · simp [part, rowValue]
    · intro q _ hq
      simp [part, Ne.symm hq]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hCoordInt (i : I) (k : Fin 12) : Integrable (fun z => ‖v i z k‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hCoord i k).aestronglyMeasurable).mp (hCoord i k)
  have hIntegral := (row_integral μ (fun p => ‖rowValue v p‖ ^ 2) hCoordInt).2
  refine ⟨hValue ▸ hParts, hIntegral.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ k : Fin 12, ∫ z, ‖v i z k‖ ^ 2 ∂μ) =
        ∫ z, ∑ k : Fin 12, ‖v i z k‖ ^ 2 ∂μ :=
      (integral_finsetSum Finset.univ (fun k _ => hCoordInt i k)).symm
    _ = ∫ z, ‖v i z‖ ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all μ (fun z =>
        (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 12 => ℝ) (v i z)).symm))

#print axioms rowMeasure
#print axioms rowValue
#print axioms row_integral
#print axioms row_sum

end Knot036.Chart
end

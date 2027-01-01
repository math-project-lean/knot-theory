import CountColumns
import FrameReturn

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 850000

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace Knot036.ShortIndex

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {α H : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (μ : Measure α) [SigmaFinite μ]

local notation "ν" => (Measure.count : Measure I).prod μ

def join_rows (v : I → TimeFamily μ H) : TimeFamily (ν) H where
  val t p := (v p.1).val t p.2
  mem t ht := (memlp_rows I μ _).mpr (fun i => (v i).mem t ht)

theorem join_regular (v : I → TimeFamily μ H) (h : ∀ i, (v i).Regular) :
    (join_rows I μ v).Regular := by
  constructor
  · exact (row_ae I μ _).mpr (fun i => (h i).1)
  · intro t ht
    have hRows (i : I) := (h i).2 t ht
    choose G hG hBound using hRows
    let G₀ (p : I × α) := G p.1 p.2
    refine ⟨G₀, (memlp_rows I μ G₀).mpr hG, ?_⟩
    exact (row_ae I μ _).mpr hBound

theorem join_norm (v : I → TimeFamily μ H) (B : I → ℝ) (hb : ∀ i, 0 ≤ B i)
    (t : ℝ) (ht : 0 < t) (h : ∀ i, ‖(v i).atTime 0 t‖ ≤ B i) :
    ‖(join_rows I μ v).atTime 0 t‖ ≤ ∑ i, B i := by
  rw [(join_rows I μ v).at_pos 0 t ht]
  refine whole_rows I μ _ ((join_rows I μ v).mem t ht) B hb ?_
  intro i
  simpa only [join_rows, (v i).at_pos 0 t ht] using h i

theorem join_integral (f : I → α → ℝ) (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun p : I × α => f p.1 p.2) (ν) ∧
      (∫ p : I × α, f p.1 p.2 ∂(ν)) = ∑ i, ∫ z, f i z ∂μ := by
  let F (p : I × α) := f p.1 p.2
  let m (i : I) := Measure.map (Prod.mk i) μ
  have hMeasure : (ν) = ∑ i : I, m i := by
    change (Measure.sum (fun i : I => Measure.dirac i)).prod μ = _
    rw [Measure.prod_sum_left, Measure.sum_fintype]
    exact Finset.sum_congr rfl (fun i _ => Measure.dirac_prod i)
  have hm (i : I) : Integrable F (m i) :=
    (measurableEmbedding_prodMk_left i).integrable_map_iff.mpr (h i)
  rw [hMeasure]
  refine ⟨integrable_finsetSum_measure.mpr (fun i _ => hm i), ?_⟩
  calc
    _ = ∑ i, ∫ p, F p ∂m i := integral_finsetSum_measure (fun i _ => hm i)
    _ = _ := Finset.sum_congr rfl (fun i _ => (measurableEmbedding_prodMk_left i).integral_map F)

theorem join_size (v : I → TimeFamily μ H) (B : I → ℝ) (hb : ∀ i, 0 ≤ B i)
    (t : ℝ) (ht : 0 < t) (h : ∀ i, (∫ z, ‖(v i).val t z‖ ^ 2 ∂μ) ≤ (B i) ^ 2) :
    (∫ p, ‖(join_rows I μ v).val t p‖ ^ 2 ∂(ν)) ≤ (∑ i, B i) ^ 2 := by
  have hInt (i : I) : Integrable (fun z => ‖(v i).val t z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm ((v i).mem t ht).aestronglyMeasurable).mp ((v i).mem t ht)
  calc
    _ = ∑ i, ∫ z, ‖(v i).val t z‖ ^ 2 ∂μ := (join_integral I μ _ hInt).2
    _ ≤ ∑ i, (B i) ^ 2 := Finset.sum_le_sum (fun i _ => h i)
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hb i)

#print axioms join_rows
#print axioms join_regular
#print axioms join_norm
#print axioms join_integral
#print axioms join_size
end Knot036.ShortIndex

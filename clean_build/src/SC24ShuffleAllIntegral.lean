import SC24ShuffleScalarGeneral
import SC24ShuffleAllCoefficient
import SC24NativeShuffle

/-! All five top-degree product integrals of the literal original
Alexander–Whitney cells, with their original signs and no scale factor. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
open Set MeasureTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
open Universal SC22R1

theorem all_path_form_signed_integral (p : Fin 5) (i : Fin 16)
    (hp : (allSteps i).length = p.val)
    (a : IF01.Coordinates p.val → (IF01.Coordinates p.val) [⋀^Fin p.val]→L[ℝ] ℂ)
    (b : IF01.Coordinates (4-p.val) →
      (IF01.Coordinates (4-p.val)) [⋀^Fin (4-p.val)]→L[ℝ] ℂ) :
    shuffleSign (allSteps i) • coefficientIntegral 4 (pathTopForm p a b (allSteps i)) =
      ∫ z in IF01.coordinateSimplex 4,
        a (pathLeftN p.val (allSteps i) z) (Pi.basisFun ℝ (Fin p.val)) *
          b (pathRightN (4-p.val) (allSteps i) z) (Pi.basisFun ℝ (Fin (4-p.val))) := by
  unfold coefficientIntegral
  simp only [zsmul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  change _ * topWedge p _ _ _ = _
  rw [all_path_wedge_coefficient p i hp]
  fin_cases i <;> norm_num [allSteps,shuffleSign,zsmul_eq_mul]

theorem list_filtered_sum {T G : Type*} [AddCommMonoid G]
    (l : List T) (P : T → Prop) [DecidablePred P] (f : T → G) :
    ((l.filter (fun t => decide (P t))).map f).sum =
      (l.map (fun t => if P t then f t else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases ha : P a <;> simp [ha,ih]

/-- This is the exact list and exact wedge occurring in
`SC24.topCellEvaluation_shuffle`, for every complementary top degree. -/
theorem original_subset_forms_shuffle_integral_all (p : Fin 5)
    (a : IF01.Coordinates p.val → (IF01.Coordinates p.val) [⋀^Fin p.val]→L[ℝ] ℂ)
    (b : IF01.Coordinates (4-p.val) →
      (IF01.Coordinates (4-p.val)) [⋀^Fin (4-p.val)]→L[ℝ] ℂ)
    (ha : ContinuousOn a (IF01.coordinateSimplex p.val))
    (hb : ContinuousOn b (IF01.coordinateSimplex (4-p.val))) :
    (((subsets 4).filter (fun A => A.length = p.val)).map (fun A =>
      shuffleSign A • coefficientIntegral 4 (pathTopForm p a b A))).sum =
        coefficientIntegral p.val a * coefficientIntegral (4-p.val) b := by
  calc
    _ = ∑ i ∈ selectedSteps p.val,
        shuffleSign (allSteps i) • coefficientIntegral 4 (pathTopForm p a b (allSteps i)) := by
      rw [allSteps_list, list_filtered_sum, List.map_ofFn, List.sum_ofFn]
      rw [selectedSteps, Finset.sum_filter]
      rfl
    _ = ∑ i ∈ selectedSteps p.val, ∫ z in IF01.coordinateSimplex 4,
        a (pathLeftN p.val (allSteps i) z) (Pi.basisFun ℝ (Fin p.val)) *
          b (pathRightN (4-p.val) (allSteps i) z) (Pi.basisFun ℝ (Fin (4-p.val))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact all_path_form_signed_integral p i (Finset.mem_filter.mp hi).2 a b
    _ = _ := all_path_scalar_integral_on p _ _ (ha.eval_const _) (hb.eval_const _)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean

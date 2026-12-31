import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4CompactCoordinateL2Multiplier

open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology MeasureTheory ENNReal BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B275:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bbd4c50dd1f8_B275_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B275" then
    IO.FS.withFile "B275_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Index := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Index
private abbrev μE := (volume : Measure E4)
private abbrev L2Coords := Lp Coordinates 2 μE

private theorem exists_column_bound (K : Set E4) (hK : IsCompact K)
    (γ : Index → E4 → Coordinates) (hγ : ∀ j, ContinuousOn (γ j) K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ j, ‖γ j x‖ ≤ M := by
  classical
  have hBdd (j : Index) : ∃ a : ℝ, ∀ y ∈ (fun x => ‖γ j x‖) '' K, y ≤ a :=
    hK.bddAbove_image (hγ j).norm
  choose a ha using hBdd
  let M := ∑ j : Index, max 0 (a j)
  refine ⟨M, Finset.sum_nonneg (fun j _ => le_max_left 0 (a j)), ?_⟩
  intro x hx j
  calc
    ‖γ j x‖ ≤ a j := ha j _ (mem_image_of_mem (fun y => ‖γ j y‖) hx)
    _ ≤ max 0 (a j) := le_max_right _ _
    _ ≤ M := Finset.single_le_sum (fun i _ => le_max_left 0 (a i)) (Finset.mem_univ j)

private def columnAction (K : Set E4) (γ : Index → E4 → Coordinates) (x : E4) :
    Coordinates →ₗ[ℂ] Coordinates where
  toFun z := K.indicator (fun y : E4 => ∑ j : Index, z j • γ j y) x
  map_add' z w := by
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    · simp only [Set.indicator_of_notMem hx, add_zero]
  map_smul' a z := by
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx, PiLp.smul_apply, RingHom.id_apply,
        Finset.smul_sum, smul_smul, smul_eq_mul]
    · simp only [Set.indicator_of_notMem hx, smul_zero]

private theorem columnAction_norm_le (K : Set E4) (γ : Index → E4 → Coordinates)
    (M : ℝ) (hM : 0 ≤ M) (hγM : ∀ x ∈ K, ∀ j, ‖γ j x‖ ≤ M)
    (x : E4) (z : Coordinates) : ‖columnAction K γ x z‖ ≤ 4 * M * ‖z‖ := by
  change ‖K.indicator (fun y : E4 => ∑ j : Index, z j • γ j y) x‖ ≤ 4 * M * ‖z‖
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    calc
      ‖∑ j : Index, z j • γ j x‖ ≤ ∑ j : Index, ‖z j • γ j x‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Index, M * ‖z‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, mul_comm M]
        exact mul_le_mul (PiLp.norm_apply_le z j) (hγM x hx j) (norm_nonneg _) (norm_nonneg _)
      _ = 4 * M * ‖z‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hM) (norm_nonneg _)

run_cmd recordBoundary "ORIGINAL_COLUMN_ACTION_AND_NORM_END"

private theorem columnAction_aestronglyMeasurable (K : Set E4) (hK : IsCompact K)
    (γ : Index → E4 → Coordinates) (hγ : ∀ j, ContinuousOn (γ j) K) (v : L2Coords) :
    AEStronglyMeasurable (fun x : E4 => columnAction K γ x (v x)) μE := by
  change AEStronglyMeasurable
    (K.indicator (fun x : E4 => ∑ j : Index, (v x) j • γ j x)) μE
  apply (aestronglyMeasurable_indicator_iff hK.measurableSet).2
  have hv : AEStronglyMeasurable (fun x : E4 => v x) (μE.restrict K) :=
    (Lp.aestronglyMeasurable v).mono_measure Measure.restrict_le_self
  refine Finset.univ.aestronglyMeasurable_fun_sum fun j _ => ?_
  have hCoord : Continuous (fun z : Coordinates => z j) := PiLp.continuous_apply 2 _ j
  have hEval : AEStronglyMeasurable (fun x : E4 => (v x) j) (μE.restrict K) :=
    hCoord.comp_aestronglyMeasurable hv
  have hColumn : AEStronglyMeasurable (γ j) (μE.restrict K) :=
    (hγ j).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  exact hEval.smul hColumn

run_cmd recordBoundary "ACTUAL_COMPACT_MEASURABLE_INDICATOR_END"

theorem exists_compact_coordinate_l2_multiplier :
    let B := Fin 2 × Fin 2;
    let C := EuclideanSpace ℂ B;
    let μ : Measure E4 := volume;
    let H := Lp C 2 μ;
    ∀ (K : Set E4), IsCompact K →
      ∀ (γ : B → E4 → C), (∀ j : B, ContinuousOn (γ j) K) →
        ∃ (T : H →L[ℂ] H) (M : ℝ),
          0 ≤ M ∧ (∀ (x : E4), x ∈ K → ∀ j : B, ‖γ j x‖ ≤ M) ∧
          ‖T‖ ≤ 4 * M ∧
          (∀ (v : H), (fun x : E4 => (T v) x) =ᵐ[μ]
            K.indicator (fun x : E4 => ∑ j : B, (v x) j • γ j x)) := by
  intro B C μ H K hK γ hγ
  obtain ⟨M, hM, hγM⟩ := exists_column_bound K hK γ hγ
  have hBoundNonneg : 0 ≤ 4 * M := mul_nonneg (by norm_num) hM
  let R (v : L2Coords) (x : E4) : Coordinates := columnAction K γ x (v x)
  have hMem (v : L2Coords) : MemLp (R v) 2 μE :=
    (Lp.memLp v).of_le_mul (columnAction_aestronglyMeasurable K hK γ hγ v)
      (Eventually.of_forall fun x => columnAction_norm_le K γ M hM hγM x (v x))
  let U (v : L2Coords) : L2Coords := (hMem v).toLp (R v)
  have hRepr (v : L2Coords) : (fun x : E4 => U v x) =ᵐ[μE] R v :=
    (hMem v).coeFn_toLp
  have hNorm (v : L2Coords) : ‖U v‖ ≤ 4 * M * ‖v‖ := by
    let w : L2Coords := (4 * M : ℝ) • v
    have hLe : ‖U v‖ ≤ ‖w‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hRepr v, Lp.coeFn_smul (4 * M : ℝ) v] with x hU hw
      change w x = (4 * M : ℝ) • v x at hw
      change ‖U v x‖ ≤ ‖w x‖
      rw [hU, hw, norm_smul, Real.norm_of_nonneg hBoundNonneg]
      exact columnAction_norm_le K γ M hM hγM x (v x)
    calc
      ‖U v‖ ≤ ‖w‖ := hLe
      _ = _ := by rw [show w = (4 * M : ℝ) • v from rfl, norm_smul,
        Real.norm_of_nonneg hBoundNonneg]
  let A : L2Coords →ₗ[ℂ] L2Coords :=
    { toFun := U
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [hRepr (v + w), hRepr v, hRepr w, Lp.coeFn_add v w,
          Lp.coeFn_add (U v) (U w)] with x hU hv hw hInput hOutput
        change U (v + w) x = (U v + U w) x
        change (v + w) x = v x + w x at hInput
        change (U v + U w) x = U v x + U w x at hOutput
        rw [hU, hOutput, hv, hw]
        change columnAction K γ x ((v + w) x) =
          columnAction K γ x (v x) + columnAction K γ x (w x)
        rw [hInput, map_add]
      map_smul' := by
        intro a v
        apply Lp.ext
        filter_upwards [hRepr (a • v), hRepr v, Lp.coeFn_smul a v, Lp.coeFn_smul a (U v)]
          with x hU hv hInput hOutput
        change U (a • v) x = (a • U v) x
        change (a • v) x = a • v x at hInput
        change (a • U v) x = a • U v x at hOutput
        rw [hU, hOutput, hv]
        change columnAction K γ x ((a • v) x) = a • columnAction K γ x (v x)
        rw [hInput, map_smul] }
  let T : L2Coords →L[ℂ] L2Coords := A.mkContinuous (4 * M) hNorm
  refine ⟨T, M, hM, hγM, A.mkContinuous_norm_le hBoundNonneg hNorm, ?_⟩
  intro v
  exact hRepr v

run_cmd recordBoundary "EXACT_LP_MAP_NORM_AND_VALUES_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4CompactCoordinateL2Multiplier


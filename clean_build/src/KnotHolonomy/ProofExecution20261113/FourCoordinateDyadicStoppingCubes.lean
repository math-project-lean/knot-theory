import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGrid
import KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicStoppingCubes

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGrid
open KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ENNReal BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B331:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4e210a312976_B331_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B331" then
    IO.FS.withFile "B331_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"



private abbrev Index := ℤ × (Fin 4 → ℤ)
private abbrev μ : Measure E4 := volume

private def cube (q : Index) : Set E4 :=
  {x : E4 | ∀ i : Fin 4, (q.2 i : ℝ) * (2 : ℝ) ^ q.1 ≤ x i ∧
    x i < ((q.2 i : ℝ) + 1) * (2 : ℝ) ^ q.1}

private def size (q : Index) : ℝ := ((2 : ℝ) ^ q.1) ^ 4

private def hot (f : E4 → ℝ) (t : ℝ) (q : Index) : Prop :=
  t * size q < ∫ x in cube q, |f x| ∂μ

private def maximal (f : E4 → ℝ) (t : ℝ) (q : Index) : Prop :=
  hot f t q ∧ ∀ r : Index, q.1 < r.1 → cube q ⊆ cube r → ¬ hot f t r

private abbrev HotIndex (f : E4 → ℝ) (t : ℝ) := {q : Index // hot f t q}
private abbrev MaximalIndex (f : E4 → ℝ) (t : ℝ) := {q : Index // maximal f t q}

private def stoppingUnion (f : E4 → ℝ) (t : ℝ) : Set E4 :=
  ⋃ q : MaximalIndex f t, cube q.1

private theorem cube_measurable_volume (q : Index) :
    MeasurableSet (cube q) ∧ μ (cube q) = ENNReal.ofReal (size q) := by
  let s : ℝ := (2 : ℝ) ^ q.1
  let a (i : Fin 4) : ℝ := (q.2 i : ℝ) * s
  have hs : 0 < s := zpow_pos (by norm_num) q.1
  have hCube : cube q = {x : E4 | ∀ i : Fin 4, a i ≤ x i ∧ x i < a i + s} := by
    ext x
    change (∀ i : Fin 4, a i ≤ x i ∧ x i < ((q.2 i : ℝ) + 1) * s) ↔
      (∀ i : Fin 4, a i ≤ x i ∧ x i < a i + s)
    simp only [add_mul, one_mul, a]
  have h := original_half_open_cube_volume_and_enlargement a s hs
  rw [hCube]
  exact ⟨h.1, h.2.2.1⟩

private theorem cube_index_unique (j : ℤ) (x : E4) {k m : Fin 4 → ℤ}
    (hk : x ∈ cube (j, k)) (hm : x ∈ cube (j, m)) : k = m := by
  obtain ⟨k₀, hk₀, hUnique⟩ := original_four_coordinate_dyadic_grid.1 j x
  exact (hUnique k hk).trans (hUnique m hm).symm

private theorem cube_subset_of_meets (q r : Index) (hScale : q.1 ≤ r.1)
    (hMeet : (cube q ∩ cube r).Nonempty) : cube q ⊆ cube r :=
  original_four_coordinate_dyadic_grid.2.2.2 q.1 r.1 q.2 r.2 hScale hMeet

private def parent (q : Index) : Index := (q.1 + 1, fun i => q.2 i / 2)

private theorem cube_subset_parent (q : Index) : cube q ⊆ cube (parent q) := by
  have h := original_four_coordinate_dyadic_grid.2.2.1 q.1 q.2 1
  simpa only [parent, cube, Nat.cast_one, pow_one] using h

private theorem size_parent (q : Index) : size (parent q) = 16 * size q := by
  change ((2 : ℝ) ^ (q.1 + 1)) ^ 4 = 16 * ((2 : ℝ) ^ q.1) ^ 4
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

run_cmd recordBoundary "ACTUAL_GRID_GEOMETRY_AND_FACTOR_SIXTEEN_END"

private theorem abs_integrable {f : E4 → ℝ} (hf : Integrable f μ) :
    Integrable (fun x : E4 => |f x|) μ := by
  simpa only [Real.norm_eq_abs] using hf.norm

private theorem abs_integral_mono {f : E4 → ℝ} (hf : Integrable f μ)
    {s r : Set E4} (h : s ⊆ r) :
    (∫ x in s, |f x| ∂μ) ≤ ∫ x in r, |f x| ∂μ :=
  setIntegral_mono_set (abs_integrable hf).integrableOn
    (Eventually.of_forall fun x => abs_nonneg (f x))
    (Eventually.of_forall fun _ hx => h hx)

private theorem hot_scales_bdd (total t : ℝ) (ht : 0 < t) :
    ∃ N : ℤ, ∀ j : ℤ, t * ((2 : ℝ) ^ j) ^ 4 < total → j ≤ N := by
  have hGrowth : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_atTop.mp hGrowth) (total / t))
  refine ⟨(n : ℤ), ?_⟩
  intro j hj
  by_contra! hAbove
  have hSide : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ j := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hAbove.le
  have hNonneg : (0 : ℤ) ≤ j := (Int.natCast_nonneg n).trans hAbove.le
  have hOne : 1 ≤ (2 : ℝ) ^ j := by
    simpa only [zpow_zero] using
      zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hNonneg
  have hLarge : total / t ≤ ((2 : ℝ) ^ j) ^ 4 :=
    (hn n le_rfl).trans (hSide.trans (le_self_pow₀ hOne (by decide)))
  have hSmall : ((2 : ℝ) ^ j) ^ 4 < total / t :=
    (lt_div_iff₀ ht).mpr (by simpa only [mul_comm] using hj)
  exact (not_le_of_gt hSmall) hLarge

private theorem maximal_through_hot {f : E4 → ℝ} (hf : Integrable f μ)
    {t : ℝ} (ht : 0 < t) (q : Index) (hHot : hot f t q) {x : E4}
    (hx : x ∈ cube q) : ∃ r : Index, maximal f t r ∧ x ∈ cube r := by
  let P (j : ℤ) := ∃ k : Fin 4 → ℤ, hot f t (j, k) ∧ x ∈ cube (j, k)
  have hInhabited : ∃ j, P j := ⟨q.1, q.2, hHot, hx⟩
  obtain ⟨N, hN⟩ := hot_scales_bdd (∫ y : E4, |f y| ∂μ) t ht
  have hBdd : ∃ N : ℤ, ∀ j : ℤ, P j → j ≤ N := by
    refine ⟨N, ?_⟩
    intro j hj
    obtain ⟨k, hk, _⟩ := hj
    exact hN j (hk.trans_le (setIntegral_le_integral (abs_integrable hf)
      (Eventually.of_forall fun y => abs_nonneg (f y))))
  obtain ⟨j, hj, hGreatest⟩ := Int.exists_greatest_of_bdd hBdd hInhabited
  obtain ⟨k, hk, hxk⟩ := hj
  refine ⟨(j, k), ⟨hk, ?_⟩, hxk⟩
  intro r hScale hSubset hr
  exact (not_lt_of_ge (hGreatest r.1 ⟨r.2, hr, hSubset hxk⟩)) hScale

private theorem hot_union_eq (f : E4 → ℝ) (hf : Integrable f μ) (t : ℝ) (ht : 0 < t) :
    (⋃ q : HotIndex f t, cube q.1) = stoppingUnion f t := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hx
    obtain ⟨r, hr, hxr⟩ := maximal_through_hot hf ht q.1 q.2 hxq
    exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hxr⟩
  · intro hx
    unfold stoppingUnion at hx
    obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨q.1, q.2.1⟩, hxq⟩

private theorem maximal_disjoint (f : E4 → ℝ) (t : ℝ) :
    Pairwise (fun q r : MaximalIndex f t => Disjoint (cube q.1) (cube r.1)) := by
  intro q r hne
  apply Set.disjoint_left.mpr
  intro x hxq hxr
  apply hne
  have hLevel : q.1.1 = r.1.1 := by
    rcases lt_trichotomy q.1.1 r.1.1 with hlt | heq | hgt
    · exact (q.2.2 r.1 hlt
        (cube_subset_of_meets q.1 r.1 hlt.le ⟨x, hxq, hxr⟩) r.2.1).elim
    · exact heq
    · exact (r.2.2 q.1 hgt
        (cube_subset_of_meets r.1 q.1 hgt.le ⟨x, hxr, hxq⟩) q.2.1).elim
  have hIndex : q.1.2 = r.1.2 := cube_index_unique q.1.1 x hxq (by
    rw [hLevel]
    exact hxr)
  exact Subtype.ext (Prod.ext hLevel hIndex)

private theorem maximal_average_upper {f : E4 → ℝ} (hf : Integrable f μ) {t : ℝ}
    (q : MaximalIndex f t) : (∫ x in cube q.1, |f x| ∂μ) ≤ 16 * t * size q.1 := by
  have hLarger : q.1.1 < (parent q.1).1 := by
    change q.1.1 < q.1.1 + 1
    omega
  have hParentCold := q.2.2 (parent q.1) hLarger (cube_subset_parent q.1)
  have hParentBound : (∫ x in cube (parent q.1), |f x| ∂μ) ≤ t * size (parent q.1) :=
    le_of_not_gt hParentCold
  calc
    _ ≤ ∫ x in cube (parent q.1), |f x| ∂μ := abs_integral_mono hf (cube_subset_parent q.1)
    _ ≤ t * size (parent q.1) := hParentBound
    _ = _ := by rw [size_parent]; ring

run_cmd recordBoundary "MAXIMAL_HOT_COVER_DISJOINT_AND_UPPER_AVERAGE_END"

private theorem stopping_union_measure {f : E4 → ℝ} (hf : Integrable f μ)
    {t : ℝ} (ht : 0 < t) :
    MeasurableSet (stoppingUnion f t) ∧
      μ (stoppingUnion f t) ≤ ENNReal.ofReal ((∫ x : E4, |f x| ∂μ) / t) := by
  let C (q : MaximalIndex f t) : Set E4 := cube q.1
  let g (x : E4) : ℝ≥0∞ := ENNReal.ofReal |f x|
  let total : ℝ := ∫ x : E4, |f x| ∂μ
  have hMeas (q : MaximalIndex f t) : MeasurableSet (C q) := (cube_measurable_volume q.1).1
  have hDisjoint : Pairwise (fun q r : MaximalIndex f t => Disjoint (C q) (C r)) :=
    maximal_disjoint f t
  refine ⟨MeasurableSet.iUnion hMeas, ?_⟩
  have hCube (q : MaximalIndex f t) :
      ENNReal.ofReal t * μ (C q) ≤ ∫⁻ x in C q, g x ∂μ := by
    have hVol : μ (C q) = ENNReal.ofReal (size q.1) := (cube_measurable_volume q.1).2
    have hIntegral : ENNReal.ofReal (∫ x in C q, |f x| ∂μ) = ∫⁻ x in C q, g x ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (abs_integrable hf).integrableOn
        (Eventually.of_forall fun x => abs_nonneg (f x))
    rw [hVol, ← ENNReal.ofReal_mul ht.le, ← hIntegral]
    exact ENNReal.ofReal_le_ofReal q.2.1.le
  have hTotal : ENNReal.ofReal t * μ (stoppingUnion f t) ≤ ENNReal.ofReal total := by
    calc
      _ = ∑' q : MaximalIndex f t, ENNReal.ofReal t * μ (C q) := by
        change ENNReal.ofReal t * μ (⋃ q : MaximalIndex f t, C q) = _
        rw [measure_iUnion hDisjoint hMeas, ENNReal.tsum_mul_left]
      _ ≤ ∑' q : MaximalIndex f t, ∫⁻ x in C q, g x ∂μ := ENNReal.tsum_le_tsum hCube
      _ = ∫⁻ x in ⋃ q : MaximalIndex f t, C q, g x ∂μ := (lintegral_iUnion hMeas hDisjoint g).symm
      _ ≤ ∫⁻ x : E4, g x ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal total :=
        (ofReal_integral_eq_lintegral_ofReal (abs_integrable hf)
          (Eventually.of_forall fun x => abs_nonneg (f x))).symm
  change μ (stoppingUnion f t) ≤ ENNReal.ofReal (total / t)
  rw [ENNReal.ofReal_div_of_pos ht]
  exact (ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr ht))) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by simpa only [mul_comm] using hTotal)


theorem original_dyadic_maximal_stopping_cubes :
  let μ : Measure E4 := volume;
  let I := ℤ × (Fin 4 → ℤ);
  let S := fun (q : I) => ((2 : ℝ) ^ q.1) ^ 4;
  let Q := fun (q : I) => {x : E4 | ∀ i : Fin 4, (q.2 i : ℝ) * (2 : ℝ) ^ q.1 ≤ x i ∧
    x i < ((q.2 i : ℝ) + 1) * (2 : ℝ) ^ q.1};
  ∀ f : E4 → ℝ, Integrable f μ → ∀ t : ℝ, 0 < t →
    let H := fun q : I => t * S q < ∫ x in Q q, |f x| ∂μ;
    let M := fun q : I => H q ∧ ∀ r : I, q.1 < r.1 → Q q ⊆ Q r → ¬ H r;
    let Ω := ⋃ q : {q : I // M q}, Q q.1;
    (⋃ q : {q : I // H q}, Q q.1) = Ω ∧
    Pairwise (fun q r : {q : I // M q} => Disjoint (Q q.1) (Q r.1)) ∧
    (∀ q : {q : I // M q}, (∫ x in Q q.1, |f x| ∂μ) ≤ 16 * t * S q.1) ∧
    MeasurableSet Ω ∧ μ Ω ≤ ENNReal.ofReal ((∫ x : E4, |f x| ∂μ) / t) := by
  dsimp only
  intro f hf t ht
  exact ⟨hot_union_eq f hf t ht, maximal_disjoint f t, maximal_average_upper hf,
    stopping_union_measure hf ht⟩

run_cmd recordBoundary "ACTUAL_MEASURABLE_STOPPING_UNION_AND_TOTAL_VOLUME_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicStoppingCubes

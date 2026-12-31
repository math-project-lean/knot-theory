import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGrid
import KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry
import KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicStoppingCubes
import KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicDifferentiation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGoodPart

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B336:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a1b204ab6c99_B336_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B336" then
    IO.FS.withFile "B336_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ : Measure E4 := volume

private abbrev Index := ℤ × (Fin 4 → ℤ)

private abbrev width (q : Index) : ℝ := (2 : ℝ) ^ q.1

private abbrev cubeSize (q : Index) : ℝ := width q ^ 4

private abbrev cube (q : Index) : Set E4 :=
  {x | ∀ i : Fin 4, (q.2 i : ℝ) * width q ≤ x i ∧ x i < ((q.2 i : ℝ) + 1) * width q}

private abbrev hot (f : E4 → ℝ) (t : ℝ) (q : Index) : Prop :=
  t * cubeSize q < ∫ x in cube q, |f x| ∂μ

private abbrev maximal (f : E4 → ℝ) (t : ℝ) (q : Index) : Prop :=
  hot f t q ∧ ∀ r : Index, q.1 < r.1 → cube q ⊆ cube r → ¬hot f t r

private abbrev MaximalIndex (f : E4 → ℝ) (t : ℝ) := {q : Index // maximal f t q}

private abbrev region (f : E4 → ℝ) (t : ℝ) : Set E4 :=
  ⋃ q : MaximalIndex f t, cube q.1

private abbrev cubeAverage (f : E4 → ℝ) (q : Index) : ℝ :=
  (∫ x in cube q, f x ∂μ) / cubeSize q

private theorem width_pos (q : Index) : 0 < width q := by
  unfold width
  positivity

private theorem size_pos (q : Index) : 0 < cubeSize q := pow_pos (width_pos q) 4

private theorem cube_volume (q : Index) :
    MeasurableSet (cube q) ∧ μ (cube q) = ENNReal.ofReal (cubeSize q) := by
  let a (i : Fin 4) : ℝ := (q.2 i : ℝ) * width q
  have hCube : cube q = {x : E4 | ∀ i : Fin 4, a i ≤ x i ∧ x i < a i + width q} := by
    ext x
    simp only [cube, a, Set.mem_ofPred_eq, add_mul, one_mul]
  have hGeometry :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry.original_half_open_cube_volume_and_enlargement
      a (width q) (width_pos q)
  rw [hCube]
  exact ⟨hGeometry.1, hGeometry.2.2.1⟩

private theorem cube_real_volume (q : Index) : μ.real (cube q) = cubeSize q := by
  rw [measureReal_def, (cube_volume q).2, ENNReal.toReal_ofReal (size_pos q).le]

private theorem cube_finite (q : Index) : μ (cube q) ≠ ⊤ := by
  rw [(cube_volume q).2]
  exact ENNReal.ofReal_ne_top

private theorem nonhot_oscillation_bound (f : E4 → ℝ) (hf : Integrable f μ)
    (t : ℝ) (q : Index) (hNot : ¬hot f t q) (x : E4) :
    |f x| ≤ t + (∫ y in cube q, |f y - f x| ∂μ) / cubeSize q := by
  have hConst : IntegrableOn (fun _ : E4 => |f x|) (cube q) μ :=
    integrableOn_const (cube_finite q)
  have hF : IntegrableOn (fun y : E4 => |f y|) (cube q) μ := hf.abs.integrableOn
  have hErr : IntegrableOn (fun y : E4 => |f y - f x|) (cube q) μ :=
    (hf.integrableOn.sub (integrableOn_const (cube_finite q))).abs
  have hPoint (y : E4) : |f x| ≤ |f y| + |f y - f x| := by
    simpa only [sub_zero, abs_sub_comm (f x) (f y), add_comm] using abs_sub_le (f x) (f y) 0
  have hInt :
      (∫ _ in cube q, |f x| ∂μ) ≤ ∫ y in cube q, |f y| + |f y - f x| ∂μ :=
    integral_mono hConst (hF.add hErr) hPoint
  rw [setIntegral_const, cube_real_volume, smul_eq_mul, integral_add hF hErr] at hInt
  have hFew : (∫ y in cube q, |f y| ∂μ) ≤ t * cubeSize q := le_of_not_gt hNot
  have hScaled : |f x| * cubeSize q ≤
      (t + (∫ y in cube q, |f y - f x| ∂μ) / cubeSize q) * cubeSize q := by
    rw [add_mul, div_mul_cancel₀ _ (size_pos q).ne', mul_comm |f x| (cubeSize q)]
    exact hInt.trans (add_le_add hFew le_rfl)
  exact le_of_mul_le_mul_right hScaled (size_pos q)

private theorem outside_region_bound (f : E4 → ℝ) (hf : Integrable f μ) (t : ℝ)
    (hUnion : (⋃ q : {q : Index // hot f t q}, cube q.1) = region f t) :
    ∀ᵐ x ∂μ, x ∉ region f t → |f x| ≤ t := by
  have hDiff :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicDifferentiation.original_dyadic_cube_lebesgue_point f hf
  filter_upwards [hDiff] with x hx
  intro hOutside
  have hGrid :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGrid.original_four_coordinate_dyadic_grid
  have hExists (n : ℕ) : ∃ k : Fin 4 → ℤ, x ∈ cube (-(n : ℤ), k) :=
    (hGrid.1 (-(n : ℤ)) x).exists
  choose k hContains using hExists
  have hNo (n : ℕ) : ¬hot f t (-(n : ℤ), k n) := by
    intro hHot
    apply hOutside
    rw [← hUnion]
    exact mem_iUnion.mpr ⟨⟨(-(n : ℤ), k n), hHot⟩, hContains n⟩
  have hOsc : Tendsto
      (fun n : ℕ => (∫ y in cube (-(n : ℤ), k n), |f y - f x| ∂μ) /
        cubeSize (-(n : ℤ), k n)) atTop (𝓝 0) :=
    hx k hContains
  have hLimit : Tendsto
      (fun n : ℕ => t + (∫ y in cube (-(n : ℤ), k n), |f y - f x| ∂μ) /
        cubeSize (-(n : ℤ), k n)) atTop (𝓝 t) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t)).add hOsc
  exact ge_of_tendsto' hLimit (fun n => nonhot_oscillation_bound f hf t (-(n : ℤ), k n) (hNo n) x)

run_cmd recordBoundary "ACTUAL_DYADIC_LEBESGUE_POINTS_AND_OUTSIDE_BOUND_END"

private def good (f : E4 → ℝ) (t : ℝ) (x : E4) : ℝ := by
  classical
  exact if h : x ∈ region f t then
    cubeAverage f (Classical.choose (mem_iUnion.mp h) : MaximalIndex f t).1
  else f x

private theorem good_off (f : E4 → ℝ) (t : ℝ) {x : E4} (hx : x ∉ region f t) :
    good f t x = f x := by
  classical
  simp only [good, dite_eq_right hx]

private theorem good_on (f : E4 → ℝ) (t : ℝ)
    (hPair : Pairwise (fun q r : MaximalIndex f t => Disjoint (cube q.1) (cube r.1)))
    (q : MaximalIndex f t) {x : E4} (hx : x ∈ cube q.1) :
    good f t x = cubeAverage f q.1 := by
  classical
  have hRegion : x ∈ region f t := mem_iUnion.mpr ⟨q, hx⟩
  let q' : MaximalIndex f t := Classical.choose (mem_iUnion.mp hRegion)
  have hChosen : x ∈ cube q'.1 := Classical.choose_spec (mem_iUnion.mp hRegion)
  have hEq : q' = q := by
    by_contra hNe
    exact Set.disjoint_left.mp (hPair hNe) hChosen hx
  unfold good
  rw [dite_eq_left hRegion]
  change cubeAverage f q'.1 = cubeAverage f q.1
  rw [hEq]

private theorem avg_abs_bound (f : E4 → ℝ) (t : ℝ) (q : Index)
    (hUpper : (∫ x in cube q, |f x| ∂μ) ≤ 16 * t * cubeSize q) :
    |cubeAverage f q| ≤ 16 * t := by
  unfold cubeAverage
  rw [abs_div, abs_of_pos (size_pos q)]
  exact (div_le_iff₀ (size_pos q)).mpr (abs_integral_le_integral_abs.trans hUpper)

private theorem good_cube_integrable_and_mass (f : E4 → ℝ) (t : ℝ)
    (hPair : Pairwise (fun q r : MaximalIndex f t => Disjoint (cube q.1) (cube r.1)))
    (q : MaximalIndex f t) :
    IntegrableOn (good f t) (cube q.1) μ ∧
      (∫ x in cube q.1, |good f t x| ∂μ) ≤ ∫ x in cube q.1, |f x| ∂μ := by
  have hMeas : MeasurableSet (cube q.1) := (cube_volume q.1).1
  have hConst : IntegrableOn (fun _ : E4 => cubeAverage f q.1) (cube q.1) μ :=
    integrableOn_const (cube_finite q.1)
  refine ⟨hConst.congr_fun (fun _ hx => (good_on f t hPair q hx).symm) hMeas, ?_⟩
  calc
    (∫ x in cube q.1, |good f t x| ∂μ) = ∫ _ in cube q.1, |cubeAverage f q.1| ∂μ :=
      setIntegral_congr_fun hMeas (fun _ hx => congrArg abs (good_on f t hPair q hx))
    _ = cubeSize q.1 * |cubeAverage f q.1| := by
      rw [setIntegral_const, cube_real_volume, smul_eq_mul]
    _ = |∫ x in cube q.1, f x ∂μ| := by
      unfold cubeAverage
      rw [abs_div, abs_of_pos (size_pos q.1)]
      exact (mul_comm _ _).trans (div_mul_cancel₀ _ (size_pos q.1).ne')
    _ ≤ _ := abs_integral_le_integral_abs

private theorem good_l1 (f : E4 → ℝ) (hf : Integrable f μ) (t : ℝ)
    (hPair : Pairwise (fun q r : MaximalIndex f t => Disjoint (cube q.1) (cube r.1)))
    (hRegion : MeasurableSet (region f t)) :
    Integrable (good f t) μ ∧ (∫ x : E4, |good f t x| ∂μ) ≤ ∫ x : E4, |f x| ∂μ := by
  let g := good f t
  let J := MaximalIndex f t
  have hMeas (q : J) : MeasurableSet (cube q.1) := (cube_volume q.1).1
  have hLocal (q : J) := good_cube_integrable_and_mass f t hPair q
  have hFIn : IntegrableOn (fun x : E4 => |f x|) (region f t) μ := hf.abs.integrableOn
  have hSumF : Summable (fun q : J => ∫ x in cube q.1, |f x| ∂μ) :=
    (hasSum_integral_iUnion hMeas hPair hFIn).summable
  have hSumG : Summable (fun q : J => ∫ x in cube q.1, |g x| ∂μ) :=
    Summable.of_nonneg_of_le (fun q => integral_nonneg fun x => abs_nonneg (g x))
      (fun q => (hLocal q).2) hSumF
  have hGIn : IntegrableOn g (region f t) μ :=
    integrableOn_iUnion_of_summable_integral_norm (fun q => (hLocal q).1)
      (by simpa only [Real.norm_eq_abs] using hSumG)
  have hFOut : IntegrableOn f (region f t)ᶜ μ := hf.integrableOn
  have hGOut : IntegrableOn g (region f t)ᶜ μ :=
    hFOut.congr_fun (fun _ hx => (good_off f t hx).symm) hRegion.compl
  have hGUnion : IntegrableOn g (region f t ∪ (region f t)ᶜ) μ :=
    integrableOn_union.mpr ⟨hGIn, hGOut⟩
  have hG : Integrable g μ := by
    simpa only [union_compl_self, integrableOn_univ] using hGUnion
  have hGInL1 : (∫ x in region f t, |g x| ∂μ) ≤ ∫ x in region f t, |f x| ∂μ := by
    calc
      _ = ∑' q : J, ∫ x in cube q.1, |g x| ∂μ := integral_iUnion hMeas hPair hGIn.abs
      _ ≤ ∑' q : J, ∫ x in cube q.1, |f x| ∂μ :=
        hSumG.tsum_le_tsum (fun q => (hLocal q).2) hSumF
      _ = _ := (integral_iUnion hMeas hPair hFIn).symm
  have hGOutL1 : (∫ x in (region f t)ᶜ, |g x| ∂μ) = ∫ x in (region f t)ᶜ, |f x| ∂μ :=
    setIntegral_congr_fun hRegion.compl (fun _ hx => congrArg abs (good_off f t hx))
  refine ⟨hG, ?_⟩
  calc
    _ = (∫ x in region f t, |g x| ∂μ) + (∫ x in (region f t)ᶜ, |g x| ∂μ) :=
      (integral_add_compl hRegion hG.abs).symm
    _ ≤ (∫ x in region f t, |f x| ∂μ) + (∫ x in (region f t)ᶜ, |f x| ∂μ) :=
      add_le_add hGInL1 hGOutL1.le
    _ = _ := integral_add_compl hRegion hf.abs

run_cmd recordBoundary "ACTUAL_GOOD_PART_VALUES_AND_L1_COUNTABLE_DISJOINT_CUBES_END"

private theorem good_ae_bound (f : E4 → ℝ) (hf : Integrable f μ) (t : ℝ) (ht : 0 < t)
    (hUnion : (⋃ q : {q : Index // hot f t q}, cube q.1) = region f t)
    (hPair : Pairwise (fun q r : MaximalIndex f t => Disjoint (cube q.1) (cube r.1)))
    (hUpper : ∀ q : MaximalIndex f t, (∫ x in cube q.1, |f x| ∂μ) ≤ 16 * t * cubeSize q.1) :
    ∀ᵐ x ∂μ, |good f t x| ≤ 16 * t := by
  filter_upwards [outside_region_bound f hf t hUnion] with x hx
  by_cases hMem : x ∈ region f t
  · obtain ⟨q, hq⟩ := mem_iUnion.mp hMem
    rw [good_on f t hPair q hq]
    exact avg_abs_bound f t q.1 (hUpper q)
  · rw [good_off f t hMem]
    exact (hx hMem).trans (by linarith)

private theorem square_integrability_and_bound (g : E4 → ℝ) (hg : Integrable g μ)
    (t : ℝ) (hPoint : ∀ᵐ x ∂μ, |g x| ≤ 16 * t) :
    MemLp g 2 μ ∧ (∫ x : E4, |g x| ^ 2 ∂μ) ≤ 16 * t * ∫ x : E4, |g x| ∂μ := by
  have hSquareAE : ∀ᵐ x ∂μ, |g x| ^ 2 ≤ 16 * t * |g x| :=
    hPoint.mono (fun x hx => by rw [pow_two]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have hMeas : AEStronglyMeasurable (fun x : E4 => |g x| ^ 2) μ :=
    (continuous_id.pow 2).comp_aestronglyMeasurable hg.abs.aestronglyMeasurable
  have hMajor : Integrable (fun x : E4 => (16 * t) * |g x|) μ := hg.abs.const_mul (16 * t)
  have hSquareInt : Integrable (fun x : E4 => |g x| ^ 2) μ := by
    refine hMajor.mono' hMeas ?_
    exact hSquareAE.mono (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (|g x|))]
      exact hx)
  have hLp : MemLp g 2 μ := by
    have hExponent : (2 : ℝ≥0∞) / 2 = 1 := by
      rw [div_eq_mul_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    rw [← memLp_norm_rpow_iff (q := 2) hg.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top,
      hExponent, memLp_one_iff_integrable]
    simpa [Real.norm_eq_abs] using hSquareInt
  refine ⟨hLp, ?_⟩
  calc
    _ ≤ ∫ x : E4, (16 * t) * |g x| ∂μ := integral_mono_ae hSquareInt hMajor hSquareAE
    _ = _ := by rw [integral_const_mul]

run_cmd recordBoundary "ACTUAL_GOOD_PART_L2_AND_EXACT_SQUARE_BOUND_END"

theorem original_dyadic_good_part_l2_bound :
    let μ : Measure E4 := volume;
      let I := ℤ × (Fin 4 → ℤ);
      let S := fun (q : I) => ((2 : ℝ) ^ q.1) ^ 4;
      let Q := fun (q : I) => {x : E4 | ∀ i : Fin 4, (q.2 i : ℝ) * (2 : ℝ) ^ q.1 ≤ x i ∧
        x i < ((q.2 i : ℝ) + 1) * (2 : ℝ) ^ q.1};
      ∀ f : E4 → ℝ, Integrable f μ → ∀ t : ℝ, 0 < t →
        let hot := fun q : I => t * S q < ∫ x in Q q, |f x| ∂μ;
        let maximal := fun q : I => hot q ∧ ∀ r : I, q.1 < r.1 → Q q ⊆ Q r → ¬ hot r;
        let Ω := ⋃ q : {q : I // maximal q}, Q q.1;
        let avg := fun q : I => (∫ x in Q q, f x ∂μ) / S q;
        ∃ g : E4 → ℝ,
          (∀ x : E4, x ∉ Ω → g x = f x) ∧
          (∀ (q : {q : I // maximal q}) (x : E4), x ∈ Q q.1 → g x = avg q.1) ∧
          Integrable g μ ∧ MemLp g 2 μ ∧
          (∀ᵐ x ∂μ, |g x| ≤ 16 * t) ∧
          (∫ x : E4, |g x| ∂μ) ≤ ∫ x : E4, |f x| ∂μ ∧
          (∫ x : E4, |g x| ^ 2 ∂μ) ≤ 16 * t * ∫ x : E4, |f x| ∂μ := by
  intro μ I S Q f hf t ht hot maximal Ω avg
  obtain ⟨hUnion, hPair, hUpper, hRegion, _⟩ :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicStoppingCubes.original_dyadic_maximal_stopping_cubes
      f hf t ht
  obtain ⟨hIntegrable, hL1⟩ := good_l1 f hf t hPair hRegion
  have hBound := good_ae_bound f hf t ht hUnion hPair hUpper
  obtain ⟨hLp, hSquare⟩ := square_integrability_and_bound (good f t) hIntegrable t hBound
  refine ⟨good f t, (fun _ hx => good_off f t hx), (fun q _ hx => good_on f t hPair q hx),
    hIntegrable, hLp, hBound, hL1, ?_⟩
  exact hSquare.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGoodPart

import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry
import KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicStoppingCubes
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicBadParts

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry
open KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicStoppingCubes
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ENNReal BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B337:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a6a04a6a054d_B337_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B337" then
    IO.FS.withFile "B337_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"




private abbrev Index := ℤ × (Fin 4 → ℤ)
private abbrev μ : Measure E4 := volume
private abbrev H := Lp ℝ 2 μ

private def size (q : Index) : ℝ := ((2 : ℝ) ^ q.1) ^ 4

private def cube (q : Index) : Set E4 :=
  {x : E4 | ∀ i : Fin 4, (q.2 i : ℝ) * (2 : ℝ) ^ q.1 ≤ x i ∧
    x i < ((q.2 i : ℝ) + 1) * (2 : ℝ) ^ q.1}

private def hot (f : E4 → ℝ) (t : ℝ) (q : Index) : Prop :=
  t * size q < ∫ x in cube q, |f x| ∂μ

private def maximal (f : E4 → ℝ) (t : ℝ) (q : Index) : Prop :=
  hot f t q ∧ ∀ r : Index, q.1 < r.1 → cube q ⊆ cube r → ¬ hot f t r

private abbrev J (f : E4 → ℝ) (t : ℝ) := {q : Index // maximal f t q}

private def avg (f : E4 → ℝ) (q : Index) : ℝ :=
  (∫ x in cube q, f x ∂μ) / size q

private def bad (f : E4 → ℝ) (t : ℝ) (q : J f t) : E4 → ℝ :=
  (cube q.1).indicator (fun x => f x - avg f q.1)

private theorem size_pos (q : Index) : 0 < size q :=
  pow_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) q.1) 4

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

private theorem maximal_disjoint {f : E4 → ℝ} (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    Pairwise (fun q r : J f t => Disjoint (cube q.1) (cube r.1)) :=
  (original_dyadic_maximal_stopping_cubes f hf t ht).2.1

private theorem abs_integrable {ν : Measure E4} {f : E4 → ℝ} (hf : Integrable f ν) :
    Integrable (fun x : E4 => |f x|) ν := by
  simpa only [Real.norm_eq_abs] using hf.norm

private theorem bad_integral_and_local_bound {f : E4 → ℝ} (hf : Integrable f μ)
    {t : ℝ} (q : J f t) :
    Integrable (bad f t q) μ ∧ (∫ x : E4, bad f t q x ∂μ) = 0 ∧
      (∫ x : E4, |bad f t q x| ∂μ) ≤ 2 * ∫ x in cube q.1, |f x| ∂μ := by
  let s := cube q.1
  let c := avg f q.1
  let a := ∫ x in s, f x ∂μ
  obtain ⟨hMeas, hVol⟩ := cube_measurable_volume q.1
  have hMass : μ.real s = size q.1 := by
    change (μ (cube q.1)).toReal = size q.1
    rw [hVol, ENNReal.toReal_ofReal (size_pos q.1).le]
  have hFinite : μ s ≠ ∞ := by
    change μ (cube q.1) ≠ ∞
    rw [hVol]
    exact ENNReal.ofReal_ne_top
  have hF : IntegrableOn f s μ := hf.integrableOn
  have hC : IntegrableOn (fun _ : E4 => c) s μ := integrableOn_const hFinite
  have hSub : IntegrableOn (fun x : E4 => f x - c) s μ := hF.sub hC
  have hAverage : μ.real s * c = a := by
    rw [hMass]
    change size q.1 * (a / size q.1) = a
    rw [mul_comm]
    exact div_mul_cancel₀ a (size_pos q.1).ne'
  refine ⟨(integrable_indicator_iff hMeas).mpr hSub, ?_, ?_⟩
  · change (∫ x : E4, s.indicator (fun y => f y - c) x ∂μ) = 0
    rw [integral_indicator hMeas, integral_sub hF hC, setIntegral_const, smul_eq_mul, hAverage]
    exact sub_self a
  have hAverageAbs : μ.real s * |c| ≤ ∫ x in s, |f x| ∂μ := by
    calc
      _ = |a| := by
        rw [hMass]
        change size q.1 * |a / size q.1| = |a|
        rw [abs_div, abs_of_pos (size_pos q.1), mul_comm]
        exact div_mul_cancel₀ |a| (size_pos q.1).ne'
      _ ≤ _ := by
        simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ.restrict s) f)
  have hIndicator :
      (fun x : E4 => |s.indicator (fun y => f y - c) x|) = s.indicator (fun x => |f x - c|) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  change (∫ x : E4, |s.indicator (fun y => f y - c) x| ∂μ) ≤ 2 * ∫ x in s, |f x| ∂μ
  rw [hIndicator, integral_indicator hMeas]
  have hFAbs : IntegrableOn (fun x : E4 => |f x|) s μ := abs_integrable hF
  have hCAbs : IntegrableOn (fun _ : E4 => |c|) s μ := integrableOn_const hFinite
  calc
    _ ≤ ∫ x in s, (|f x| + |c|) ∂μ := by
      apply integral_mono (abs_integrable hSub) (hFAbs.add hCAbs)
      intro x
      change |f x - c| ≤ |f x| + |c|
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f x) (-c)
    _ = (∫ x in s, |f x| ∂μ) + μ.real s * |c| := by
      rw [integral_add hFAbs hCAbs, setIntegral_const, smul_eq_mul]
    _ ≤ _ := by linarith

run_cmd recordBoundary "ACTUAL_SINGLE_PIECE_CANCELLATION_AND_L1_ESTIMATE_END"

private theorem total_l1 {f : E4 → ℝ} (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    (∑' q : J f t, ENNReal.ofReal (∫ x : E4, |bad f t q x| ∂μ)) ≤
      ENNReal.ofReal (2 * ∫ x : E4, |f x| ∂μ) := by
  let C (q : J f t) : Set E4 := cube q.1
  let F (x : E4) : ℝ≥0∞ := ENNReal.ofReal |f x|
  have hMeas (q : J f t) : MeasurableSet (C q) := (cube_measurable_volume q.1).1
  have hDisjoint : Pairwise (fun q r : J f t => Disjoint (C q) (C r)) := maximal_disjoint hf ht
  have hIntegral (q : J f t) :
      ENNReal.ofReal (∫ x in C q, |f x| ∂μ) = ∫⁻ x in C q, F x ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (abs_integrable hf).integrableOn
      (Eventually.of_forall fun x => abs_nonneg (f x))
  have hIntegralTotal :
      ENNReal.ofReal (∫ x : E4, |f x| ∂μ) = ∫⁻ x : E4, F x ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (abs_integrable hf)
      (Eventually.of_forall fun x => abs_nonneg (f x))
  calc
    _ ≤ ∑' q : J f t, ENNReal.ofReal 2 * ∫⁻ x in C q, F x ∂μ := by
      refine ENNReal.tsum_le_tsum fun q => ?_
      rw [← hIntegral q, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (bad_integral_and_local_bound hf q).2.2
    _ = ENNReal.ofReal 2 * ∫⁻ x in ⋃ q : J f t, C q, F x ∂μ := by
      rw [ENNReal.tsum_mul_left, lintegral_iUnion hMeas hDisjoint]
    _ ≤ ENNReal.ofReal 2 * ∫⁻ x : E4, F x ∂μ := by
      gcongr
      exact Measure.restrict_le_self
    _ = _ := by rw [← hIntegralTotal, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

run_cmd recordBoundary "ACTUAL_DISJOINT_TOTAL_L1_MASS_END"

private theorem finite_sum_indicator {ι : Type} (C : ι → Set E4)
    (hDisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (d : E4 → ℝ) (K : Finset ι) (x : E4) :
    (∑ i ∈ K, (C i).indicator d x) = (⋃ i ∈ K, C i).indicator d x := by
  classical
  by_cases hx : x ∈ ⋃ i ∈ K, C i
  · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    rw [Set.indicator_of_mem hx, ← Set.indicator_of_mem hxi d]
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact Set.indicator_of_notMem (fun hxj => Set.disjoint_left.mp (hDisj hji) hxj hxi) d
    · intro hNot
      exact (hNot hi).elim
  · rw [Set.indicator_of_notMem hx]
    apply Finset.sum_eq_zero
    intro i hi
    exact Set.indicator_of_notMem (fun hxi => hx (Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩)) d

private theorem hasSum_disjoint_indicators {ι : Type} [Countable ι] (C : ι → Set E4)
    (hMeas : ∀ i, MeasurableSet (C i))
    (hDisj : Pairwise (fun i j => Disjoint (C i) (C j))) {d : E4 → ℝ}
    (hd : MemLp d 2 μ) (hZero : ∀ x : E4, x ∉ ⋃ i, C i → d x = 0) :
    HasSum (fun i => (hd.indicator (hMeas i)).toLp ((C i).indicator d)) (hd.toLp d) := by
  classical
  let B (i : ι) : H := (hd.indicator (hMeas i)).toLp ((C i).indicator d)
  let U (K : Finset ι) : Set E4 := ⋃ i ∈ K, C i
  have hU (K : Finset ι) : MeasurableSet (U K) :=
    MeasurableSet.biUnion (Set.to_countable (K : Set ι)) (fun i _ => hMeas i)
  have hRep (K : Finset ι) :
      (∑ i ∈ K, B i) = (hd.indicator (hU K)).toLp ((U K).indicator d) := by
    apply Lp.ext
    have hEach : ∀ᵐ x ∂μ, ∀ i : ι, B i x = (C i).indicator d x :=
      ae_all_iff.mpr fun i => (hd.indicator (hMeas i)).coeFn_toLp
    filter_upwards [Lp.coeFn_fun_finsetSum K B, (hd.indicator (hU K)).coeFn_toLp, hEach]
      with x hSum hUVal hEachVal
    rw [hSum, hUVal]
    exact (Finset.sum_congr rfl (fun i _ => hEachVal i)).trans
      (finite_sum_indicator C hDisj d K x)
  let err (K : Finset ι) : E4 → ℝ := (U K).indicator d - d
  have hErr (K : Finset ι) : MemLp (err K) 2 μ := (hd.indicator (hU K)).sub hd
  let p : ℝ := (2 : ℝ≥0∞).toReal
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have hp : 0 < p := ENNReal.toReal_pos h2ne h2top
  let W (K : Finset ι) (x : E4) : ℝ≥0∞ := ‖err K x‖ₑ ^ p
  let D (x : E4) : ℝ≥0∞ := ‖d x‖ₑ ^ p
  have hWMeas (K : Finset ι) : AEMeasurable (W K) μ :=
    (ENNReal.continuous_rpow_const (y := p)).measurable.comp_aemeasurable
      (hErr K).aestronglyMeasurable.enorm
  have hDom (K : Finset ι) (x : E4) : W K x ≤ D x := by
    by_cases hx : x ∈ U K
    · simp [W, D, err, hx, ENNReal.zero_rpow_of_pos hp]
    · simp [W, D, err, hx]
  have hFinite : (∫⁻ x : E4, D x ∂μ) ≠ ∞ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h2ne h2top hd.eLpNorm_lt_top).ne
  have hPoint (x : E4) : Tendsto (fun K : Finset ι => W K x) atTop (𝓝 0) := by
    have hEventually : (fun K : Finset ι => W K x) =ᶠ[atTop] (fun _ => 0) := by
      by_cases hx : x ∈ ⋃ i, C i
      · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        have hIn : ∀ᶠ K : Finset ι in atTop, i ∈ K :=
          eventually_atTop.mpr ⟨{i}, fun _ hK => hK (Finset.mem_singleton_self i)⟩
        filter_upwards [hIn] with K hi
        have hxU : x ∈ U K := Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
        simp [W, err, hxU, ENNReal.zero_rpow_of_pos hp]
      · have hdx : d x = 0 := hZero x hx
        exact Eventually.of_forall fun K => by
          have hxU : x ∉ U K := fun h => by
            obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp h
            exact hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
          simp [W, err, hxU, hdx, ENNReal.zero_rpow_of_pos hp]
    exact tendsto_const_nhds.congr' hEventually.symm
  have hInt : Tendsto (fun K : Finset ι => ∫⁻ x : E4, W K x ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      (tendsto_lintegral_filter_of_dominated_convergence' (μ := μ)
        (l := (atTop : Filter (Finset ι))) (f := fun _ : E4 => (0 : ℝ≥0∞)) D
        (Eventually.of_forall hWMeas)
        (Eventually.of_forall fun K => Eventually.of_forall (hDom K))
        hFinite (Eventually.of_forall hPoint))
  have hNormEq (K : Finset ι) :
      eLpNorm (err K) 2 μ = (∫⁻ x : E4, W K x ∂μ) ^ (1 / p) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal h2ne h2top (hErr K).aestronglyMeasurable
  have hNorm : Tendsto (fun K : Finset ι => eLpNorm (err K) 2 μ) atTop (𝓝 0) := by
    have hMap : Tendsto (fun a : ℝ≥0∞ => a ^ (1 / p)) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] using
        (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto (0 : ℝ≥0∞)
    have hPow : Tendsto (fun K : Finset ι => (∫⁻ x : E4, W K x ∂μ) ^ (1 / p)) atTop (𝓝 0) :=
      hMap.comp hInt
    exact hPow.congr' (Eventually.of_forall fun K => (hNormEq K).symm)
  change Tendsto (fun K : Finset ι => ∑ i ∈ K, B i) atTop (𝓝 (hd.toLp d))
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hNorm).2 ε hε] with K hK
  rw [hRep K, Lp.edist_toLp_toLp]
  exact hK

run_cmd recordBoundary "ACTUAL_UNCONDITIONAL_L2_SUM_END"


theorem original_dyadic_bad_parts_cancellation_and_l2_sum :
  let μ : Measure E4 := volume;
  let H := Lp ℝ 2 μ;
  let I := ℤ × (Fin 4 → ℤ);
  let S := fun (q : I) => ((2 : ℝ) ^ q.1) ^ 4;
  let Q := fun (q : I) => {x : E4 | ∀ i : Fin 4, (q.2 i : ℝ) * (2 : ℝ) ^ q.1 ≤ x i ∧
    x i < ((q.2 i : ℝ) + 1) * (2 : ℝ) ^ q.1};
  ∀ (f g : E4 → ℝ), Integrable f μ → Integrable g μ →
    MemLp f 2 μ → MemLp g 2 μ → ∀ t : ℝ, 0 < t →
    let hot := fun q : I => t * S q < ∫ x in Q q, |f x| ∂μ;
    let maximal := fun q : I => hot q ∧ ∀ r : I, q.1 < r.1 → Q q ⊆ Q r → ¬ hot r;
    let J := {q : I // maximal q};
    let Ω := ⋃ q : J, Q q.1;
    let avg := fun q : I => (∫ x in Q q, f x ∂μ) / S q;
    (∀ x : E4, x ∉ Ω → g x = f x) →
    (∀ (q : J) (x : E4), x ∈ Q q.1 → g x = avg q.1) →
    let diff := fun x : E4 => f x - g x;
    let bad := fun q : J => (Q q.1).indicator (fun x : E4 => f x - avg q.1);
    ∃ (hdiff : MemLp diff 2 μ) (B : J → H),
      (∀ q : J, Integrable (bad q) μ ∧ (∫ x : E4, bad q x ∂μ) = 0 ∧
        (fun x : E4 => B q x) =ᵐ[μ] bad q) ∧
      HasSum B (hdiff.toLp diff) ∧
      (∑' q : J, ENNReal.ofReal (∫ x : E4, |bad q x| ∂μ)) ≤
        ENNReal.ofReal (2 * ∫ x : E4, |f x| ∂μ) := by
  dsimp only
  intro f g hf _hg hf₂ hg₂ t ht hOutside hAverage
  let d (x : E4) : ℝ := f x - g x
  have hd : MemLp d 2 μ := hf₂.sub hg₂
  let C (q : J f t) : Set E4 := cube q.1
  have hMeas (q : J f t) : MeasurableSet (C q) := (cube_measurable_volume q.1).1
  let B (q : J f t) : H := (hd.indicator (hMeas q)).toLp ((C q).indicator d)
  have hZero (x : E4) (hx : x ∉ ⋃ q : J f t, C q) : d x = 0 := by
    change f x - g x = 0
    rw [hOutside x hx, sub_self]
  have hBad (q : J f t) : (C q).indicator d = bad f t q := by
    funext x
    change (cube q.1).indicator d x =
      (cube q.1).indicator (fun y => f y - avg f q.1) x
    by_cases hx : x ∈ cube q.1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact congrArg (fun a : ℝ => f x - a) (hAverage q x hx)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  refine ⟨hd, B, ?_, ?_, total_l1 hf ht⟩
  · intro q
    obtain ⟨hInt, hCancel, _⟩ := bad_integral_and_local_bound hf q
    refine ⟨hInt, hCancel, ?_⟩
    exact ((hd.indicator (hMeas q)).coeFn_toLp).trans
      (Eventually.of_forall fun x => congrFun (hBad q) x)
  · exact hasSum_disjoint_indicators C hMeas (maximal_disjoint hf ht) hd hZero

run_cmd recordBoundary "ACTUAL_ORIGINAL_BAD_PARTS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicBadParts

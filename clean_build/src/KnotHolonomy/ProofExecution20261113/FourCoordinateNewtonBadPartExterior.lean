import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonMeanZeroTail
import KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry
import KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicStoppingCubes
import KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicBadParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonBadPartExterior

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B339:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d62a4cbd0405_B339_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B339" then
    IO.FS.withFile "B339_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev volume4 : Measure E4 := volume
private abbrev L2 := Lp ℝ 2 volume4

private theorem lintegral_enorm_eq_ofReal_integral_abs {ν : Measure E4} {u : E4 → ℝ}
    (hu : Integrable (fun x => |u x|) ν) :
    (∫⁻ x : E4, ‖u x‖ₑ ∂ν) = ENNReal.ofReal (∫ x : E4, |u x| ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall fun x => abs_nonneg (u x))]
  simp only [← Real.norm_eq_abs, ofReal_norm]

private theorem countable_sum_restricted_exterior_bound {J : Type} [Countable J]
    (S : Set E4) (P : J → L2) (b : L2) (hSum : HasSum P b) (L : J → ℝ≥0∞)
    (hEach : ∀ q, (∫⁻ x : E4, ‖P q x‖ₑ ∂volume4.restrict S) ≤ L q)
    (M : ℝ) (hM : 0 ≤ M) (hMass : (∑' q : J, L q) ≤ ENNReal.ofReal M) :
    IntegrableOn (fun x : E4 => |b x|) S volume4 ∧
      (∫ x in S, |b x| ∂volume4) ≤ M := by
  classical
  let ν := volume4.restrict S
  let finiteSum (s : Finset J) : L2 := ∑ q ∈ s, P q
  have hAeRestrict : ae ν ≤ ae volume4 := ae_mono Measure.restrict_le_self
  have hNormMeas (u : L2) : AEMeasurable (fun x : E4 => ‖u x‖ₑ) ν :=
    ((Lp.aestronglyMeasurable u).mono_measure Measure.restrict_le_self).enorm
  have hPartial (s : Finset J) : (∫⁻ x : E4, ‖finiteSum s x‖ₑ ∂ν) ≤ ENNReal.ofReal M := by
    have hEval := (Lp.coeFn_fun_finsetSum s P).filter_mono hAeRestrict
    calc
      _ = ∫⁻ x : E4, ‖∑ q ∈ s, P q x‖ₑ ∂ν :=
        lintegral_congr_ae (hEval.mono fun _ hx => congrArg (fun t : ℝ => ‖t‖ₑ) hx)
      _ ≤ ∫⁻ x : E4, ∑ q ∈ s, ‖P q x‖ₑ ∂ν :=
        lintegral_mono (fun x => enorm_sum_le s (fun q => P q x))
      _ = ∑ q ∈ s, ∫⁻ x : E4, ‖P q x‖ₑ ∂ν :=
        lintegral_finsetSum' s (fun q _ => hNormMeas (P q))
      _ ≤ ∑ q ∈ s, L q := Finset.sum_le_sum (fun q _ => hEach q)
      _ ≤ ∑' q : J, L q := ENNReal.sum_le_tsum s
      _ ≤ _ := hMass
  have hTendsto : Tendsto finiteSum atTop (𝓝 b) := hSum
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨s, _, hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hTendsto).exists_seq_tendsto_ae'
  let ell (n : ℕ) (x : E4) : ℝ≥0∞ := ‖finiteSum (s n) x‖ₑ
  have hLimit : (fun x : E4 => liminf (fun n => ell n x) atTop) =ᵐ[ν]
      fun x => ‖b x‖ₑ := by
    filter_upwards [hAe.filter_mono hAeRestrict] with x hx
    exact ((continuous_enorm.tendsto (b x)).comp hx).liminf_eq
  have hBound : (∫⁻ x : E4, ‖b x‖ₑ ∂ν) ≤ ENNReal.ofReal M := by
    have hCompare : (fun n : ℕ => ∫⁻ x : E4, ell n x ∂ν) ≤ᶠ[atTop]
        (fun _ => ENNReal.ofReal M) :=
      Eventually.of_forall (fun n => hPartial (s n))
    calc
      _ = ∫⁻ x : E4, liminf (fun n => ell n x) atTop ∂ν := lintegral_congr_ae hLimit.symm
      _ ≤ liminf (fun n => ∫⁻ x : E4, ell n x ∂ν) atTop :=
        lintegral_liminf_le' (fun n => hNormMeas (finiteSum (s n)))
      _ ≤ _ := by simpa only [liminf_const] using liminf_le_liminf hCompare
  have hbMeas : AEStronglyMeasurable (fun x : E4 => |b x|) ν :=
    continuous_abs.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable b).mono_measure Measure.restrict_le_self)
  have hbInt : Integrable (fun x : E4 => |b x|) ν := by
    refine ⟨hbMeas, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [Real.enorm_abs] using hBound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hbInt, (ENNReal.ofReal_le_ofReal_iff hM).mp ?_⟩
  rw [← lintegral_enorm_eq_ofReal_integral_abs hbInt]
  exact hBound

run_cmd recordBoundary "ACTUAL_L2_FINITE_SUBSET_AE_SUBSEQUENCE_AND_FATOU_END"

private abbrev CubeIndex := ℤ × (Fin 4 → ℤ)

private abbrev width (q : CubeIndex) : ℝ := (2 : ℝ) ^ q.1
private abbrev lower (q : CubeIndex) (l : Fin 4) : ℝ := (q.2 l : ℝ) * width q

private abbrev cube (q : CubeIndex) : Set E4 :=
  {x : E4 | ∀ l : Fin 4, lower q l ≤ x l ∧ x l < ((q.2 l : ℝ) + 1) * width q}

private abbrev enlarged (q : CubeIndex) : Set E4 :=
  {x : E4 | ∀ l : Fin 4, lower q l - 2 * width q ≤ x l ∧ x l < lower q l + 3 * width q}

private abbrev center (q : CubeIndex) : E4 :=
  WithLp.toLp 2 (fun l : Fin 4 => lower q l + width q / 2)

private theorem actual_cube_geometry (q : CubeIndex) :
    MeasurableSet (cube q) ∧ MeasurableSet (enlarged q) ∧ volume4 (enlarged q) = 625 * volume4 (cube q) ∧
      cube q ⊆ Metric.closedBall (center q) (width q) ∧
      Metric.closedBall (center q) (2 * width q) ⊆ enlarged q := by
  have hw : 0 < width q := by unfold width; positivity
  have hCube : {x : E4 | ∀ l : Fin 4, lower q l ≤ x l ∧ x l < lower q l + width q} =
      cube q := by
    ext x
    simp only [cube, lower, Set.mem_ofPred_eq, add_mul, one_mul]
  obtain ⟨hQM, h5M, _, hVol, hIn, hOut⟩ :=
    FourCoordinateHalfOpenCubeGeometry.original_half_open_cube_volume_and_enlargement
      (lower q) (width q) hw
  change MeasurableSet {x : E4 | ∀ l : Fin 4, lower q l ≤ x l ∧ x l < lower q l + width q}
    at hQM
  change volume4 (enlarged q) = 625 *
    volume4 {x : E4 | ∀ l : Fin 4, lower q l ≤ x l ∧ x l < lower q l + width q} at hVol
  change closure {x : E4 | ∀ l : Fin 4, lower q l ≤ x l ∧ x l < lower q l + width q} ⊆
    Metric.closedBall (center q) (width q) at hIn
  rw [hCube] at hQM hVol hIn
  exact ⟨hQM, h5M, hVol, subset_closure.trans hIn, hOut⟩

private theorem enlarged_union_measure {J : Type} [Countable J] (q : J → CubeIndex)
    (hDisjoint : Pairwise (fun j k => Disjoint (cube (q j)) (cube (q k))))
    (limit : ℝ) (hLimit : volume4 (⋃ j, cube (q j)) ≤ ENNReal.ofReal limit) :
    MeasurableSet (⋃ j, enlarged (q j)) ∧
      volume4 (⋃ j, enlarged (q j)) ≤ ENNReal.ofReal (625 * limit) := by
  have hMeasure : volume4 (⋃ j, cube (q j)) = ∑' j, volume4 (cube (q j)) :=
    measure_iUnion hDisjoint (fun j => (actual_cube_geometry (q j)).1)
  refine ⟨MeasurableSet.iUnion (fun j => (actual_cube_geometry (q j)).2.1), ?_⟩
  calc
    _ ≤ ∑' j, volume4 (enlarged (q j)) := measure_iUnion_le _
    _ = 625 * ∑' j, volume4 (cube (q j)) := by
      simp only [(fun j => (actual_cube_geometry (q j)).2.2.1), ENNReal.tsum_mul_left]
    _ = 625 * volume4 (⋃ j, cube (q j)) := by rw [hMeasure]
    _ ≤ 625 * ENNReal.ofReal limit := by gcongr
    _ = ENNReal.ofReal (625 * limit) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 625)]
      norm_num

run_cmd recordBoundary "ACTUAL_CUBE_ENLARGEMENT_MEASURE_625_END"

theorem original_newton_dyadic_bad_part_exterior_bound :
  let μ : Measure E4 := volume;
    let H := Lp ℝ 2 μ;
    let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
    let C := A * (2 * μ.real (Metric.ball (0 : E4) 1));
    ∀ i j : Fin 4, ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧
      (∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
        let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
        let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
        let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y) ∂μ;
        (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D u i) j) ∧
      ∀ (f g : E4 → ℝ), Integrable f μ → Integrable g μ →
        ∀ (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (t : ℝ), 0 < t →
        let I := ℤ × (Fin 4 → ℤ);
        let h := fun (q : I) => (2 : ℝ) ^ q.1;
        let a := fun (q : I) (l : Fin 4) => (q.2 l : ℝ) * h q;
        let Q := fun (q : I) => {x : E4 | ∀ l : Fin 4, a q l ≤ x l ∧ x l < ((q.2 l : ℝ) + 1) * h q};
        let hot := fun q : I => t * (h q)^4 < ∫ x in Q q, |f x| ∂μ;
        let maximal := fun q : I => hot q ∧ ∀ r : I, q.1 < r.1 → Q q ⊆ Q r → ¬ hot r;
        let J := {q : I // maximal q};
        let Ω := ⋃ q : J, Q q.1;
        let Ω5 := ⋃ q : J, {x : E4 | ∀ l : Fin 4,
          a q.1 l - 2 * h q.1 ≤ x l ∧ x l < a q.1 l + 3 * h q.1};
        (∀ x : E4, x ∉ Ω → g x = f x) →
        (∀ (q : J) (x : E4), x ∈ Q q.1 → g x = (∫ y in Q q.1, f y ∂μ) / (h q.1)^4) →
        MeasurableSet Ω5 ∧ μ Ω5 ≤ ENNReal.ofReal (625 * ((∫ y : E4, |f y| ∂μ) / t)) ∧
        let b := T (hf.toLp f - hg.toLp g);
        IntegrableOn (fun x : E4 => |b x|) Ω5ᶜ μ ∧
        (∫ x in Ω5ᶜ, |b x| ∂μ) ≤ (2 * C) * (∫ y : E4, |f y| ∂μ) := by
  intro μ H A C i j
  obtain ⟨T, hTNorm, hCore, hTail⟩ :=
    FourCoordinateNewtonMeanZeroTail.original_newton_hessian_mean_zero_input_tail i j
  refine ⟨T, hTNorm, hCore, ?_⟩
  intro f g hfInt hgInt hf hg t ht I h a Q hot maximal J Ω Ω5 hOutside hAverage
  obtain ⟨_, hDisjoint, _, _, hVolume⟩ :=
    FourCoordinateDyadicStoppingCubes.original_dyadic_maximal_stopping_cubes f hfInt t ht
  obtain ⟨hΩ5, hVolume5⟩ :=
    enlarged_union_measure (fun q : J => q.1) hDisjoint ((∫ x : E4, |f x| ∂μ) / t) hVolume
  refine ⟨hΩ5, hVolume5, ?_⟩
  intro b
  let avg (q : I) := (∫ x in Q q, f x ∂μ) / (h q)^4
  let bad (q : J) := (Q q.1).indicator (fun x : E4 => f x - avg q.1)
  let diff (x : E4) := f x - g x
  obtain ⟨hdiff, B, hData, hSum, hMass⟩ :=
    FourCoordinateDyadicBadParts.original_dyadic_bad_parts_cancellation_and_l2_sum
      f g hfInt hgInt hf hg t ht hOutside hAverage
  have hDiffLp : hdiff.toLp diff = hf.toLp f - hg.toLp g := hf.toLp_sub hg
  have hSumT : HasSum (fun q : J => T (B q)) b := by
    have hT := T.hasSum hSum
    change HasSum (fun q : J => T (B q)) (T (hdiff.toLp diff)) at hT
    rw [hDiffLp] at hT
    exact hT
  let S := Ω5ᶜ
  have hC : 0 ≤ C := by
    dsimp [C, A]
    positivity
  let mass (q : J) := ENNReal.ofReal C * ENNReal.ofReal (∫ y : E4, |bad q y| ∂μ)
  have hEach (q : J) : (∫⁻ x : E4, ‖(T (B q)) x‖ₑ ∂μ.restrict S) ≤ mass q := by
    let V := (Metric.closedBall (center q.1) (2 * width q.1))ᶜ
    have hSub : S ⊆ V := fun x hx hxBall => hx
      (mem_iUnion.mpr ⟨q, (actual_cube_geometry q.1).2.2.2.2 hxBall⟩)
    have hRepr : (fun x : E4 => B q x) =ᵐ[μ] bad q := (hData q).2.2
    have hBInt : Integrable (fun x : E4 => B q x) μ := (hData q).1.congr hRepr.symm
    have hMean : (∫ x : E4, B q x ∂μ) = 0 :=
      (integral_congr_ae hRepr).trans (hData q).2.1
    have hw : 0 < width q.1 := by unfold width; positivity
    have hSupport : (fun x : E4 => B q x) =ᵐ[μ.restrict (Metric.closedBall (center q.1) (width q.1))ᶜ]
        (0 : E4 → ℝ) := by
      have hBallMeas : MeasurableSet (Metric.closedBall (center q.1) (width q.1))ᶜ :=
        Metric.isClosed_closedBall.measurableSet.compl
      filter_upwards [hRepr.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem (μ := μ) hBallMeas] with x hx hxBall
      have hxCube : x ∉ Q q.1 :=
        fun hm => hxBall ((actual_cube_geometry q.1).2.2.2.1 hm)
      change B q x = 0
      change B q x = (Q q.1).indicator (fun y : E4 => f y - avg q.1) x at hx
      rw [hx, Set.indicator_of_notMem hxCube]
    obtain ⟨hVInt, hVBound⟩ := hTail (center q.1) (width q.1) hw (B q) hBInt hMean hSupport
    have hVInt' : IntegrableOn (fun x : E4 => |T (B q) x|) V μ := hVInt
    have hSInt : IntegrableOn (fun x : E4 => |T (B q) x|) S μ := hVInt'.mono_set hSub
    have hSLe : (∫ x in S, |T (B q) x| ∂μ) ≤ ∫ x in V, |T (B q) x| ∂μ :=
      setIntegral_mono_set hVInt' (Eventually.of_forall fun x => abs_nonneg (T (B q) x))
        hSub.eventuallySubset
    calc
      _ = ENNReal.ofReal (∫ x in S, |T (B q) x| ∂μ) :=
        lintegral_enorm_eq_ofReal_integral_abs hSInt
      _ ≤ ENNReal.ofReal (C * ∫ x : E4, |B q x| ∂μ) :=
        ENNReal.ofReal_le_ofReal (hSLe.trans hVBound)
      _ = mass q := by
        rw [ENNReal.ofReal_mul hC, integral_congr_ae
          (hRepr.mono fun _ hx => congrArg abs hx)]
  have hTotal : (∑' q : J, mass q) ≤ ENNReal.ofReal ((2 * C) * ∫ y : E4, |f y| ∂μ) := by
    unfold mass
    rw [ENNReal.tsum_mul_left]
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * ∫ y : E4, |f y| ∂μ) :=
        by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul hC]
        congr 1
        ring
  have hNonneg : 0 ≤ (2 * C) * ∫ y : E4, |f y| ∂μ :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (integral_nonneg fun y => abs_nonneg (f y))
  exact countable_sum_restricted_exterior_bound S (fun q => T (B q)) b hSumT mass hEach
    ((2 * C) * ∫ y : E4, |f y| ∂μ) hNonneg hTotal

run_cmd recordBoundary "ACTUAL_NEWTON_BAD_PART_EXTERIOR_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonBadPartExterior

set_option linter.ambiguousOpen false

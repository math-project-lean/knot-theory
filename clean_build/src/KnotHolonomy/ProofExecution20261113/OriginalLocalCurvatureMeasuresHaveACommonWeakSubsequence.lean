import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureConcentrationSelectsItsFirstMassRadius

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ENNReal NNReal BoundedContinuousFunction
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalCurvatureMeasuresHaveACommonWeakSubsequence

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let t ← IO.monoMsNow
  Lean.logInfo m!"B943_BOUNDARY {label} {t}"

run_cmd recordBoundary "SOURCE_BEGIN"

private abbrev X := S4StereographicMetric.E4

private theorem supported_probability_compact {K : Set X} (hK : IsCompact K) :
    IsCompact {P : ProbabilityMeasure X | P.toFiniteMeasure Kᶜ = 0} := by
  have hRange : IsClosed (range (ProbabilityMeasure.toFiniteMeasure (Ω := X))) := by
    rw [ProbabilityMeasure.range_toFiniteMeasure]
    exact isClosed_eq FiniteMeasure.continuous_mass continuous_const
  have hCompact := isCompact_setOfPred_finiteMeasure_le_of_isCompact (1 : ℝ≥0) hK
  have hPreimage := (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).isInducing
    |>.isCompact_preimage hRange hCompact
  simpa only [preimage_ofPred_eq, ProbabilityMeasure.mass_toFiniteMeasure, le_refl, true_and]
    using hPreimage

/-- Normalize on a compact enlargement that contains the Dirac point for zero mass. The
scaled probability limit is then in the closed set with the original support and mass bound. -/
private theorem extract_weak_subsequence
    {K : Set X} (hK : IsCompact K) (C : ℝ≥0) (μ : ℕ → FiniteMeasure X)
    (hMass : ∀ n, (μ n).mass ≤ C) (hSupport : ∀ n, (μ n) Kᶜ = 0) :
    ∃ (s : ℕ → ℕ) (ν : FiniteMeasure X), StrictMono s ∧
      ν Kᶜ = 0 ∧ ν.mass ≤ C ∧ Tendsto (fun n => μ (s n)) atTop (𝓝 ν) := by
  classical
  let K' := insert (0 : X) K
  have hK' : IsCompact K' := hK.insert 0
  let P (n : ℕ) : ProbabilityMeasure X :=
    if μ n = 0 then (Measure.dirac (0 : X)).toProbabilityMeasure
    else (μ n).normalize
  have hScaling (n : ℕ) : (μ n).mass • (P n).toFiniteMeasure = μ n := by
    by_cases h : μ n = 0
    · simp only [h, FiniteMeasure.zero_mass, zero_smul]
    · simpa only [P, ite_eq_right h] using (μ n).self_eq_mass_smul_normalize.symm
  have hSupport' (n : ℕ) : (P n : Measure X) K'ᶜ = 0 := by
    by_cases h : μ n = 0
    · have hOrigin : (0 : X) ∉ K'ᶜ := by simp [K']
      have hDirac : Measure.dirac (0 : X) K'ᶜ = 0 := by
        rw [Measure.dirac_apply, Set.indicator_of_notMem hOrigin]
      simpa only [P, ite_eq_left h, Measure.coe_toProbabilityMeasure] using hDirac
    · have hNull := (FiniteMeasure.null_iff_toMeasure_null (μ n) Kᶜ).mp (hSupport n)
      have hNull' : (μ n : Measure X) K'ᶜ = 0 := by
        apply le_antisymm _ bot_le
        calc
          (μ n : Measure X) K'ᶜ ≤ (μ n : Measure X) Kᶜ :=
            measure_mono (compl_subset_compl.mpr (subset_insert 0 K))
          _ = 0 := hNull
      simp only [P, ite_eq_right h, FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ h,
        Measure.coe_nnreal_smul_apply, hNull', mul_zero]
  let F (n : ℕ) : ℝ≥0 × ProbabilityMeasure X := ((μ n).mass, P n)
  have hCompact :
      IsCompact (Icc (0 : ℝ≥0) C ×ˢ
        {P : ProbabilityMeasure X | P.toFiniteMeasure K'ᶜ = 0}) :=
    isCompact_Icc.prod (supported_probability_compact hK')
  obtain ⟨p, -, s, hs, hTendsto⟩ := hCompact.tendsto_subseq (x := F)
    (fun n => ⟨⟨zero_le, hMass n⟩,
      (FiniteMeasure.null_iff_toMeasure_null _ _).mpr (hSupport' n)⟩)
  let ν := p.1 • p.2.toFiniteMeasure
  have hWeak : Tendsto (fun n => μ (s n)) atTop (𝓝 ν) := by
    have hFirst := (continuous_fst.tendsto p).comp hTendsto
    have hSecond := ((ProbabilityMeasure.toFiniteMeasure_continuous (Ω := X)).tendsto p.2).comp
      ((continuous_snd.tendsto p).comp hTendsto)
    have hScaled := hFirst.smul hSecond
    change Tendsto (fun n => (μ (s n)).mass • (P (s n)).toFiniteMeasure)
      atTop (𝓝 ν) at hScaled
    simpa only [hScaling] using hScaled
  have hClosed := (isCompact_setOfPred_finiteMeasure_le_of_isCompact C hK).isClosed
  have hν : ν ∈ {m : FiniteMeasure X | m.mass ≤ C ∧ m Kᶜ = 0} :=
    hClosed.mem_of_tendsto hWeak (Eventually.of_forall fun n => ⟨hMass (s n), hSupport (s n)⟩)
  exact ⟨s, ν, hs, hν.2, hν.1, hWeak⟩

run_cmd recordBoundary "COMPACT_WEAK_SUBSEQUENCE_KERNEL_CHECKED"

private theorem closed_ball_mass_tendsto_atom (ν : FiniteMeasure X) (x : X) :
    Tendsto (fun r : ℝ => (ν : Measure X) (Metric.closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 ((ν : Measure X) {x})) := by
  have hInter : (⋂ r > (0 : ℝ), Metric.closedBall x r) = {x} := by
    ext y
    simp only [mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      have hpos : 0 < dist y x := dist_pos.mpr hne
      have hle := h (dist y x / 2) (half_pos hpos)
      linarith
    · rintro rfl r hr
      simpa only [dist_self] using hr.le
  change Tendsto ((ν : Measure X) ∘ Metric.closedBall x) (𝓝[>] (0 : ℝ)) _
  rw [← hInter]
  exact tendsto_measure_biInter_gt
    (fun _ _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun _ _ _ hij => Metric.closedBall_subset_closedBall hij)
    ⟨1, zero_lt_one, (measure_lt_top _ _).ne⟩

private theorem weak_atom_upper_test {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X}
    (hWeak : Tendsto μ atTop (𝓝 ν)) (x : X) {m : ℝ≥0∞}
    (hAtom : (ν : Measure X) {x} < m) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, (μ n : Measure X) (Metric.closedBall x r) < m := by
  let := nhdsGT_neBot (0 : ℝ)
  have hEarly := (closed_ball_mass_tendsto_atom ν x).eventually_lt_const hAtom
  obtain ⟨r, hBall, hr⟩ := (hEarly.and self_mem_nhdsWithin).exists
  have hUpper := FiniteMeasure.limsup_measure_closed_le_of_tendsto hWeak
    (F := Metric.closedBall x r) Metric.isClosed_closedBall
  exact ⟨r, hr, eventually_lt_of_limsup_lt (hUpper.trans_lt hBall)⟩

private theorem weak_atom_lower_test {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X}
    (hWeak : Tendsto μ atTop (𝓝 ν)) {x : X} {z : ℕ → X} {ρ : ℕ → ℝ} {m : ℝ≥0∞}
    (hz : Tendsto z atTop (𝓝 x)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hMass : ∀ᶠ n in atTop, m ≤ (μ n : Measure X) (Metric.closedBall (z n) (ρ n))) :
    m ≤ (ν : Measure X) {x} := by
  by_contra! hAtom
  obtain ⟨r, hr, hSmall⟩ := weak_atom_upper_test hWeak x hAtom
  have hDist : Tendsto (fun n => dist (z n) x + ρ n) atTop (𝓝 0) := by
    have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
    simpa only [dist_self, zero_add] using (hz.dist hx).add hρ
  obtain ⟨n, hTooSmall, hDistance, hLarge⟩ :=
    (hSmall.and ((hDist.eventually_lt_const hr).and hMass)).exists
  have hSubset : Metric.closedBall (z n) (ρ n) ⊆ Metric.closedBall x r := by
    intro y hy
    have hy' := Metric.mem_closedBall.mp hy
    apply Metric.mem_closedBall.mpr
    calc
      dist y x ≤ dist y (z n) + dist (z n) x := dist_triangle _ _ _
      _ ≤ r := by linarith
  exact (not_le_of_gt hTooSmall) (hLarge.trans (measure_mono hSubset))

run_cmd recordBoundary "CLOSED_BALL_ATOM_TESTS_KERNEL_CHECKED"


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_original_bounded_curvature_measures_admit_the_same_local_weak_limit :
let E4 := S4StereographicMetric.E4;
  let μ := fun (e : ℕ → E4 → ℝ) n =>
    (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x));
  ∀ (K : Set E4), IsCompact K →
    ∀ (e : ℕ → E4 → ℝ) (M : ℝ),
      0 ≤ M →
      (∀ n, Integrable (e n) (volume : Measure E4)) →
      (∀ n x, 0 ≤ e n x) →
      (∀ n, ∀ᵐ x ∂(volume.restrict Kᶜ : Measure E4), e n x = 0) →
      (∀ n, (∫ x : E4, e n x) ≤ M) →
      ∃ (s : ℕ → ℕ) (ν : Measure E4),
        StrictMono s ∧ IsFiniteMeasure ν ∧ ν Kᶜ = 0 ∧ ν Set.univ ≤ ENNReal.ofReal M ∧
        (∀ φ : E4 →ᵇ ℝ,
          Tendsto (fun n => ∫ x, φ x ∂(μ e (s n))) atTop (𝓝 (∫ x, φ x ∂ν))) ∧
        (∀ (x : E4) (α : ℝ), 0 < α → ν {x} < ENNReal.ofReal α →
          ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
            μ e (s n) (Metric.closedBall x r) < ENNReal.ofReal α) ∧
        ∀ (x : E4) (z : ℕ → E4) (ρ : ℕ → ℝ) (α : ℝ), 0 < α →
          Tendsto z atTop (𝓝 x) → Tendsto ρ atTop (𝓝 0) →
          (∀ᶠ n in atTop, ENNReal.ofReal α ≤ μ e (s n) (Metric.closedBall (z n) (ρ n))) →
          ENNReal.ofReal α ≤ ν {x}
:= by
  intro E4 μ K hK e M _hNonnegM hInt hNonneg hSupport hMass
  have hFinite (n : ℕ) : IsFiniteMeasure (μ e n) :=
    (OriginalCurvatureConcentrationSelectsItsFirstMassRadius.the_original_curvature_measures_have_their_first_positive_mass_radius e hInt hNonneg).1 n
  let μf (n : ℕ) : FiniteMeasure X := ⟨μ e n, hFinite n⟩
  have hUniv (n : ℕ) : (μ e n) univ ≤ ENNReal.ofReal M := by
    change ((volume : Measure X).withDensity (fun x => ENNReal.ofReal (e n x))) univ ≤ _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hInt n) (Eventually.of_forall (hNonneg n))]
    exact ENNReal.ofReal_le_ofReal (hMass n)
  have hMass' (n : ℕ) : (μf n).mass ≤ (ENNReal.ofReal M).toNNReal := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass,
      ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    exact hUniv n
  have hSupport' (n : ℕ) : μf n Kᶜ = 0 := by
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    change ((volume : Measure X).withDensity (fun x => ENNReal.ofReal (e n x))) Kᶜ = 0
    rw [withDensity_apply _ hK.measurableSet.compl]
    exact lintegral_eq_zero_of_ae_eq_zero ((hSupport n).mono fun x hx => by simp [hx])
  obtain ⟨s, ν, hs, hνSupport, hνMass, hWeak⟩ :=
    extract_weak_subsequence hK _ μf hMass' hSupport'
  refine ⟨s, ν, hs, ν.prop, (FiniteMeasure.null_iff_toMeasure_null _ _).mp hνSupport,
    ?_, ?_, ?_, ?_⟩
  · rw [← FiniteMeasure.ennreal_mass, ← ENNReal.coe_toNNReal
      (a := ENNReal.ofReal M) ENNReal.ofReal_ne_top, ENNReal.coe_le_coe]
    exact hνMass
  · exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak
  · intro x α _hα hAtom
    exact weak_atom_upper_test hWeak x hAtom
  · intro x z ρ α _hα hz hρ hBig
    exact weak_atom_lower_test hWeak hz hρ hBig

run_cmd recordBoundary "EXACT_LOCAL_WEAK_LIMIT_AND_ATOM_TEST_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalLocalCurvatureMeasuresHaveACommonWeakSubsequence

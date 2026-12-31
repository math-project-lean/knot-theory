import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

open OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets
open private compact_chart_measure chart_restrict chartMeasure from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets

-- Apply the compact estimate on the entire closure first. Only the source
-- measure is then reduced to the open set, keeping the same target image.
private theorem compression_on_open_set
    (F : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hInv : ContDiffOn ℝ ∞ F.symm F.target)
    (hc : IsCompact (closure O)) (hs : closure O ⊆ F.source) :
    let K := F '' closure O
    let ν := (volume : Measure E4).restrict O
    let η := (volume : Measure E4).restrict K
    IsCompact K ∧ AEMeasurable (fun x => F x) ν ∧
      ∃ C : ℝ, 1 ≤ C ∧
        Measure.map (fun x => F x) ν ≤ ENNReal.ofReal C • η := by
  intro K ν η
  have hK : IsCompact K :=
    hc.image_of_continuousOn (hF.continuousOn.mono hs)
  have hKt : K ⊆ F.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact F.map_source (hs hx)
  let ρ : E4 → ℝ := fun _ => 1
  have hρ : Measurable ρ := measurable_const
  have hρpos : ∀ x ∈ F.target, 0 < ρ x := fun _ _ => zero_lt_one
  have unit_density (S : Set E4) :
      chartMeasure S ρ = (volume : Measure E4).restrict S := by
    unfold chartMeasure
    simp only [ρ, ENNReal.ofReal_one, withDensity_const, one_smul]
  let σ := (volume : Measure E4).restrict (closure O)
  have hσ : (chartMeasure F.source ρ).restrict (closure O) = σ :=
    (chart_restrict hc.measurableSet hs ρ).trans (unit_density _)
  have hη : (chartMeasure F.target ρ).restrict K = η :=
    (chart_restrict hK.measurableSet hKt ρ).trans (unit_density _)
  obtain ⟨_, hm, C, hC, hmap⟩ :=
    compact_chart_measure F ρ ρ hρ hρ continuousOn_const continuousOn_const
      hρpos hF hInv (closure O) hc hs
  have hmσ : AEMeasurable (fun x => F x) σ := by
    rw [← hσ]
    exact hm
  have hmapσ : Measure.map (fun x => F x) σ ≤ ENNReal.ofReal C • η := by
    rw [← hσ, ← hη]
    exact hmap
  have hνσ : ν ≤ σ := Measure.restrict_mono_set _ subset_closure
  refine ⟨hK, hmσ.mono_measure hνσ, C, hC, ?_⟩
  calc
    Measure.map (fun x => F x) ν
        ≤ Measure.map (fun x => F x) σ :=
      Measure.map_mono_of_aemeasurable hνσ hmσ
    _ ≤ ENNReal.ofReal C • η := hmapσ

-- The same compact bound serves both the Jacobian components at infinity
-- and the scalar test at exponent two.
private theorem compact_scalar_row
    {O : Set E4} (ho : IsOpen O) (hc : IsCompact (closure O))
    (a : E4 → ℝ) (ha : ContinuousOn a (closure O)) (p : ℝ≥0∞) :
    MemLp a p ((volume : Measure E4).restrict O) := by
  have hsize : (volume : Measure E4) O < ⊤ := by
    calc
      (volume : Measure E4) O ≤ volume (closure O) :=
        measure_mono subset_closure
      _ < ⊤ := hc.measure_lt_top
  letI : IsFiniteMeasure ((volume : Measure E4).restrict O) :=
    isFiniteMeasure_restrict.mpr hsize.ne
  have hlocal : ContinuousOn a O := ha.mono subset_closure
  have hm : AEStronglyMeasurable a ((volume : Measure E4).restrict O) :=
    hlocal.aestronglyMeasurable ho.measurableSet
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn ha
  have hbound : ∀ᵐ x ∂((volume : Measure E4).restrict O), ‖a x‖ ≤ R := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hx' : x ∈ closure O := subset_closure hx
    exact hR x hx'
  exact MemLp.of_bound hm R hbound

private theorem continuous_matrix_entries
    (F : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (ho : IsOpen O) (hc : IsCompact (closure O)) (hs : closure O ⊆ F.source)
    (i j : Fin 4) :
    let a := fun x : E4 =>
      (fderiv ℝ (fun z => F z) x (S4StereographicMetric.basis i)).ofLp j
    ContinuousOn a (closure O) ∧
      MemLp a ⊤ ((volume : Measure E4).restrict O) := by
  intro a
  have hd : ContinuousOn (fderiv ℝ (fun z => F z)) (closure O) :=
    (hF.continuousOn_fderiv_of_isOpen F.open_source (by simp)).mono hs
  let v : E4 := S4StereographicMetric.basis i
  have hv : ContinuousOn (fun x => fderiv ℝ (fun z => F z) x v) (closure O) :=
    hd.clm_apply continuousOn_const
  have hj : Continuous (fun w : E4 => w.ofLp j) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j
  have ha : ContinuousOn a (closure O) := by
    change ContinuousOn
      (fun x => (fderiv ℝ (fun z => F z) x v).ofLp j) (closure O)
    exact hj.comp_continuousOn hv
  exact ⟨ha, compact_scalar_row ho hc a ha ⊤⟩

-- Keep the estimate on differences in the extended nonnegative reals.
-- No choice of representatives in the Lp quotient is required.
private theorem pullback_difference_limit
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν η : Measure E4} {T : E4 → E4}
    (hm : AEMeasurable T ν) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map T ν ≤ c • η)
    (d : ℕ → E4 → E) (hd : ∀ n, MemLp (d n) 2 η)
    (hlim : Tendsto (fun n => eLpNorm (d n) 2 η) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (d n ∘ T) 2 ν) atTop (𝓝 0) := by
  let k : ℝ≥0∞ := c ^ (1 / (2 : ℝ≥0∞)).toReal
  have hk : k ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc
  have hkLim :
      Tendsto (fun n => k * eLpNorm (d n) 2 η) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul hlim (a := k) (Or.inr hk))
  have hbound (n : ℕ) :
      eLpNorm (d n ∘ T) 2 ν ≤ k * eLpNorm (d n) 2 η := by
    have hscaled : MemLp (d n) 2 (c • η) := (hd n).smul_measure hc
    have hmapped : MemLp (d n) 2 (Measure.map T ν) :=
      hscaled.mono_measure hmap
    calc
      _ = eLpNorm (d n) 2 (Measure.map T ν) :=
        (eLpNorm_map_measure hmapped.aestronglyMeasurable hm).symm
      _ ≤ eLpNorm (d n) 2 (c • η) := eLpNorm_mono_measure _ hmap
      _ ≤ k * eLpNorm (d n) 2 η :=
        eLpNorm_smul_measure_le c (d n) 2 η
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hkLim (fun _ => bot_le) hbound

-- Pair each pulled back row with one scalar test in L², including its
-- limit. Hölder bounds the entire L¹ error before taking the integral.
private theorem weighted_test_convergence
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ν : Measure E4} (a : E4 → ℝ) (f : E4 → E) (g : ℕ → E4 → E)
    (ha : MemLp a 2 ν) (hf : MemLp f 2 ν) (hg : ∀ n, MemLp (g n) 2 ν)
    (hlim : Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 ν)
      atTop (𝓝 0)) :
    Integrable (fun x => a x • f x) ν ∧
    (∀ n, Integrable (fun x => a x • g n x) ν) ∧
    Tendsto (fun n => ∫ x, a x • g n x ∂ν) atTop
      (𝓝 (∫ x, a x • f x ∂ν)) := by
  have hpair (u : E4 → E) (hu : MemLp u 2 ν) :
      Integrable (fun x => a x • u x) ν := by
    have hprod : MemLp (a • u) 1 ν := ha.smul hu
    exact memLp_one_iff_integrable.mp hprod
  have hfi := hpair f hf
  have hgi (n : ℕ) := hpair (g n) (hg n)
  refine ⟨hfi, hgi, ?_⟩
  apply tendsto_integral_of_L1 (fun x => a x • f x)
    hfi.aestronglyMeasurable (Eventually.of_forall hgi)
  let d := fun (n : ℕ) (x : E4) => g n x - f x
  have hd (n : ℕ) : MemLp (d n) 2 ν := (hg n).sub hf
  have hlim' :
      Tendsto (fun n => eLpNorm a 2 ν * eLpNorm (d n) 2 ν)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul hlim (Or.inr ha.eLpNorm_lt_top.ne))
  have hholder (n : ℕ) :
      eLpNorm (a • d n) 1 ν ≤ eLpNorm a 2 ν * eLpNorm (d n) 2 ν := by
    have hma : AEStronglyMeasurable a ν := ha.aestronglyMeasurable
    have hmn : AEStronglyMeasurable (d n) ν := (hd n).aestronglyMeasurable
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hma hmn
  have hpoint (n : ℕ) (x : E4) :
      a x • g n x - a x • f x = (a • d n) x :=
    (smul_sub (a x) (g n x) (f x)).symm
  have herr (n : ℕ) :
      (∫⁻ x, ‖a x • g n x - a x • f x‖ₑ ∂ν) ≤
        eLpNorm a 2 ν * eLpNorm (d n) 2 ν := by
    have hmd : AEStronglyMeasurable (a • d n) ν :=
      (hpair (d n) (hd n)).aestronglyMeasurable
    calc
      _ = ∫⁻ x, ‖(a • d n) x‖ₑ ∂ν := by
        simp only [hpoint]
      _ = eLpNorm (a • d n) 1 ν :=
        (eLpNorm_one_eq_lintegral_enorm hmd).symm
      _ ≤ _ := hholder n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim' (fun _ => bot_le) herr

theorem one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits :
  ∀ (F : OpenPartialHomeomorph E4 E4) (O : Set E4),
    let K := F '' closure O
    let ν := (volume : Measure E4).restrict O
    let η := (volume : Measure E4).restrict K
    let P := fun (i j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F z) x (S4StereographicMetric.basis i)).ofLp j
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    IsOpen O → O ⊆ Ball → closure O ⊆ F.source →
    IsCompact K ∧ AEMeasurable (fun x => F x) ν ∧
    (∃ C : ℝ, 1 ≤ C ∧ Measure.map (fun x => F x) ν ≤ ENNReal.ofReal C • η) ∧
    (∀ p : E4 → Prop, (∀ᵐ y ∂η, p y) → ∀ᵐ x ∂ν, p (F x)) ∧
    (∀ i j, ContinuousOn (P i j) (closure O) ∧ MemLp (P i j) ⊤ ν) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      (∀ (p : ℝ≥0∞) (f : E4 → E), MemLp f p η → MemLp (fun x => f (F x)) p ν) ∧
      ∀ (a : E4 → ℝ) (f : E4 → E) (g : ℕ → E4 → E),
        ContinuousOn a (closure O) →
        MemLp f 2 η → (∀ n, MemLp (g n) 2 η) →
        Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 η) atTop (𝓝 0) →
        Integrable (fun x => a x • f (F x)) ν ∧
        (∀ n, Integrable (fun x => a x • g n (F x)) ν) ∧
        Tendsto (fun n => ∫ x, a x • g n (F x) ∂ν) atTop (𝓝 (∫ x, a x • f (F x) ∂ν)) := by
  intro F O K ν η P hF hInv ho hBall hs
  have hb : Bornology.IsBounded O :=
    (show Bornology.IsBounded Ball from Metric.isBounded_ball).subset hBall
  have hc : IsCompact (closure O) := hb.isCompact_closure
  -- In particular this argument requires no smoothness of the boundary
  -- of O. All changes of variables take place inside the chart source.
  obtain ⟨hK, hm, C, hC, hmap⟩ :=
    compression_on_open_set F O hF hInv hc hs
  let c := ENNReal.ofReal C
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnull (p : E4 → Prop) (hp : ∀ᵐ y ∂η, p y) :
      ∀ᵐ x ∂ν, p (F x) := by
    have hscaled : ∀ᵐ y ∂(c • η), p y :=
      Measure.ae_smul_measure hp c
    have hmapped : ∀ᵐ y ∂(Measure.map (fun x => F x) ν), p y :=
      ae_mono hmap hscaled
    exact ae_of_ae_map hm hmapped
  have hentries (i j : Fin 4) :
      ContinuousOn (P i j) (closure O) ∧ MemLp (P i j) ⊤ ν :=
    continuous_matrix_entries F O hF ho hc hs i j
  refine ⟨hK, hm, ⟨C, hC, hmap⟩, hnull, hentries, ?_⟩
  intro E instAdd instNorm instComplete
  have hpull (p : ℝ≥0∞) (u : E4 → E) (hu : MemLp u p η) :
      MemLp (fun x => u (F x)) p ν := by
    have hscaled : MemLp u p (c • η) := hu.smul_measure hct
    have hmapped : MemLp u p (Measure.map (fun x => F x) ν) :=
      hscaled.mono_measure hmap
    exact hmapped.comp_of_map hm
  refine ⟨hpull, ?_⟩
  intro a f g ha hf hg hlim
  let d := fun (n : ℕ) (y : E4) => g n y - f y
  have hd (n : ℕ) : MemLp (d n) 2 η :=
    (hg n).sub hf
  have ht :
      Tendsto (fun n => eLpNorm (fun x => g n (F x) - f (F x)) 2 ν)
        atTop (𝓝 0) :=
    pullback_difference_limit hm hct hmap d hd hlim
  have ha₂ : MemLp a 2 ν := compact_scalar_row ho hc a ha 2
  have hf₂ : MemLp (fun x => f (F x)) 2 ν := hpull 2 f hf
  have hg₂ (n : ℕ) : MemLp (fun x => g n (F x)) 2 ν :=
    hpull 2 (g n) (hg n)
  obtain ⟨hi, hiSeq, hiLim⟩ :=
    weighted_test_convergence a (fun x => f (F x))
      (fun n x => g n (F x)) ha₂ hf₂ hg₂ ht
  refine ⟨?_, ?_, ?_⟩
  · exact hi
  · intro n
    exact hiSeq n
  · exact hiLim

end KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

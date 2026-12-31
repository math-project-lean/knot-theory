import KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualCostTablesGiveTheVerySameLiftedWindowIntegrals


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

open OriginalASDEndHigherGraphAndPhysicalDecay

open KnotHolonomy.Dots.Development
open SphereIntegration ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalTheSingleQuaternionEndReadingAlreadyDetectsBothLocationsOfEscape
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)


namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalTableSufficesForEveryLaterEscapeWindow

private theorem fixed_weight_integrable {Y : Type} [MeasurableSpace Y]
    (μ : Measure (ℝ × Y)) (x b : ℝ)
    (ht : ∀ᵐ p ∂μ, p.1 ∈ Icc x b)
    (g : ℝ × Y → F₄) (hg : MemLp g 2 μ) :
    Integrable (fun p => (1 + p.1 - x) * ‖g p‖ ^ 2) μ := by
  have hpow : Integrable (fun p => ‖g p‖ ^ 2) μ := by
    have h₂ : MemLp g ((2 : ℕ) : ℝ≥0∞) μ := by simpa using hg
    exact h₂.integrable_norm_pow (by decide)
  have hm : Measurable (fun p : ℝ × Y => 1 + p.1 - x) :=
    (measurable_const.add measurable_fst).sub measurable_const
  apply hpow.bdd_mul (c := 1 + b - x) hm.aestronglyMeasurable
  filter_upwards [ht] with p hp
  have hlo : x ≤ p.1 := hp.1
  have hhi : p.1 ≤ b := hp.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + p.1 - x)]
  linarith

private theorem later_cost_le {Y : Type} [MeasurableSpace Y]
    (μ ν : Measure (ℝ × Y)) (hμν : μ ≤ ν)
    (x y b : ℝ) (hxy : x ≤ y)
    (hμ : ∀ᵐ p ∂μ, p.1 ∈ Icc y b)
    (hν : ∀ᵐ p ∂ν, p.1 ∈ Icc x b)
    (g : ℝ × Y → F₄) (hg : MemLp g 2 ν) :
    (∫ p, (1 + p.1 - y) * ‖g p‖ ^ 2 ∂μ) ≤
      ∫ p, (1 + p.1 - x) * ‖g p‖ ^ 2 ∂ν := by
  have hbase := fixed_weight_integrable ν x b hν g hg
  have hlater := fixed_weight_integrable μ y b hμ g (hg.mono_measure hμν)
  calc
    _ ≤ ∫ p, (1 + p.1 - x) * ‖g p‖ ^ 2 ∂μ := by
      apply integral_mono hlater (hbase.mono_measure hμν)
      intro p
      exact mul_le_mul_of_nonneg_right (by linarith : 1 + p.1 - y ≤ 1 + p.1 - x) (sq_nonneg _)
    _ ≤ _ := by
      refine integral_mono_measure hμν ?_ hbase
      filter_upwards [hν] with p hp
      have hlo : x ≤ p.1 := hp.1
      exact mul_nonneg (by linarith : 0 ≤ 1 + p.1 - x) (sq_nonneg _)

private theorem resized_cost {Y : Type} [MeasurableSpace Y]
    (μ : Measure (ℝ × Y)) (x r : ℝ) (g : ℝ × Y → F₄) :
    (∫ p, (1 + p.1 - x) * ‖r • g p‖ ^ 2 ∂μ) =
      r ^ 2 * ∫ p, (1 + p.1 - x) * ‖g p‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change (1 + p.1 - x) * ‖r • g p‖ ^ 2 = r ^ 2 * ((1 + p.1 - x) * ‖g p‖ ^ 2)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_left_comm]

private theorem same_slab_measure {Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν]
    (x y b z : ℝ) (hxy : x ≤ y) (hyz : y + 2 ≤ z) :
    (((volume : Measure ℝ).restrict (Icc y b)).prod ν).restrict
        {p : ℝ × Y | |p.1 - z| ≤ 2} =
      (((volume : Measure ℝ).restrict (Icc x b)).prod ν).restrict
        {p : ℝ × Y | |p.1 - z| ≤ 2} := by
  have hs : MeasurableSet {p : ℝ × Y | |p.1 - z| ≤ 2} :=
    by
      have hm : Measurable (fun p : ℝ × Y => p.1 - z) :=
        measurable_fst.sub measurable_const
      have habs : Measurable (fun p : ℝ × Y => |p.1 - z|) :=
        (continuous_abs : Continuous (fun t : ℝ => |t|)).measurable.comp hm
      exact measurableSet_le habs measurable_const
  have hset :
      {p : ℝ × Y | |p.1 - z| ≤ 2} ∩ (Icc y b ×ˢ (univ : Set Y)) =
      {p : ℝ × Y | |p.1 - z| ≤ 2} ∩ (Icc x b ×ˢ (univ : Set Y)) := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1, ⟨hxy.trans hp.2.1.1, hp.2.1.2⟩, hp.2.2⟩
    · intro hp
      have hlo : -(2 : ℝ) ≤ p.1 - z := (abs_le.mp hp.1).1
      exact ⟨hp.1, ⟨(by linarith : y ≤ p.1), hp.2.1.2⟩, hp.2.2⟩
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict hs, Measure.restrict_restrict hs, hset]

private theorem same_slab_cost {Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν]
    (x y b z : ℝ) (hxy : x ≤ y) (hyz : y + 2 ≤ z)
    (g : ℝ × Y → F₄) (r : ℝ) :
    (∫ p in {p : ℝ × Y | |p.1 - z| ≤ 2}, ‖r • g p‖ ^ 2
      ∂((volume : Measure ℝ).restrict (Icc y b)).prod ν) =
    r ^ 2 * (∫ p in {p : ℝ × Y | |p.1 - z| ≤ 2}, ‖g p‖ ^ 2
      ∂((volume : Measure ℝ).restrict (Icc x b)).prod ν) := by
  rw [same_slab_measure ν x y b z hxy hyz, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change ‖r • g p‖ ^ 2 = r ^ 2 * ‖g p‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem small_factor (a₀ : ℕ) (E₀ δ : ℝ) (hδ : 0 < δ) :
    ∃ A ≥ a₀, ∀ a ≥ A, (((a : ℝ) + 1)⁻¹) ^ 2 * (25 * E₀) ≤ 25 * δ := by
  have hs : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2 * (25 * E₀))
      atTop (𝓝 0) := by
    simpa using (hs.pow 2).mul_const (25 * E₀)
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 25 * δ)))
  exact ⟨max a₀ A, le_max_left _ _, fun a ha =>
    le_of_lt (hA a ((le_max_right _ _).trans ha))⟩

theorem one_fixed_physical_table_suffices_for_every_later_escape_window :
  ∀ (K : Representative) (ν a₀ : ℕ) (b : ℕ → ℝ) (E₀ : ℝ), 0 ≤ E₀ →
  ∀ (v : ∀ e : Bool, ℕ → ℝ × EndBase K e → Quaternion ℝ × F₄),
  let m := fun (a n : ℕ) (e : Bool) =>
    ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b n))).prod (endBaseVolume K ν e)
  (∀ (e : Bool) (n : ℕ), a₀ ≤ n →
    MemLp (fun p => (v e n p).2) 2 (m a₀ n e) ∧
    (∫ p, (1 + p.1 - (a₀ : ℝ)) * ‖(v e n p).2‖ ^ 2 ∂m a₀ n e) ≤ 25 * E₀) →
  let s := fun a : ℕ => ((a : ℝ) + 1)⁻¹
  let v' := fun (e : Bool) (w : ℕ × ℕ) (p : ℝ × EndBase K e) =>
    ((v e w.2 p).1, s w.1 • (v e w.2 p).2)
  (∀ (e : Bool) (a n : ℕ), a₀ ≤ a → a ≤ n →
    MemLp (fun p => (v' e (a,n) p).2) 2 (m a n e)) ∧
  (∀ e : Bool, ∀ δ : ℝ, 0 < δ → ∃ A ≥ a₀, ∀ a ≥ A, ∀ n ≥ a,
    (∫ p, (1 + p.1 - (a : ℝ)) * ‖(v' e (a,n) p).2‖ ^ 2 ∂m a n e) ≤ 25 * δ) ∧
  (∀ (e : Bool) (a n j : ℕ), a₀ ≤ a → a + 2 ≤ j → a ≤ n →
    (∫ p in {p : ℝ × EndBase K e | |p.1 - (j : ℝ)| ≤ 2},
      ‖(v' e (a,n) p).2‖ ^ 2 ∂m a n e) =
    (s a)^2 * (∫ p in {p : ℝ × EndBase K e | |p.1 - (j : ℝ)| ≤ 2},
      ‖(v e n p).2‖ ^ 2 ∂m a₀ n e)) := by
  intro K ν a₀ b E₀ _hE₀ v m hv s v'
  have hle : ∀ (e : Bool) (a n : ℕ), a₀ ≤ a → m a n e ≤ m a₀ n e := by
    intro e a n ha
    let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
    have hsub : Icc (a : ℝ) (b n) ⊆ Icc (a₀ : ℝ) (b n) :=
      fun _ hp => ⟨(Nat.cast_le.mpr ha).trans hp.1, hp.2⟩
    exact Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have htime : ∀ (e : Bool) (a n : ℕ), ∀ᵐ p ∂m a n e,
      p.1 ∈ Icc (a : ℝ) (b n) := by
    intro e a n
    let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
    have ht : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc (a : ℝ) (b n)),
        t ∈ Icc (a : ℝ) (b n) := ae_restrict_mem measurableSet_Icc
    exact (Measure.quasiMeasurePreserving_fst (ν := endBaseVolume K ν e)).ae ht
  refine ⟨?_, ?_, ?_⟩
  · intro e a n ha hn
    exact ((hv e n (ha.trans hn)).1.mono_measure (hle e a n ha)).const_smul (s a)
  · intro e δ hδ
    obtain ⟨A, hA, hsmall⟩ := small_factor a₀ E₀ δ hδ
    refine ⟨A, hA, ?_⟩
    intro a ha n hn
    have ha₀ := hA.trans ha
    obtain ⟨hg, hcost⟩ := hv e n (ha₀.trans hn)
    have hdec := later_cost_le (m a n e) (m a₀ n e) (hle e a n ha₀)
      a₀ a (b n) (Nat.cast_le.mpr ha₀) (htime e a n) (htime e a₀ n)
      (fun p => (v e n p).2) hg
    refine le_trans (le_of_eq (resized_cost (m a n e) a (s a)
      (fun p => (v e n p).2))) ?_
    exact (mul_le_mul_of_nonneg_left (hdec.trans hcost) (sq_nonneg (s a))).trans
      (hsmall a ha)
  · intro e a n j ha hj _hn
    let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
    exact same_slab_cost (endBaseVolume K ν e) a₀ a (b n) j
      (Nat.cast_le.mpr ha) (by exact_mod_cast hj) (fun p => (v e n p).2) (s a)

private theorem checkedExpected :
  ∀ (K : Representative) (ν a₀ : ℕ) (b : ℕ → ℝ) (E₀ : ℝ), 0 ≤ E₀ →
  ∀ (v : ∀ e : Bool, ℕ → ℝ × EndBase K e → Quaternion ℝ × F₄),
  let m := fun (a n : ℕ) (e : Bool) =>
    ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b n))).prod (endBaseVolume K ν e)
  (∀ (e : Bool) (n : ℕ), a₀ ≤ n →
    MemLp (fun p => (v e n p).2) 2 (m a₀ n e) ∧
    (∫ p, (1 + p.1 - (a₀ : ℝ)) * ‖(v e n p).2‖ ^ 2 ∂m a₀ n e) ≤ 25 * E₀) →
  let s := fun a : ℕ => ((a : ℝ) + 1)⁻¹
  let v' := fun (e : Bool) (w : ℕ × ℕ) (p : ℝ × EndBase K e) =>
    ((v e w.2 p).1, s w.1 • (v e w.2 p).2)
  (∀ (e : Bool) (a n : ℕ), a₀ ≤ a → a ≤ n →
    MemLp (fun p => (v' e (a,n) p).2) 2 (m a n e)) ∧
  (∀ e : Bool, ∀ δ : ℝ, 0 < δ → ∃ A ≥ a₀, ∀ a ≥ A, ∀ n ≥ a,
    (∫ p, (1 + p.1 - (a : ℝ)) * ‖(v' e (a,n) p).2‖ ^ 2 ∂m a n e) ≤ 25 * δ) ∧
  (∀ (e : Bool) (a n j : ℕ), a₀ ≤ a → a + 2 ≤ j → a ≤ n →
    (∫ p in {p : ℝ × EndBase K e | |p.1 - (j : ℝ)| ≤ 2},
      ‖(v' e (a,n) p).2‖ ^ 2 ∂m a n e) =
    (s a)^2 * (∫ p in {p : ℝ × EndBase K e | |p.1 - (j : ℝ)| ≤ 2},
      ‖(v e n p).2‖ ^ 2 ∂m a₀ n e)) := one_fixed_physical_table_suffices_for_every_later_escape_window

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalTableSufficesForEveryLaterEscapeWindow

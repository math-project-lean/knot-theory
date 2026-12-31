import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRealizesItsSameResidualMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Sub

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

private abbrev DefectAmbient := EuclideanSpace ℝ (Fin 4)

private theorem d231_closed_eventual_upper {m : ℕ → FiniteMeasure DefectAmbient}
    {L : FiniteMeasure DefectAmbient} {F : Set DefectAmbient} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hF : IsClosed F)
    (ha : (L : Measure DefectAmbient) F < a) :
    ∀ᶠ n in atTop, (m n : Measure DefectAmbient) F < a :=
  eventually_lt_of_limsup_lt
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hm hF).trans_lt ha)


private theorem d231_finite_open_eventual_lower {m : ℕ → FiniteMeasure DefectAmbient}
    {L : FiniteMeasure DefectAmbient} {G : Set DefectAmbient} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hG : IsOpen G)
    (ha : a < (L : Measure DefectAmbient) G) :
    ∀ᶠ n in atTop, a < (m n : Measure DefectAmbient) G := by
  have haFin : a ≠ (⊤ : ℝ≥0∞) :=
    (ha.trans (measure_lt_top (L : Measure DefectAmbient) G)).ne
  have hGap : a.toReal < ((L : Measure DefectAmbient) G).toReal :=
    (ENNReal.toReal_lt_toReal haFin (measure_lt_top (L : Measure DefectAmbient) G).ne).2 ha
  let d := (((L : Measure DefectAmbient) G).toReal - a.toReal) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  have hTotal : Tendsto (fun n => ((m n : Measure DefectAmbient) Set.univ).toReal)
      atTop (𝓝 (((L : Measure DefectAmbient) Set.univ).toReal)) := by
    have h := (NNReal.continuous_coe.tendsto L.mass).comp hm.mass
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, Function.comp_def] using h
  have hComp : (L : Measure DefectAmbient) Gᶜ <
      ENNReal.ofReal (((L : Measure DefectAmbient) Gᶜ).toReal + d) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (L : Measure DefectAmbient) _).ne).2
      (lt_add_of_pos_right _ hd)
  have hAdd (M : FiniteMeasure DefectAmbient) :
      ((M : Measure DefectAmbient) G).toReal + ((M : Measure DefectAmbient) Gᶜ).toReal =
        ((M : Measure DefectAmbient) Set.univ).toReal := by
    rw [← ENNReal.toReal_add (measure_lt_top (M : Measure DefectAmbient) G).ne
      (measure_lt_top (M : Measure DefectAmbient) Gᶜ).ne,
      measure_add_measure_compl hG.measurableSet]
  filter_upwards [hTotal.eventually_const_lt (sub_lt_self _ hd),
    d231_closed_eventual_upper hm hG.isClosed_compl hComp] with n hTotalN hCompN
  have hCompN' : ((m n : Measure DefectAmbient) Gᶜ).toReal <
      ((L : Measure DefectAmbient) Gᶜ).toReal + d :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (m n : Measure DefectAmbient) _).ne).1 hCompN
  apply (ENNReal.toReal_lt_toReal haFin (measure_lt_top (m n : Measure DefectAmbient) G).ne).1
  dsimp [d] at hTotalN hCompN'
  linarith [hAdd L, hAdd (m n)]


private theorem d231_measure_defect
    (Cpt : Set DefectAmbient) (hCpt : IsClosed Cpt)
    (limitMeasure νres : Measure DefectAmbient)
    [IsFiniteMeasure limitMeasure] [IsFiniteMeasure νres]
    (stage : ℕ → FiniteMeasure DefectAmbient)
    (hWeak : Tendsto stage atTop (𝓝 (⟨limitMeasure, inferInstance⟩ : FiniteMeasure DefectAmbient)))
    (hNull : νres Cptᶜ = 0)
    (hSetLim : ∀ B, MeasurableSet B →
      Tendsto (fun n => (stage n : Measure DefectAmbient) (B ∩ Cpt)) atTop (𝓝 (νres B))) :
    let δν := limitMeasure - νres
    νres ≤ limitMeasure.restrict Cpt ∧
    νres.restrict (interior Cpt) = limitMeasure.restrict (interior Cpt) ∧
    (limitMeasure (frontier Cpt) = 0 → νres = limitMeasure.restrict Cpt) ∧
    IsFiniteMeasure δν ∧ δν (interior Cpt) = 0 ∧
    limitMeasure = νres + δν ∧
    δν Set.univ = limitMeasure Set.univ - νres Set.univ ∧
    (∀ B : Set DefectAmbient, MeasurableSet B →
      δν (B ∩ Cptᶜ) = limitMeasure (B ∩ Cptᶜ)) ∧
    ∀ (w : DefectAmbient → ℝ) (M₀ : ℝ), Measurable w → 0 ≤ M₀ →
        (∀ x, ‖w x‖ ≤ M₀) →
      Integrable w limitMeasure ∧ Integrable w νres ∧ Integrable w δν ∧
      (∫ x, w x ∂limitMeasure) = (∫ x, w x ∂νres) + (∫ x, w x ∂δν) := by
  dsimp only
  let L : FiniteMeasure DefectAmbient := ⟨limitMeasure, inferInstance⟩
  have hWeak' : Tendsto stage atTop (𝓝 L) := hWeak
  have hClosed (F : Set DefectAmbient) (hF : IsClosed F) :
      νres F ≤ limitMeasure (F ∩ Cpt) := by
    have h := FiniteMeasure.limsup_measure_closed_le_of_tendsto hWeak' (hF.inter hCpt)
    rw [(hSetLim F hF.measurableSet).limsup_eq] at h
    exact h
  have hLe : νres ≤ limitMeasure.restrict Cpt := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [hB.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top νres B)]
    rw [Measure.restrict_apply hB]
    exact iSup_le fun F => iSup_le fun hFB => iSup_le fun hF =>
      (hClosed F hF).trans (measure_mono (Set.inter_subset_inter hFB Subset.rfl))
  have hL : νres ≤ limitMeasure := hLe.trans Measure.restrict_le_self
  have hOpen (G : Set DefectAmbient) (hG : IsOpen G) (hGsub : G ⊆ interior Cpt) :
      limitMeasure G ≤ νres G := by
    have hCut : G ∩ Cpt = G := Set.inter_eq_left.mpr (hGsub.trans interior_subset)
    have hgLim : Tendsto (fun n => (stage n : Measure DefectAmbient) G)
        atTop (𝓝 (νres G)) := by
      simpa only [hCut] using hSetLim G hG.measurableSet
    by_contra! hContra
    obtain ⟨a, ha, hb⟩ := exists_between hContra
    have ha' : a < (L : Measure DefectAmbient) G := hb
    have hbad : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [d231_finite_open_eventual_lower hWeak' hG ha',
        hgLim.eventually_lt_const ha] with n hn hn'
      exact (not_lt_of_ge hn'.le) hn
    obtain ⟨_, hFalse⟩ := hbad.exists
    exact hFalse
  have hCutKnown : νres (interior Cpt) = limitMeasure (interior Cpt) :=
    le_antisymm ((hLe (interior Cpt)).trans_eq (Measure.restrict_eq_self limitMeasure interior_subset))
      (hOpen (interior Cpt) isOpen_interior Subset.rfl)
  have hInterior : νres.restrict (interior Cpt) = limitMeasure.restrict (interior Cpt) := by
    apply Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono_measure hL _)
    simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using hCutKnown
  have hFull (hBoundary : limitMeasure (frontier Cpt) = 0) :
      νres = limitMeasure.restrict Cpt := by
    have hLimitMass : limitMeasure (interior Cpt) = limitMeasure Cpt := by
      rw [← self_sdiff_frontier Cpt]
      exact measure_sdiff_null' (measure_inter_null_of_null_right Cpt hBoundary)
    have hResidualMass : νres Set.univ = νres Cpt := by
      simpa only [hNull, add_zero] using
        (measure_add_measure_compl (μ := νres) hCpt.measurableSet).symm
    apply Measure.eq_of_le_of_measure_univ_eq hLe
    rw [hResidualMass, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact le_antisymm ((hLe Cpt).trans_eq (Measure.restrict_eq_self limitMeasure Subset.rfl))
      (hLimitMass.symm.le.trans (hCutKnown.symm.le.trans (measure_mono interior_subset)))
  let delta := limitMeasure - νres
  letI : IsFiniteMeasure delta := isFiniteMeasure_of_le limitMeasure Measure.sub_le
  have hInteriorZero : delta (interior Cpt) = 0 := by
    change (limitMeasure - νres) (interior Cpt) = 0
    rw [Measure.sub_apply isOpen_interior.measurableSet hL, hCutKnown, tsub_self]
  have hTotal : limitMeasure = νres + delta := by
    change limitMeasure = νres + (limitMeasure - νres)
    rw [add_comm, Measure.sub_add_cancel_of_le hL]
  have hUniv : delta Set.univ = limitMeasure Set.univ - νres Set.univ :=
    Measure.sub_apply MeasurableSet.univ hL
  have hExternal (B : Set DefectAmbient) (hB : MeasurableSet B) :
      delta (B ∩ Cptᶜ) = limitMeasure (B ∩ Cptᶜ) := by
    change (limitMeasure - νres) (B ∩ Cptᶜ) = limitMeasure (B ∩ Cptᶜ)
    rw [Measure.sub_apply (hB.inter hCpt.measurableSet.compl) hL,
      measure_inter_null_of_null_right B hNull, tsub_zero]
  refine ⟨hLe, hInterior, hFull, inferInstance, hInteriorZero, hTotal, hUniv, hExternal, ?_⟩
  intro w M₀ hW _ hBound
  have hLimInt : Integrable w limitMeasure :=
    Integrable.of_bound hW.aestronglyMeasurable M₀ (Eventually.of_forall hBound)
  have hResInt : Integrable w νres :=
    Integrable.of_bound hW.aestronglyMeasurable M₀ (Eventually.of_forall hBound)
  have hDefInt : Integrable w delta :=
    Integrable.of_bound hW.aestronglyMeasurable M₀ (Eventually.of_forall hBound)
  refine ⟨hLimInt, hResInt, hDefInt, ?_⟩
  exact (congrArg (fun μ : Measure DefectAmbient => ∫ x, w x ∂μ) hTotal).trans
    (integral_add_measure hResInt hDefInt)


theorem the_same_buffered_separator_residual_has_its_actual_weak_measure_defect :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    ∃ (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (tr : KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec : ℝ),
      KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.actualTraceGraph X tr ∧ IsClosed (X : Set (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U Cpt : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (x₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (g₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
      (A : ℕ → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) (J : ℕ → Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
      (e : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ℕ → ℝ) (Kwin : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (old : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (oldRadius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (limitMeasure : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (stageMeasure : ℕ → Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (εGeom : ℝ),
      let D := fun k (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => x₀ + KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck ν k (x - x₀)
      let d₀ := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.positiveProjectedPair (g₀ x) (KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let base := fun n (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => Y n + s n • x
      let baseEnergy := fun n x => (s n)^4 * e (ι n) (base n x)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerRotationEntry ν k i p * g₀ x p q * KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerRotationEntry ν k j q) →
      (∀ n, KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict U)] fun x =>
        ∑ j : Fin 4, KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerRotationEntry ν k j i •
          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ∧
        e n =ᵐ[((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict U)] fun x =>
          KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy.protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      IsCompact Cpt →
      KnotHolonomy.ProofExecution20261113.OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts.BufferedOriginalResidualCover
        Cpt Kwin old oldRadius limitMeasure stageMeasure (fun n => observed (ι n))
          Y s α εGeom →
      ∃ (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (radius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (parent : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
        (Nbuffer N : ℕ) (τ : ℕ → ℕ) (cells : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (cellMass : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ≥0∞),
      let l := fun n c => s n * radius c
      let ψ := fun n c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => base n c + l n c • x
      let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
      let tail := fun n : ℕ => n + N + Nbuffer
      let chart := fun c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c + radius c • x
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
      (∀ c ∈ centers, c ∈ Cpt ∧ parent c ∈ old ∧ 0 < radius c ∧
        radius c < εGeom ∧ radius c ≤ 1 / 8 ∧
        Metric.closedBall c (radius c) ⊆ Metric.ball (parent c) (oldRadius (parent c)) ∧
        Metric.closedBall c (radius c) ⊆ interior Kwin ∧
        limitMeasure (Metric.closedBall c (radius c)) < ENNReal.ofReal α) ∧
      (∀ n, stageMeasure (tail n) Cpt ≤ (centers.card : ℝ≥0∞) * ENNReal.ofReal α) ∧
      (∀ n c, c ∈ centers → ∀ B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, MeasurableSet B → B ⊆ Metric.closedBall 0 1 →
        stageMeasure (tail n) (chart c '' B) = observed (ι (tail n)) (ψ (tail n) c '' B)) ∧
      StrictMono tail ∧ StrictMono τ ∧ (StrictMono ι → StrictMono (ι ∘ tail ∘ τ)) ∧
      (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
      (∀ n c, c ∈ centers →
        observed (ι (tail n)) (Metric.closedBall (base (tail n) c) (l (tail n) c)) < ENNReal.ofReal α) ∧
      (∀ c ∈ centers, MeasurableSet (cells c) ∧ cells c ⊆ Cpt ∩ Metric.ball c (radius c / 8)) ∧
      (∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → Disjoint (cells c) (cells d)) ∧
      (⋃ c ∈ centers, cells c) = Cpt ∧
      Tendsto (fun n => stageMeasure (tail (τ n)) Cpt) atTop (𝓝 (∑ c ∈ centers, cellMass c)) ∧
      (∑ c ∈ centers, cellMass c) ≤ (centers.card : ℝ≥0∞) * ENNReal.ofReal α ∧
      ∃ (νres : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (err : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℕ → ℝ),
      (∀ (hLim : IsFiniteMeasure limitMeasure) (hStage : ∀ n, IsFiniteMeasure (stageMeasure n)),
        let weakTopology : TopologicalSpace (FiniteMeasure (EuclideanSpace ℝ (Fin 4))) :=
          MeasureTheory.FiniteMeasure.instTopologicalSpace (Ω := EuclideanSpace ℝ (Fin 4))
        @Filter.Tendsto ℕ (FiniteMeasure (EuclideanSpace ℝ (Fin 4)))
          (fun n => ⟨stageMeasure n, hStage n⟩) atTop
          (@nhds (FiniteMeasure (EuclideanSpace ℝ (Fin 4))) weakTopology ⟨limitMeasure, hLim⟩) →
        let δν := limitMeasure - νres
        νres ≤ limitMeasure.restrict Cpt ∧
        νres.restrict (interior Cpt) = limitMeasure.restrict (interior Cpt) ∧
        (limitMeasure (frontier Cpt) = 0 → νres = limitMeasure.restrict Cpt) ∧
        IsFiniteMeasure δν ∧ δν (interior Cpt) = 0 ∧
        limitMeasure = νres + δν ∧
        δν Set.univ = limitMeasure Set.univ - νres Set.univ ∧
        (∀ B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, MeasurableSet B →
          δν (B ∩ Cptᶜ) = limitMeasure (B ∩ Cptᶜ)) ∧
        ∀ (w : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (M₀ : ℝ), Measurable w → 0 ≤ M₀ → (∀ x, ‖w x‖ ≤ M₀) →
          Integrable w limitMeasure ∧ Integrable w νres ∧ Integrable w δν ∧
          (∫ x, w x ∂limitMeasure) = (∫ x, w x ∂νres) + (∫ x, w x ∂δν)) ∧
      IsFiniteMeasure νres ∧ νres Cptᶜ = 0 ∧
      νres Cpt = ∑ c ∈ centers, cellMass c ∧
      (∀ c ∈ centers, νres (cells c) = cellMass c) ∧
      (∀ c ∈ centers, ∀ n, 0 ≤ err c n) ∧
      (∀ c ∈ centers, Tendsto (err c) atTop (𝓝 0)) ∧
      (∀ n B, MeasurableSet B →
        ‖(stageMeasure (tail (τ n)) (B ∩ Cpt)).toReal - (νres B).toReal‖ ≤ ∑ c ∈ centers, err c n) ∧
      (∀ B, MeasurableSet B →
        Tendsto (fun n => stageMeasure (tail (τ n)) (B ∩ Cpt)) atTop (𝓝 (νres B))) ∧
      (∀ (w : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (M₀ : ℝ), Measurable w → 0 ≤ M₀ → (∀ x, ‖w x‖ ≤ M₀) →
        ∀ n, ‖(∫ x in Cpt, w x ∂(stageMeasure (tail (τ n)))) - (∫ x, w x ∂νres)‖ ≤
          M₀ * ∑ c ∈ centers, err c n) ∧
      ∀ c ∈ centers,
        ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
          (d : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (normal : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere → Fin 4 → ℝ)
          (Γ : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (F : ℕ → KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots.Curvature 2) (aGauge : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (v : ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
          (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ),
          let Fg := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
          let f := fun n x => KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy.protectedCurvatureDensity (d n x) (q n) x (Fg n x)
          let fixed := ∀ n (k : ℤ), KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck ν k (base (n + Nbuffer) c - x₀) = base (n + Nbuffer) c - x₀
          (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
          (∀ n k x, ψ (tail n) c (KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck localOrder k x) =
            x₀ + KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck localOrder k (ψ (tail n) c x - x₀)) ∧
          (∀ n, 0 < l (tail n) c ∧ l (tail n) c ≤ 1 ∧ ψ (tail n) c '' KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.ClosedBall ⊆ U) ∧
          (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
          (∀ n x, x ∈ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) c x) ∧
            q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
          (∀ n, KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows.physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
          (∀ n, Measurable (gm n)) ∧
          (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
          (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
          (∀ n x j i k, x ∈ Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (3 / 16) →
            Γ n x j i k = OriginalMovedRescalingCombinesItsActualMetricAndForcing.nativeChristoffel (q n) x j i k) ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (3 / 16),
            ‖gm n x - 1‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (3 / 16),
            ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (3 / 16),
            ∀ i j k, ‖Γ n x j i k‖ ≤ ε') ∧
          (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x =>
            l (tail n) c • A (ι (tail n)) i (ψ (tail n) c x)) ∧
          (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x =>
            (l (tail n) c)^2 • J (ι (tail n)) j i (ψ (tail n) c x)) ∧
          (∀ n i j, (fun x => F n i j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x =>
            (l (tail n) c)^2 • F₀ (ι (tail n)) (ψ (tail n) c x) i j) ∧
          (∀ n, KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
            ((fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (v n).1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (aGauge n x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2))) ∧
          (∀ n (k : ℤ), (fun x => aGauge n (KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck localOrder k x)) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ]
            fun x => KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerLift localOrder ell k * aGauge n x * (KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerLift localOrder ell k)⁻¹) ∧
          (∀ n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i, (v n).2.1 i x =
            (aGauge n x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((Ain n i).val.1 x) -
              KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((a n i).val.1 x) * (aGauge n x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
          (∀ n, ‖a₄ n‖ ≤ δ ∧ KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.traceNormal tr (normal n) (a n) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
            KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
            KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16.SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
          (∀ n i, (fun x => a₄ n i x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (a n i).val.1 x) ∧
          (∀ n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j, Fg n x i j = KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (aGauge n x) (F n i j x)) ∧
          (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
            ⊤ (KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball (d n)) ∧
            eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
              ⊤ (KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
          (∀ n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball (d n), ∀ p,
            let ξ := (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p
            ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
              KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.positiveProjectedPair (q n x) (KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.nativePairRead (fun i j => F n i j x)) p = ξ) ∧
          (∀ n, f n =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] eChart (tail n) c) ∧
          (∀ n, Integrable (eChart (tail n) c) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ∧
            (∫ x in KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball, eChart (tail n) c x) < ε^2) ∧
          (∀ n, (∫ x in Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8), f n x) =
            (∫ x in Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8), eChart (tail n) c x)) ∧
          (∀ n (B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), MeasurableSet B →
            (∫ x in B, eChart (tail n) c x) =
              (∫ x in ψ (tail n) c '' B, e (ι (tail n)) x)) ∧
          let Kchart := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (5 / 32)
          let Ochart := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (9 / 64)
          let Pstar := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8)
          let μK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Kchart
          let μP : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Pstar
          ∃ (χ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ochart ∧
            (∀ x ∈ Pstar, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) ∧
          ∃ (v : ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
            (L : Fin m → Fin 4 → (Kchart →ᵇ ℝ)) (Djet : Fin m → Fin 4 → Fin 4 → Lp ℝ 2 μK),
          let uLim := fun (c : Fin m) (i : Fin 4) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
            @dite ℝ (x ∈ Kchart) (Classical.propDecidable (x ∈ Kchart))
              (fun hx => L c i ⟨x, hx⟩) (fun _ => 0)
          let aLim := fun i x => KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection.recoverNativeColorValue basisColor (fun c => uLim c i) x
          let jLim := fun j i x => KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection.recoverNativeColorValue basisColor (fun c x => Djet c j i x) x
          let FLim := fun x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
          (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
            v n c i ⟨x, hx⟩ = KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets.colorRead basisColor c ((a (τ n) i).val.1 x)) ∧
          (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (L c i))) ∧
          (∀ c j i, MemLp (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => Djet c j i x) 6 μK) ∧
          KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.OriginalNativeAffineWeakRows Kchart Ochart aLim jLim ∧
          (∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict Ochart), (∑ i : Fin 4, jLim i i x) = 0) ∧
          (∀ᵐ x ∂μK, ∀ p, KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.nativePairRead (FLim x) p +
            KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
          (∀ n i j, MemLp (fun x => Fg (τ n) x i j) 2 μP) ∧
          (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
          (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (τ n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
          Tendsto (fun n => ∫ x, ‖f (τ n) x - KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
          Tendsto (fun n => ∫ x, ‖eChart (tail (τ n)) c x - KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
          (∀ B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, MeasurableSet B → B ⊆ Pstar →
            Tendsto (fun n => stageMeasure (tail (τ n)) (chart c '' B)) atTop
              (𝓝 (ENNReal.ofReal (∫ x in B, KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x))))) ∧
          cellMass c = ENNReal.ofReal
            (∫ x in chart c ⁻¹' cells c, KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x)) ∧
          (err c = fun n => ∫ x, ‖eChart (tail (τ n)) c x - KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x)‖ ∂μP) ∧
          (∀ B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, MeasurableSet B → B ⊆ cells c →
            νres B = ENNReal.ofReal (∫ x in chart c ⁻¹' B, KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x))) := by

  classical
  intro m basisColor
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hNative⟩ :=
    OriginalBufferedSeparatorRealizesItsSameResidualMeasure.the_same_buffered_separator_realizes_its_residual_measure m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s Kwin old oldRadius
    limitMeasure stageMeasure εGeom D d₀ F₀ ξ₀ observed base baseEnergy
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
    hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hCompact hBuffer
  obtain ⟨centers, radius, parent, Nbuffer, N, τ, cells, cellMass,
    hCover, hCenters, hStageMass, hSame, hTail, hτ, hk, hIntegral, hPhysicalMass, hCells,
    hDisjoint, hUnion, hSumLim, hSumBound, νres, err, hf, hNull, hTotal, hCellMass, hErrNonneg,
    hErrTendsto, hSetBound, hSetLim, hTest, hLocal⟩ :=
    @hNative ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s Kwin old oldRadius limitMeasure
      stageMeasure εGeom hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
      hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hCompact hBuffer
  refine ⟨centers, radius, parent, Nbuffer, N, τ, cells, cellMass,
    hCover, hCenters, hStageMass, hSame, hTail, hτ, hk, hIntegral, hPhysicalMass, hCells,
    hDisjoint, hUnion, hSumLim, hSumBound, νres, err, ?_, hf, hNull, hTotal, hCellMass, hErrNonneg,
    hErrTendsto, hSetBound, hSetLim, hTest, hLocal⟩
  intro hLim hStage weakTopology hWeakActual defect
  letI : IsFiniteMeasure limitMeasure := hLim
  letI : IsFiniteMeasure νres := hf
  let tail := fun n : ℕ => n + N + Nbuffer
  let fm : ℕ → FiniteMeasure DefectAmbient := fun n => ⟨stageMeasure n, hStage n⟩
  let L : FiniteMeasure DefectAmbient := ⟨limitMeasure, hLim⟩
  have hNativeWeak : Tendsto fm atTop (𝓝 L) := hWeakActual
  have hMono : StrictMono (tail ∘ τ) := hTail.comp hτ
  have hSubseq : Tendsto (fm ∘ tail ∘ τ) atTop (𝓝 L) :=
    hNativeWeak.comp hMono.tendsto_atTop
  exact d231_measure_defect Cpt hCompact.isClosed limitMeasure νres (fm ∘ tail ∘ τ)
    hSubseq hNull hSetLim

#print axioms the_same_buffered_separator_residual_has_its_actual_weak_measure_defect

end KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

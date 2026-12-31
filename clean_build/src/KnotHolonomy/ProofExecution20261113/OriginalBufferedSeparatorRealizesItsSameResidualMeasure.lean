import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRetainsItsNativeLimitAndResidualMass

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRealizesItsSameResidualMeasure

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate
  (E4 V MetricField Ball ClosedBall Sphere μ σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace metricDelta traceNormal)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead curvatureRow)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
  (integerDeck integerLift integerRotationEntry)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (positiveProjectedPair nativePairRead)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)


open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalBufferedSeparatorRetainsItsNativeLimitAndResidualMass
  (the_same_buffered_separator_retains_its_native_limit_and_residual_mass)

private def d200_affine (c : E4) (r : ℝ) (hr : 0 < r) : E4 ≃ₜ E4 where
  toFun x := c + r • x
  invFun y := r⁻¹ • (y - c)
  left_inv := by
    intro x
    change r⁻¹ • (c + r • x - c) = x
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv := by
    intro y
    change c + r • (r⁻¹ • (y - c)) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  continuous_toFun := by
    change Continuous (fun x : E4 => c + r • x)
    fun_prop
  continuous_invFun := by
    change Continuous (fun y : E4 => r⁻¹ • (y - c))
    fun_prop

private theorem d200_affine_embedding (c : E4) (r : ℝ) (hr : 0 < r) :
    MeasurableEmbedding (fun x : E4 => c + r • x) :=
  (d200_affine c r hr).measurableEmbedding

private theorem d200_cell_pullback (c : E4) (r : ℝ) (hr : 0 < r)
    (cell : Set E4) (hMeas : MeasurableSet cell) (hCell : cell ⊆ Metric.ball c (r / 8)) :
    let T := fun x : E4 => c + r • x
    let B := T ⁻¹' cell
    MeasurableSet B ∧ B ⊆ Metric.closedBall (0 : E4) (1 / 8) ∧ T '' B = cell := by
  intro T B
  have hT : Continuous T := by dsimp [T]; fun_prop
  refine ⟨hMeas.preimage hT.measurable, ?_, ?_⟩
  · intro x hx
    change dist x 0 ≤ 1 / 8
    have hd : dist (T x) c = r * dist x 0 := by
      dsimp [T]
      rw [dist_eq_norm, dist_eq_norm, sub_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
    have hLt : dist (T x) c < r / 8 := hCell hx
    rw [hd] at hLt
    apply le_of_lt
    apply (mul_lt_mul_iff_right₀ hr).mp
    calc
      _ < r / 8 := hLt
      _ = _ := by ring
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      let x : E4 := r⁻¹ • (y - c)
      have hx : T x = y := by
        dsimp [T, x]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
      refine ⟨x, ?_, hx⟩
      change T x ∈ cell
      simpa only [hx] using hy

private theorem d200_coordinate_square_integrable {ν : Measure E4}
    (F : E4 → Fin 4 → Fin 4 → V) (hF : ∀ i j, MemLp (fun x => F x i j) 2 ν) :
    Integrable (fun x => coordinateTwoSquare (F x)) ν := by
  exact (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    (hF i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (1 / 2 : ℝ)

private theorem d200_square_nonneg (H : Fin 4 → Fin 4 → V) : 0 ≤ coordinateTwoSquare H := by
  unfold coordinateTwoSquare
  positivity

private theorem d200_density_apply {μ : Measure E4} {g : E4 → ℝ} {B : Set E4}
    (hg : Integrable g μ) (hgn : ∀ x, 0 ≤ g x) (hB : MeasurableSet B) :
    (μ.withDensity (fun x => ENNReal.ofReal (g x))) B = ENNReal.ofReal (∫ x in B, g x ∂μ) := by
  rw [withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn (Eventually.of_forall hgn)]

private def d200_push (T : E4 → E4) (cell : Set E4) (g : E4 → ℝ) : Measure E4 :=
  Measure.map T ((volume.restrict (T ⁻¹' cell)).withDensity (fun x => ENNReal.ofReal (g x)))

private theorem d200_push_apply {T : E4 → E4} {cell B : Set E4} {g : E4 → ℝ}
    (hT : MeasurableEmbedding T) (hg : IntegrableOn g (T ⁻¹' cell) volume)
    (hgn : ∀ x, 0 ≤ g x) (hB : MeasurableSet B) :
    d200_push T cell g B = ENNReal.ofReal (∫ x in T ⁻¹' (B ∩ cell), g x) := by
  rw [d200_push, Measure.map_apply hT.measurable hB, d200_density_apply hg hgn (hB.preimage hT.measurable)]
  rw [Measure.restrict_restrict (hB.preimage hT.measurable)] <;> rfl

private theorem d200_push_finite {T : E4 → E4} {cell : Set E4} {g : E4 → ℝ}
    (hT : MeasurableEmbedding T) (hg : IntegrableOn g (T ⁻¹' cell) volume)
    (hgn : ∀ x, 0 ≤ g x) : IsFiniteMeasure (d200_push T cell g) :=
  ⟨by rw [d200_push_apply hT hg hgn MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

private theorem d200_push_integral {T : E4 → E4} {cell : Set E4} {g : E4 → ℝ}
    (hT : MeasurableEmbedding T) (hg : IntegrableOn g (T ⁻¹' cell) volume)
    (hgn : ∀ x, 0 ≤ g x) (w : E4 → ℝ) :
    (∫ x, w x ∂(d200_push T cell g)) = ∫ x in T ⁻¹' cell, w (T x) * g x := by
  rw [d200_push, hT.integral_map]
  have hf : ∀ᵐ x ∂((volume : Measure E4).restrict (T ⁻¹' cell)), ENNReal.ofReal (g x) < (⊤ : ℝ≥0∞) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hm : AEMeasurable (fun x => ENNReal.ofReal (g x)) ((volume : Measure E4).restrict (T ⁻¹' cell)) :=
    (show Integrable g ((volume : Measure E4).restrict (T ⁻¹' cell)) from hg).aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm hf]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (g x)).toReal • w (T x) = w (T x) * g x
    rw [ENNReal.toReal_ofReal (hgn x), smul_eq_mul, mul_comm]

private theorem d200_test_bound {T : E4 → E4} {cell P : Set E4} {g l : E4 → ℝ}
    (hT : MeasurableEmbedding T) (hCP : T ⁻¹' cell ⊆ P)
    (hg : IntegrableOn g P volume) (hl : IntegrableOn l P volume)
    (hgn : ∀ x, 0 ≤ g x) (hln : ∀ x, 0 ≤ l x)
    (w : E4 → ℝ) (M : ℝ) (hw : Measurable w) (hM : 0 ≤ M) (hwB : ∀ x, ‖w x‖ ≤ M) :
    ‖(∫ x, w x ∂(d200_push T cell g)) - (∫ x, w x ∂(d200_push T cell l))‖ ≤
      M * ∫ x in P, ‖g x - l x‖ := by
  let S := T ⁻¹' cell
  have hw' : AEStronglyMeasurable (fun x => w (T x)) ((volume : Measure E4).restrict S) :=
    (hw.comp hT.measurable).aestronglyMeasurable
  have hwB' : ∀ᵐ x ∂((volume : Measure E4).restrict S), ‖w (T x)‖ ≤ M :=
    Eventually.of_forall fun x => hwB (T x)
  have hgS := hg.mono_set hCP
  have hlS := hl.mono_set hCP
  have hgW : IntegrableOn (fun x => w (T x) * g x) S volume := hgS.bdd_mul hw' hwB'
  have hlW : IntegrableOn (fun x => w (T x) * l x) S volume := hlS.bdd_mul hw' hwB'
  rw [d200_push_integral hT hgS hgn w, d200_push_integral hT hlS hln w, ← integral_sub hgW hlW]
  have hDiff : IntegrableOn (fun x => ‖g x - l x‖) P volume := (hg.sub hl).norm
  have hNorm (x : E4) : ‖w (T x) * g x - w (T x) * l x‖ ≤ M * ‖g x - l x‖ := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hwB (T x)) (norm_nonneg _)
  calc
    _ ≤ ∫ x in S, ‖w (T x) * g x - w (T x) * l x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in S, M * ‖g x - l x‖ :=
      integral_mono (hgW.sub hlW).norm ((hDiff.mono_set hCP).const_mul M) hNorm
    _ = M * (∫ x in S, ‖g x - l x‖) := integral_const_mul M _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono_measure (Measure.restrict_mono hCP le_rfl)
        (Eventually.of_forall fun _ => norm_nonneg _) hDiff) hM

private theorem d200_sum_bound {ι : Type*} (s : Finset ι) (f g b : ι → ℝ)
    (h : ∀ i ∈ s, ‖f i - g i‖ ≤ b i) :
    ‖(∑ i ∈ s, f i) - (∑ i ∈ s, g i)‖ ≤ ∑ i ∈ s, b i := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

private theorem d200_decompose {C : Set E4} (s : Finset E4) (cells : E4 → Set E4)
    (hMeas : ∀ c ∈ s, MeasurableSet (cells c)) (hDisj : Set.PairwiseDisjoint (s : Set E4) cells)
    (hUnion : (⋃ c ∈ s, cells c) = C) (μ : Measure E4) :
    μ.restrict C = ∑ c ∈ s, μ.restrict (cells c) := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.finsetSum_apply]
  have hBC : (⋃ c ∈ s, B ∩ cells c) = B ∩ C := by
    rw [← hUnion]
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨c, hc, hxB, hxC⟩
      exact ⟨hxB, ⟨c, hc, hxC⟩⟩
    · rintro ⟨hxB, c, hc, hxC⟩
      exact ⟨c, hc, hxB, hxC⟩
  rw [← hBC]
  have hPair : Set.PairwiseDisjoint (s : Set E4) (fun c => B ∩ cells c) := by
    intro c hc d hd hcd
    exact (hDisj hc hd hcd).mono Set.inter_subset_right Set.inter_subset_right
  rw [measure_biUnion_finset hPair (fun c hc => hB.inter (hMeas c hc))]
  exact Finset.sum_congr rfl fun c _ => (Measure.restrict_apply hB).symm

private theorem d200_assemble (centers : Finset E4) (cells : E4 → Set E4)
    (Cpt P : Set E4) (hCpt : MeasurableSet Cpt)
    (chart : E4 → E4 → E4) (ρ : E4 → E4 → ℝ)
    (stage : ℕ → Measure E4) (ef : E4 → ℕ → E4 → ℝ) (mass : E4 → ℝ≥0∞)
    (hCells : ∀ c ∈ centers, MeasurableSet (cells c) ∧ cells c ⊆ Cpt)
    (hPair : Set.PairwiseDisjoint (centers : Set E4) cells)
    (hUnion : (⋃ c ∈ centers, cells c) = Cpt)
    (hChart : ∀ c ∈ centers, MeasurableEmbedding (chart c))
    (hSub : ∀ c ∈ centers, chart c ⁻¹' cells c ⊆ P)
    (hρ : ∀ c ∈ centers, IntegrableOn (ρ c) P volume ∧ (∀ x, 0 ≤ ρ c x))
    (hef : ∀ c ∈ centers, ∀ n, IntegrableOn (ef c n) P volume ∧ (∀ x, 0 ≤ ef c n x))
    (hEq : ∀ c ∈ centers, ∀ n, (stage n).restrict (cells c) = d200_push (chart c) (cells c) (ef c n))
    (hMass : ∀ c ∈ centers, mass c = ENNReal.ofReal (∫ x in chart c ⁻¹' cells c, ρ c x))
    (hL1 : ∀ c ∈ centers, Tendsto (fun n => ∫ x in P, ‖ef c n x - ρ c x‖) atTop (𝓝 0)) :
    let err := fun c n => ∫ x in P, ‖ef c n x - ρ c x‖
    ∃ νres : Measure E4, IsFiniteMeasure νres ∧ νres Cptᶜ = 0 ∧
      νres Cpt = ∑ c ∈ centers, mass c ∧
      (∀ c ∈ centers, νres (cells c) = mass c) ∧
      (∀ c ∈ centers, ∀ n, 0 ≤ err c n) ∧
      (∀ c ∈ centers, Tendsto (err c) atTop (𝓝 0)) ∧
      (∀ n B, MeasurableSet B →
        ‖(stage n (B ∩ Cpt)).toReal - (νres B).toReal‖ ≤ ∑ c ∈ centers, err c n) ∧
      (∀ B, MeasurableSet B → Tendsto (fun n => stage n (B ∩ Cpt)) atTop (𝓝 (νres B))) ∧
      (∀ (w : E4 → ℝ) (M : ℝ), Measurable w → 0 ≤ M → (∀ x, ‖w x‖ ≤ M) →
        ∀ n, ‖(∫ x in Cpt, w x ∂(stage n)) - (∫ x, w x ∂νres)‖ ≤ M * ∑ c ∈ centers, err c n) ∧
      (∀ c ∈ centers, ∀ B : Set E4, MeasurableSet B → B ⊆ cells c →
        νres B = ENNReal.ofReal (∫ x in chart c ⁻¹' B, ρ c x)) := by
  classical
  intro err
  let cellLimitMeasure := fun c => d200_push (chart c) (cells c) (ρ c)
  let κ := fun n c => (stage n).restrict (cells c)
  let νres := ∑ c ∈ centers, cellLimitMeasure c
  have hCellLimit (c : E4) (hc : c ∈ centers) : IsFiniteMeasure (cellLimitMeasure c) :=
    d200_push_finite (hChart c hc) ((hρ c hc).1.mono_set (hSub c hc)) (hρ c hc).2
  have hκ (n : ℕ) (c : E4) (hc : c ∈ centers) : IsFiniteMeasure (κ n c) := by
    change IsFiniteMeasure ((stage n).restrict (cells c))
    rw [hEq c hc n]
    exact d200_push_finite (hChart c hc) ((hef c hc n).1.mono_set (hSub c hc)) (hef c hc n).2
  have hFat (μ : E4 → Measure E4) (h : ∀ c ∈ centers, IsFiniteMeasure (μ c)) :
      IsFiniteMeasure (∑ c ∈ centers, μ c) := by
    refine ⟨?_⟩
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun c hc => (h c hc).1
  letI : IsFiniteMeasure νres := hFat cellLimitMeasure hCellLimit
  have hDec (n : ℕ) : (stage n).restrict Cpt = ∑ c ∈ centers, κ n c :=
    d200_decompose centers cells (fun c hc => (hCells c hc).1) hPair hUnion (stage n)
  have hPush (c : E4) (hc : c ∈ centers) (B : Set E4) (hB : MeasurableSet B) :
      cellLimitMeasure c B = ENNReal.ofReal (∫ x in chart c ⁻¹' (B ∩ cells c), ρ c x) :=
    d200_push_apply (hChart c hc) ((hρ c hc).1.mono_set (hSub c hc)) (hρ c hc).2 hB
  have hLocal (c : E4) (hc : c ∈ centers) (B : Set E4) (hB : MeasurableSet B)
      (hBc : B ⊆ cells c) :
      νres B = ENNReal.ofReal (∫ x in chart c ⁻¹' B, ρ c x) := by
    change (∑ c ∈ centers, cellLimitMeasure c) B = _
    rw [Measure.finsetSum_apply, Finset.sum_eq_single c]
    · rw [hPush c hc B hB, Set.inter_eq_left.mpr hBc]
    · intro d hd hdc
      have hEmpty : B ∩ cells d = ∅ := Set.disjoint_iff_inter_eq_empty.mp
        ((hPair hc hd (Ne.symm hdc)).mono_left hBc)
      rw [hPush d hd B hB, hEmpty, Set.preimage_empty, setIntegral_empty, ENNReal.ofReal_zero]
    · exact fun hn => False.elim (hn hc)
  have hNull : νres Cptᶜ = 0 := by
    change (∑ c ∈ centers, cellLimitMeasure c) Cptᶜ = 0
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro c hc
    have hEmpty : Cptᶜ ∩ cells c = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hx.1 ((hCells c hc).2 hx.2)
    rw [hPush c hc Cptᶜ hCpt.compl, hEmpty, Set.preimage_empty, setIntegral_empty, ENNReal.ofReal_zero]
  have hWhole : νres Cpt = ∑ c ∈ centers, mass c := by
    change (∑ c ∈ centers, cellLimitMeasure c) Cpt = _
    rw [Measure.finsetSum_apply]
    exact Finset.sum_congr rfl fun c hc => by
      rw [hPush c hc Cpt hCpt, Set.inter_eq_right.mpr (hCells c hc).2, ← hMass c hc]
  have hTest (w : E4 → ℝ) (M : ℝ) (hw : Measurable w) (hM : 0 ≤ M)
      (hwB : ∀ x, ‖w x‖ ≤ M) (n : ℕ) :
      ‖(∫ x in Cpt, w x ∂(stage n)) - (∫ x, w x ∂νres)‖ ≤ M * ∑ c ∈ centers, err c n := by
    have hIC (c : E4) (hc : c ∈ centers) : Integrable w (κ n c) := by
      letI := hκ n c hc
      exact (integrable_const M).mono' hw.aestronglyMeasurable (Eventually.of_forall hwB)
    have hIL (c : E4) (hc : c ∈ centers) : Integrable w (cellLimitMeasure c) := by
      letI := hCellLimit c hc
      exact (integrable_const M).mono' hw.aestronglyMeasurable (Eventually.of_forall hwB)
    change ‖(∫ x, w x ∂((stage n).restrict Cpt)) - (∫ x, w x ∂(∑ c ∈ centers, cellLimitMeasure c))‖ ≤ _
    rw [hDec n, integral_finsetSum_measure hIC, integral_finsetSum_measure hIL, Finset.mul_sum]
    apply d200_sum_bound
    intro c hc
    change ‖(∫ x, w x ∂((stage n).restrict (cells c))) - (∫ x, w x ∂(cellLimitMeasure c))‖ ≤ _
    rw [hEq c hc n]
    exact d200_test_bound (hChart c hc) (hSub c hc) (hef c hc n).1 (hρ c hc).1
      (hef c hc n).2 (hρ c hc).2 w M hw hM hwB
  have hBound (n : ℕ) (B : Set E4) (hB : MeasurableSet B) :
      ‖(stage n (B ∩ Cpt)).toReal - (νres B).toReal‖ ≤ ∑ c ∈ centers, err c n := by
    let w : E4 → ℝ := B.indicator 1
    have hw : Measurable w := measurable_const.indicator hB
    have hwB (x : E4) : ‖w x‖ ≤ 1 := by
      by_cases hx : x ∈ B <;> simp [w, hx]
    have h := hTest w 1 hw zero_le_one hwB n
    simpa only [w, integral_indicator_one hB, MeasureTheory.measureReal_def,
      Measure.restrict_apply hB, one_mul] using h
  have hTendsto (B : Set E4) (hB : MeasurableSet B) :
      Tendsto (fun n => stage n (B ∩ Cpt)) atTop (𝓝 (νres B)) := by
    have hSumLim : Tendsto (fun n => ∑ c ∈ centers, err c n) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum centers hL1
    have hReal : Tendsto (fun n => (stage n (B ∩ Cpt)).toReal) atTop (𝓝 ((νres B).toReal)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSumLim
        (fun _ => norm_nonneg _) (fun n => hBound n B hB)
    have hWrap : Tendsto (fun n => ENNReal.ofReal ((stage n (B ∩ Cpt)).toReal)) atTop
        (𝓝 (ENNReal.ofReal ((νres B).toReal))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hReal
    rw [ENNReal.ofReal_toReal (measure_ne_top νres B)] at hWrap
    apply hWrap.congr' (Eventually.of_forall fun n => ?_)
    haveI : IsFiniteMeasure ((stage n).restrict Cpt) := by
      rw [hDec n]
      exact hFat (κ n) (hκ n)
    have hf : stage n (B ∩ Cpt) ≠ ⊤ := by
      rw [← Measure.restrict_apply hB]
      exact measure_ne_top _ _
    exact ENNReal.ofReal_toReal hf
  exact ⟨νres, inferInstance, hNull, hWhole, fun c hc =>
      (hLocal c hc (cells c) (hCells c hc).1 Subset.rfl).trans (hMass c hc).symm,
    fun c hc n => integral_nonneg (fun _ => norm_nonneg _), hL1, hBound, hTendsto, hTest, hLocal⟩

theorem the_same_buffered_separator_realizes_its_residual_measure :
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
    the_same_buffered_separator_retains_its_native_limit_and_residual_mass m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s Kwin old oldRadius
    limitMeasure stageMeasure εGeom D d₀ F₀ ξ₀ observed base baseEnergy
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
    hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hCompact hBuffer
  obtain ⟨centers, radius, parent, Nbuffer, N, τ, cells, cellMass, hCover, hCenters, hStageMass,
    hSame, hTail, hτ, hk, hIntegral, hPhysicalMass, hCells, hDisjoint, hUnion,
    hSumLim, hSumBound, hLocal⟩ :=
    @hNative ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s Kwin old oldRadius limitMeasure
      stageMeasure εGeom hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
      hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hCompact hBuffer
  let l := fun n c => s n * radius c
  let ψ := fun n c (x : E4) => base n c + l n c • x
  let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
  let tail := fun n : ℕ => n + N + Nbuffer
  let chart := fun c (x : E4) => c + radius c • x
  let P := Metric.closedBall (0 : E4) (1 / 8)
  let ef := fun c n => eChart (tail (τ n)) c
  let stage := fun n => stageMeasure (tail (τ n))
  have hRadius (c : E4) (hc : c ∈ centers) : 0 < radius c := (hCenters c hc).2.2.1
  have hChart (c : E4) (hc : c ∈ centers) : MeasurableEmbedding (chart c) :=
    d200_affine_embedding c (radius c) (hRadius c hc)
  have hSub (c : E4) (hc : c ∈ centers) : chart c ⁻¹' cells c ⊆ P :=
    (d200_cell_pullback c (radius c) (hRadius c hc) (cells c)
      (hCells c hc).1 ((hCells c hc).2.trans Set.inter_subset_right)).2.1
  let Keep (c : E4) (ρ : E4 → ℝ) : Prop :=
        ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
          (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
          (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
          (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
          let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
          let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
          let fixed := ∀ n (k : ℤ), integerDeck ν k (base (n + Nbuffer) c - x₀) = base (n + Nbuffer) c - x₀
          (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
          (∀ n k x, ψ (tail n) c (integerDeck localOrder k x) =
            x₀ + integerDeck localOrder k (ψ (tail n) c x - x₀)) ∧
          (∀ n, 0 < l (tail n) c ∧ l (tail n) c ≤ 1 ∧ ψ (tail n) c '' ClosedBall ⊆ U) ∧
          (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
          (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) c x) ∧
            q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
          (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
          (∀ n, Measurable (gm n)) ∧
          (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
          (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
          (∀ n x j i k, x ∈ Metric.closedBall (0 : E4) (3 / 16) →
            Γ n x j i k = OriginalMovedRescalingCombinesItsActualMetricAndForcing.nativeChristoffel (q n) x j i k) ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ‖gm n x - 1‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ∀ i j k, ‖Γ n x j i k‖ ≤ ε') ∧
          (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
            l (tail n) c • A (ι (tail n)) i (ψ (tail n) c x)) ∧
          (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
            (l (tail n) c)^2 • J (ι (tail n)) j i (ψ (tail n) c x)) ∧
          (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x =>
            (l (tail n) c)^2 • F₀ (ι (tail n)) (ψ (tail n) c x) i j) ∧
          (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
            ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
          (∀ n (k : ℤ), (fun x => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
            fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
          (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
            (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
              matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
          (∀ n, ‖a₄ n‖ ≤ δ ∧ traceNormal tr (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
            metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
            SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
          (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
          (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
          (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
            ⊤ (physicalVolume Ball (d n)) ∧
            eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
              ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
          (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
            let ξ := (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p
            ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
              positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ) ∧
          (∀ n, f n =ᵐ[μ] eChart (tail n) c) ∧
          (∀ n, Integrable (eChart (tail n) c) (volume : Measure E4) ∧
            (∫ x in Ball, eChart (tail n) c x) < ε^2) ∧
          (∀ n, (∫ x in Metric.closedBall (0 : E4) (1 / 8), f n x) =
            (∫ x in Metric.closedBall (0 : E4) (1 / 8), eChart (tail n) c x)) ∧
          (∀ n (B : Set E4), MeasurableSet B →
            (∫ x in B, eChart (tail n) c x) =
              (∫ x in ψ (tail n) c '' B, e (ι (tail n)) x)) ∧
          let Kchart := Metric.closedBall (0 : E4) (5 / 32)
          let Ochart := Metric.ball (0 : E4) (9 / 64)
          let Pstar := Metric.closedBall (0 : E4) (1 / 8)
          let μK : Measure E4 := volume.restrict Kchart
          let μP : Measure E4 := volume.restrict Pstar
          ∃ (χ : E4 → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ochart ∧
            (∀ x ∈ Pstar, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) ∧
          ∃ (v : ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
            (L : Fin m → Fin 4 → (Kchart →ᵇ ℝ)) (Djet : Fin m → Fin 4 → Fin 4 → Lp ℝ 2 μK),
          let uLim := fun (c : Fin m) (i : Fin 4) (x : E4) =>
            @dite ℝ (x ∈ Kchart) (Classical.propDecidable (x ∈ Kchart))
              (fun hx => L c i ⟨x, hx⟩) (fun _ => 0)
          let aLim := fun i x => recoverNativeColorValue basisColor (fun c => uLim c i) x
          let jLim := fun j i x => recoverNativeColorValue basisColor (fun c x => Djet c j i x) x
          let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
          (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
            v n c i ⟨x, hx⟩ = colorRead basisColor c ((a (τ n) i).val.1 x)) ∧
          (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (L c i))) ∧
          (∀ c j i, MemLp (fun x : E4 => Djet c j i x) 6 μK) ∧
          OriginalNativeAffineWeakRows Kchart Ochart aLim jLim ∧
          (∀ᵐ x ∂((volume : Measure E4).restrict Ochart), (∑ i : Fin 4, jLim i i x) = 0) ∧
          (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
            nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
          (∀ n i j, MemLp (fun x => Fg (τ n) x i j) 2 μP) ∧
          (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
          (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (τ n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
          Tendsto (fun n => ∫ x, ‖f (τ n) x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
          Tendsto (fun n => ∫ x, ‖eChart (tail (τ n)) c x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
          (∀ B : Set E4, MeasurableSet B → B ⊆ Pstar →
            Tendsto (fun n => stageMeasure (tail (τ n)) (chart c '' B)) atTop
              (𝓝 (ENNReal.ofReal (∫ x in B, coordinateTwoSquare (FLim x))))) ∧
          cellMass c = ENNReal.ofReal
            (∫ x in chart c ⁻¹' cells c, coordinateTwoSquare (FLim x)) ∧
           ρ = fun x => coordinateTwoSquare (FLim x)
  have hPick (c : E4) (hc : c ∈ centers) :
      ∃ ρ : E4 → ℝ, Keep c ρ ∧
      (IntegrableOn (ρ) P volume ∧ (∀ x, 0 ≤ ρ x)) ∧
      (∀ n, Integrable (ef c n) (volume : Measure E4)) ∧
      (∀ n B, MeasurableSet B → (∫ x in B, ef c n x) =
        ∫ x in ψ (tail (τ n)) c '' B, e (ι (tail (τ n))) x) ∧
      cellMass c = ENNReal.ofReal (∫ x in chart c ⁻¹' cells c, ρ x) ∧
      Tendsto (fun n => ∫ x in P, ‖ef c n x - ρ x‖) atTop (𝓝 0) := by
    obtain ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
      reps, L, Djet, hRep, hLim, hJet, hWeakRows, hDiv, hASD, hMemStage, hMemLim,
      hStrong, hDensityStrong, hEnergyStrong, hSubMass, hMass⟩ := hLocal c hc
    let Kchart := Metric.closedBall (0 : E4) (5 / 32)
    let uLim := fun (z : Fin m) (i : Fin 4) (x : E4) =>
      @dite ℝ (x ∈ Kchart) (Classical.propDecidable (x ∈ Kchart))
        (fun hx => L z i ⟨x, hx⟩) (fun _ => 0)
    let aLim := fun i x => recoverNativeColorValue basisColor (fun z => uLim z i) x
    let jLim := fun j i x => recoverNativeColorValue basisColor (fun z x => Djet z j i x) x
    let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
    refine ⟨fun x => coordinateTwoSquare (FLim x), ?_, ?_,
      fun n => (hEnergy (τ n)).1, fun n B hB => hBorel (τ n) B hB, hMass, hEnergyStrong⟩
    · exact ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
        hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
        hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
        hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
        hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
        reps, L, Djet, hRep, hLim, hJet, hWeakRows, hDiv, hASD, hMemStage, hMemLim,
        hStrong, hDensityStrong, hEnergyStrong, hSubMass, hMass, rfl⟩
    · exact ⟨d200_coordinate_square_integrable FLim hMemLim,
        fun x => d200_square_nonneg (FLim x)⟩
  choose raw hRaw using hPick
  let ρ (c : E4) := if hc : c ∈ centers then raw c hc else fun _ => 0
  have hρ (c : E4) (hc : c ∈ centers) := hRaw c hc
  have hChosen (c : E4) (hc : c ∈ centers) :
      Keep c (ρ c) ∧
      (IntegrableOn (ρ c) P volume ∧ (∀ x, 0 ≤ ρ c x)) ∧
      (∀ n, Integrable (ef c n) (volume : Measure E4)) ∧
      (∀ n B, MeasurableSet B → (∫ x in B, ef c n x) =
        ∫ x in ψ (tail (τ n)) c '' B, e (ι (tail (τ n))) x) ∧
      cellMass c = ENNReal.ofReal (∫ x in chart c ⁻¹' cells c, ρ c x) ∧
      Tendsto (fun n => ∫ x in P, ‖ef c n x - ρ c x‖) atTop (𝓝 0) := by
    simpa only [ρ, dif_pos hc] using hρ c hc
  have hefNonneg (c : E4) (n : ℕ) (x : E4) : 0 ≤ ef c n x := by
    change 0 ≤ (l (tail (τ n)) c)^4 * e (ι (tail (τ n))) (ψ (tail (τ n)) c x)
    exact mul_nonneg (by positivity) (heNonneg _ _)
  have hEq (c : E4) (hc : c ∈ centers) (n : ℕ) :
      (stage n).restrict (cells c) = d200_push (chart c) (cells c) (ef c n) := by
    ext B hB
    rw [Measure.restrict_apply hB, d200_push_apply (hChart c hc)
      ((hChosen c hc).2.2.1 n).integrableOn (hefNonneg c n) hB]
    let S := chart c ⁻¹' (B ∩ cells c)
    have hS : MeasurableSet S := (hB.inter (hCells c hc).1).preimage (hChart c hc).measurable
    have hSP : S ⊆ P := fun _ hx => hSub c hc hx.2
    have hSunit : S ⊆ Metric.closedBall (0 : E4) 1 :=
      hSP.trans (Metric.closedBall_subset_closedBall (by norm_num))
    have hImage : chart c '' S = B ∩ cells c := by
      exact Set.image_preimage_eq _ (d200_affine c (radius c) (hRadius c hc)).surjective
    have hψ : MeasurableEmbedding (ψ (tail (τ n)) c) :=
      d200_affine_embedding (base (tail (τ n)) c) (l (tail (τ n)) c)
        (mul_pos (hsPos _) (hRadius c hc))
    have hMeasψ : MeasurableSet (ψ (tail (τ n)) c '' S) := hψ.measurableSet_image.mpr hS
    change stage n (B ∩ cells c) = ENNReal.ofReal (∫ x in S, ef c n x)
    calc
      _ = stage n (chart c '' S) := congrArg (stage n) hImage.symm
      _ = observed (ι (tail (τ n))) (ψ (tail (τ n)) c '' S) :=
        hSame (τ n) c hc S hS hSunit
      _ = ENNReal.ofReal (∫ x in ψ (tail (τ n)) c '' S, e (ι (tail (τ n))) x) :=
        d200_density_apply (he _).1 (heNonneg _) hMeasψ
      _ = _ := congrArg ENNReal.ofReal ((hChosen c hc).2.2.2.1 n S hS).symm
  have hPair : Set.PairwiseDisjoint (centers : Set E4) cells := by
    intro c hc d hd hcd
    exact hDisjoint c hc d hd hcd
  obtain ⟨νres, hf, hNull, hTotal, hCellMass, hErrNonneg, hErrTendsto, hSetBound, hSetLim,
    hTest, hLocalMeasure⟩ := d200_assemble centers cells Cpt P hCompact.measurableSet chart ρ
      stage ef cellMass (fun c hc => ⟨(hCells c hc).1, (hCells c hc).2.trans Set.inter_subset_left⟩)
      hPair hUnion hChart hSub (fun c hc => (hChosen c hc).2.1)
      (fun c hc n => ⟨((hChosen c hc).2.2.1 n).integrableOn, hefNonneg c n⟩)
      hEq (fun c hc => (hChosen c hc).2.2.2.2.1) (fun c hc => (hChosen c hc).2.2.2.2.2)
  let err := fun c n => ∫ x in P, ‖ef c n x - ρ c x‖
  refine ⟨centers, radius, parent, Nbuffer, N, τ, cells, cellMass,
    hCover, hCenters, hStageMass, hSame, hTail, hτ, hk, hIntegral, hPhysicalMass, hCells,
    hDisjoint, hUnion, hSumLim, hSumBound, νres, err, hf, hNull, hTotal, hCellMass, hErrNonneg,
    hErrTendsto, hSetBound, hSetLim, hTest, ?_⟩
  intro c hc
  obtain ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
    hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
    hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
    hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
    hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
    reps, L, Djet, hRep, hLim, hJet, hWeakRows, hDiv, hASD, hMemStage, hMemLim,
    hStrong, hDensityStrong, hEnergyStrong, hSubMass, hMass, hρeq⟩ := (hChosen c hc).1
  refine ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
    hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
    hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
    hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
    hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
    reps, L, Djet, hRep, hLim, hJet, hWeakRows, hDiv, hASD, hMemStage, hMemLim,
    hStrong, hDensityStrong, hEnergyStrong, hSubMass, hMass, ?_, ?_⟩
  · exact congrArg (fun v : E4 → ℝ => fun n : ℕ => ∫ x in P, ‖ef c n x - v x‖) hρeq
  · intro B hB hBc
    simpa only [hρeq] using hLocalMeasure c hc B hB hBc

end KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRealizesItsSameResidualMeasure

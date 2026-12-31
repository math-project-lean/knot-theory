import KnotHolonomy.ProofExecution20261113.OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts
import KnotHolonomy.ProofExecution20261113.OriginalSynchronizedSeparatorStagesYieldTheirSameStrongNativeLimits

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRetainsItsNativeLimitAndResidualMass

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

set_option Elab.async false
set_option maxRecDepth 4096

private theorem d198_partition (Cpt : Set E4) (centers : Finset E4)
    (radius : E4 → ℝ) (hCpt : MeasurableSet Cpt)
    (hCover : Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8)) :
    ∃ cells : E4 → Set E4,
      (∀ c ∈ centers, MeasurableSet (cells c) ∧
        cells c ⊆ Cpt ∩ Metric.ball c (radius c / 8)) ∧
      (∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → Disjoint (cells c) (cells d)) ∧
      (⋃ c ∈ centers, cells c) = Cpt := by
  classical
  induction centers using Finset.induction_on generalizing Cpt with
  | empty =>
    refine ⟨fun _ => ∅, by simp, by simp, ?_⟩
    have hEmpty : Cpt = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      simpa using hCover hx
    simp [hEmpty]
  | insert a s ha ih =>
    let balla := Metric.ball a (radius a / 8)
    have hSmall : Cpt \ balla ⊆ ⋃ c ∈ s, Metric.ball c (radius c / 8) := by
      intro x hx
      rcases (by simpa only [Set.mem_iUnion] using hCover hx.1 :
          ∃ c, ∃ _ : c ∈ insert a s, x ∈ Metric.ball c (radius c / 8)) with ⟨c, hc, hxc⟩
      rcases Finset.mem_insert.mp hc with hc | hc
      · subst c
        exact (hx.2 hxc).elim
      · exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, hxc⟩⟩
    obtain ⟨old, hOld, hDisj, hOldCover⟩ := ih (Cpt \ balla)
      (hCpt.diff Metric.isOpen_ball.measurableSet) hSmall
    let cells : E4 → Set E4 := fun c => if c = a then Cpt ∩ balla else old c
    have hNew : ∀ c ∈ insert a s, MeasurableSet (cells c) ∧
        cells c ⊆ Cpt ∩ Metric.ball c (radius c / 8) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with hc | hc
      · subst c
        simpa [cells, balla] using
          (show MeasurableSet (Cpt ∩ Metric.ball a (radius a / 8)) ∧
            Cpt ∩ Metric.ball a (radius a / 8) ⊆ Cpt ∩ Metric.ball a (radius a / 8) from
            ⟨hCpt.inter Metric.isOpen_ball.measurableSet, Set.Subset.rfl⟩)
      · have hca : c ≠ a := fun e => ha (e ▸ hc)
        obtain ⟨hm, hsub⟩ := hOld c hc
        rw [show cells c = old c by simp [cells, hca]]
        exact ⟨hm, fun _ hx => ⟨(hsub hx).1.1, (hsub hx).2⟩⟩
    refine ⟨cells, hNew, ?_, ?_⟩
    · intro c hc d hd hcd
      by_cases hca : c = a
      · subst c
        have hda : d ≠ a := Ne.symm hcd
        have hds : d ∈ s := (Finset.mem_insert.mp hd).resolve_left hda
        rw [show cells a = Cpt ∩ balla by simp [cells],
            show cells d = old d by simp [cells, hda]]
        exact Set.disjoint_left.mpr fun x hx hy => ((hOld d hds).2 hy).1.2 hx.2
      · have hcs : c ∈ s := (Finset.mem_insert.mp hc).resolve_left hca
        by_cases hda : d = a
        · subst d
          rw [show cells c = old c by simp [cells, hca],
              show cells a = Cpt ∩ balla by simp [cells]]
          exact Set.disjoint_left.mpr fun x hx hy => ((hOld c hcs).2 hx).1.2 hy.2
        · have hds : d ∈ s := (Finset.mem_insert.mp hd).resolve_left hda
          rw [show cells c = old c by simp [cells, hca],
              show cells d = old d by simp [cells, hda]]
          exact hDisj c hcs d hds hcd
    · ext x
      constructor
      · intro hx
        rcases (by simpa only [Set.mem_iUnion] using hx :
          ∃ c, ∃ _ : c ∈ insert a s, x ∈ cells c) with ⟨c, hc, hxc⟩
        exact ((hNew c hc).2 hxc).1
      · intro hx
        by_cases hb : x ∈ balla
        · exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
            ⟨Finset.mem_insert_self a s, by simpa [cells] using (show x ∈ Cpt ∩ balla from ⟨hx, hb⟩)⟩⟩
        · have hmem : x ∈ ⋃ c ∈ s, old c := by
            rw [hOldCover]
            exact ⟨hx, hb⟩
          rcases (by simpa only [Set.mem_iUnion] using hmem :
              ∃ c, ∃ _ : c ∈ s, x ∈ old c) with ⟨c, hc, hxc⟩
          have hca : c ≠ a := fun e => ha (e ▸ hc)
          exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr
            ⟨Finset.mem_insert_of_mem hc, by simpa [cells, hca] using hxc⟩⟩

private theorem d198_affine_image_measurable (c : E4) (r : ℝ) (hr : 0 < r)
    {B : Set E4} (hB : MeasurableSet B) :
    MeasurableSet ((fun x : E4 => c + r • x) '' B) := by
  let U := fun x : E4 => c + r • x
  let V := fun y : E4 => r⁻¹ • (y - c)
  have hUV (x : E4) : U (V x) = x := by
    dsimp [U, V]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hVU (x : E4) : V (U x) = x := by
    dsimp [U, V]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  change MeasurableSet (U '' B)
  have hEq : U '' B = V ⁻¹' B := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Set.mem_preimage, hVU] using hx
    · intro hz
      exact ⟨V z, hz, hUV z⟩
  rw [hEq]
  exact hB.preimage ((show Continuous V from by dsimp [V]; fun_prop).measurable)

private theorem d198_cell_pullback (c : E4) (r : ℝ) (hr : 0 < r)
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

private theorem d198_coordinate_square_integrable {ν : Measure E4}
    (F : E4 → Fin 4 → Fin 4 → V) (hF : ∀ i j, MemLp (fun x => F x i j) 2 ν) :
    Integrable (fun x => coordinateTwoSquare (F x)) ν := by
  exact (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    (hF i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (1 / 2 : ℝ)

private theorem d198_L1_subset (P B : Set E4) (hBP : B ⊆ P)
    (E : ℕ → E4 → ℝ) (L : E4 → ℝ) (hE : ∀ n, Integrable (E n) (volume : Measure E4))
    (hL : IntegrableOn L P volume)
    (hL1 : Tendsto (fun n => ∫ x in P, ‖E n x - L x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in B, E n x) atTop (𝓝 (∫ x in B, L x)) := by
  have hLB : IntegrableOn L B volume :=
    hL.mono_set hBP
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
    (fun n => norm_nonneg _) ?_
  intro n
  change ‖(∫ x in B, E n x) - (∫ x in B, L x)‖ ≤ ∫ x in P, ‖E n x - L x‖
  rw [← integral_sub (hE n).integrableOn hLB]
  have hDiff : IntegrableOn (fun x => ‖E n x - L x‖) P volume :=
    ((hE n).integrableOn.sub hL).norm
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set hDiff (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall hBP))

private theorem d198_density_as_set_integral (e : E4 → ℝ)
    (he : Integrable e (volume : Measure E4)) (hNonneg : ∀ x, 0 ≤ e x)
    (B : Set E4) (hB : MeasurableSet B) :
    ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e x))) B =
      ENNReal.ofReal (∫ x in B, e x) := by
  rw [withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal he.integrableOn (Eventually.of_forall hNonneg)]

theorem the_same_buffered_separator_retains_its_native_limit_and_residual_mass :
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
            (∫ x in chart c ⁻¹' cells c, KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x)) := by
  classical
  intro m basisColor
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hNativeStages⟩ :=
    OriginalSynchronizedSeparatorStagesYieldTheirSameStrongNativeLimits.the_actual_synchronized_separator_stages_yield_their_same_strong_native_limits
      m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s Kwin old oldRadius
    limitMeasure stageMeasure εGeom D d₀ F₀ ξ₀ observed base baseEnergy
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
    hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hCompact hBuffer
  unfold OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts.BufferedOriginalResidualCover
    at hBuffer
  obtain ⟨centers, radius, parent, Nbuffer, hBufferMono, hCover, hBufferedCenters,
    hWeakMass, hBufferCharts, _⟩ := hBuffer
  have hCenters : (centers : Set E4) ⊆ Cpt :=
    fun _ hc => (hBufferedCenters _ hc).1
  have hRadius : ∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8 :=
    fun c hc => ⟨(hBufferedCenters c hc).2.2.1, (hBufferedCenters c hc).2.2.2.2.1⟩
  have hShift : Tendsto (fun n : ℕ => n + Nbuffer) atTop atTop :=
    tendsto_add_atTop_nat Nbuffer
  have hYShift : Tendsto (fun n => Y (n + Nbuffer)) atTop (𝓝 x₀) :=
    hY.comp hShift
  have hsShift : Tendsto (fun n => s (n + Nbuffer)) atTop (𝓝 0) :=
    hs.comp hShift
  have hShiftMass : ∀ᶠ n : ℕ in atTop, ∀ c ∈ centers,
      observed (ι (n + Nbuffer))
        (Metric.closedBall (base (n + Nbuffer) c) (s (n + Nbuffer) * radius c)) <
        ENNReal.ofReal α :=
    Filter.Eventually.of_forall fun n c hc => (hBufferCharts n c hc).2.2.2.2
  obtain ⟨N, τ, hNativeTailMono, hτ, _, hIntegralMass, hPhysicalMass, hActual⟩ :=
    @hNativeStages ν ell hν K₀ O U Cpt x₀ g₀ A J e M α
      (fun n => ι (n + Nbuffer)) (fun n => Y (n + Nbuffer)) (fun n => s (n + Nbuffer))
      radius centers hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck
      hWeak hConnectionDeck he heNonneg hM hSource hα hαε hYShift hsShift
      (fun n => hsPos (n + Nbuffer)) hCompact hCenters hCover hRadius hShiftMass
  let l := fun n c => s n * radius c
  let ψ := fun n c (x : E4) => base n c + l n c • x
  let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
  let tail := fun n : ℕ => n + N + Nbuffer
  let chart := fun c (x : E4) => c + radius c • x
  have hTailMono : StrictMono tail := hBufferMono.comp hNativeTailMono
  have hStageMass (n : ℕ) : stageMeasure (tail n) Cpt ≤ (centers.card : ℝ≥0∞) * ENNReal.ofReal α :=
    hWeakMass (n + N)
  have hSameMeasure (n : ℕ) (c : E4) (hc : c ∈ centers) (B : Set E4)
      (hB : MeasurableSet B) (hBu : B ⊆ Metric.closedBall (0 : E4) 1) :
      stageMeasure (tail n) (chart c '' B) = observed (ι (tail n)) (ψ (tail n) c '' B) :=
    (hBufferCharts (n + N) c hc).2.2.2.1 B hB hBu
  obtain ⟨cells, hCells, hDisjoint, hUnion⟩ :=
    d198_partition Cpt centers radius hCompact.measurableSet hCover

  -- The same physical stage, Coulomb gauge, and native limit supply both all Borel
  -- masses in Pstar and the fixed cell mass used in the finite partition.
  let Local (c : E4) (mass : ℝ≥0∞) : Prop :=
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
          mass = ENNReal.ofReal
            (∫ x in chart c ⁻¹' cells c, coordinateTwoSquare (FLim x))

  have hEnrich (c : E4) (hc : c ∈ centers) :
      ∃ mass : ℝ≥0∞, Tendsto (fun n => stageMeasure (tail (τ n)) (cells c)) atTop (𝓝 mass) ∧
        Local c mass := by
    obtain ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
      reps, L, Djet, hRep, hLim, hJet, hWeakRows,
      hDiv, hASD, hMemStage, hMemLim, hStrong, hDensityStrong, hEnergyStrong⟩ := hActual c hc
    let Kchart := Metric.closedBall (0 : E4) (5 / 32)
    let Pstar := Metric.closedBall (0 : E4) (1 / 8)
    let uLim := fun (z : Fin m) (i : Fin 4) (x : E4) =>
      @dite ℝ (x ∈ Kchart) (Classical.propDecidable (x ∈ Kchart))
        (fun hx => L z i ⟨x, hx⟩) (fun _ => 0)
    let aLim := fun i x => recoverNativeColorValue basisColor (fun z => uLim z i) x
    let jLim := fun j i x => recoverNativeColorValue basisColor (fun z x => Djet z j i x) x
    let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
    have hPint : IntegrableOn (fun x => coordinateTwoSquare (FLim x)) Pstar volume :=
      d198_coordinate_square_integrable FLim hMemLim
    have hSubsetMass (B : Set E4) (hB : MeasurableSet B) (hBP : B ⊆ Pstar) :
        Tendsto (fun n => stageMeasure (tail (τ n)) (chart c '' B)) atTop
          (𝓝 (ENNReal.ofReal (∫ x in B, coordinateTwoSquare (FLim x)))) := by
      have hBPunit : B ⊆ Metric.closedBall (0 : E4) 1 :=
        hBP.trans (Metric.closedBall_subset_closedBall (by norm_num))
      have hReal := d198_L1_subset Pstar B hBP (fun n => eChart (tail (τ n)) c)
        (fun x => coordinateTwoSquare (FLim x)) (fun n => (hEnergy (τ n)).1) hPint hEnergyStrong
      have hWrapped : Tendsto (fun n => ENNReal.ofReal (∫ x in B, eChart (tail (τ n)) c x))
          atTop (𝓝 (ENNReal.ofReal (∫ x in B, coordinateTwoSquare (FLim x)))) := by
        simpa only [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hReal
      have hReadMass (n : ℕ) :
          stageMeasure (tail (τ n)) (chart c '' B) =
            ENNReal.ofReal (∫ x in B, eChart (tail (τ n)) c x) := by
        let t := tail (τ n)
        have hScale : 0 < l t c := mul_pos (hsPos t) (hRadius c hc).1
        have hBphys : MeasurableSet (ψ t c '' B) :=
          d198_affine_image_measurable (base t c) (l t c) hScale hB
        calc
          _ = observed (ι t) (ψ t c '' B) :=
            hSameMeasure (τ n) c hc B hB hBPunit
          _ = ENNReal.ofReal (∫ x in ψ t c '' B, e (ι t) x) :=
            d198_density_as_set_integral (e (ι t)) (he (ι t)).1 (heNonneg (ι t)) _ hBphys
          _ = _ := congrArg ENNReal.ofReal (hBorel (τ n) B hB).symm
      exact hWrapped.congr' (Eventually.of_forall fun n => (hReadMass n).symm)
    let Bcell := chart c ⁻¹' cells c
    have hDecoded : MeasurableSet Bcell ∧ Bcell ⊆ Pstar ∧ chart c '' Bcell = cells c :=
      d198_cell_pullback c (radius c) (hRadius c hc).1 (cells c) (hCells c hc).1
        ((hCells c hc).2.trans Set.inter_subset_right)
    let mass := ENNReal.ofReal (∫ x in Bcell, coordinateTwoSquare (FLim x))
    refine ⟨mass, ?_, ?_⟩
    · simpa only [hDecoded.2.2] using hSubsetMass Bcell hDecoded.1 hDecoded.2.1
    · dsimp only [Local]
      exact ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
        hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
        hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
        hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
        hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
        reps, L, Djet, hRep, hLim, hJet, hWeakRows,
        hDiv, hASD, hMemStage, hMemLim, hStrong, hDensityStrong, hEnergyStrong,
        hSubsetMass, rfl⟩

  let cellMass (c : E4) : ℝ≥0∞ := if hc : c ∈ centers then (hEnrich c hc).choose else 0
  have hChosen (c : E4) (hc : c ∈ centers) :
      Tendsto (fun n => stageMeasure (tail (τ n)) (cells c)) atTop (𝓝 (cellMass c)) ∧
        Local c (cellMass c) := by
    simpa only [cellMass, dif_pos hc] using (hEnrich c hc).choose_spec
  have hPair : Set.PairwiseDisjoint (centers : Set E4) cells := by
    intro c hc d hd hcd
    exact hDisjoint c hc d hd hcd
  have hSum (n : ℕ) :
      stageMeasure (tail (τ n)) Cpt = ∑ c ∈ centers, stageMeasure (tail (τ n)) (cells c) := by
    rw [← hUnion]
    exact measure_biUnion_finset hPair (fun c hc => (hCells c hc).1)
  have hSumLim : Tendsto (fun n => stageMeasure (tail (τ n)) Cpt) atTop
      (𝓝 (∑ c ∈ centers, cellMass c)) :=
    (tendsto_finsetSum centers (fun c hc => (hChosen c hc).1)).congr'
      (Eventually.of_forall fun n => (hSum n).symm)
  have hSumBound : (∑ c ∈ centers, cellMass c) ≤ (centers.card : ℝ≥0∞) * ENNReal.ofReal α :=
    le_of_tendsto hSumLim (Eventually.of_forall fun n => hStageMass (τ n))
  refine ⟨centers, radius, parent, Nbuffer, N, τ, cells, cellMass,
    hCover, hBufferedCenters, hStageMass, hSameMeasure, hTailMono, hτ,
    (fun hι => hι.comp (hTailMono.comp hτ)), hIntegralMass, hPhysicalMass,
    hCells, hDisjoint, hUnion, hSumLim, hSumBound, ?_⟩
  intro c hc
  exact (hChosen c hc).2

#print axioms the_same_buffered_separator_retains_its_native_limit_and_residual_mass

end KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRetainsItsNativeLimitAndResidualMass

import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedRescaleSuppliesItsActualIndividualCoulombCharts

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds stageEnergy)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)

def ExpectedActualObservedRescaleSuppliesItsSameIndividualCoulombCharts : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (ν ell : ℕ) [NeZero ν] (XAtlas : Submodule ℝ (Jet 2))
    (trAtlas : BoundaryTrace 2 XAtlas) (εAtlas δAtlas EAtlas QAtlas C₃Atlas C₆Atlas C_secAtlas M α : ℝ)
    (x₀ : E4) (U : Set E4) (g₀ : MetricField) (A : ℕ → Fin 4 → E4 → V)
    (J : ℕ → Fin 4 → Fin 4 → E4 → V) (e : ℕ → E4 → ℝ)
    (baseIndex : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ),
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
    let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
    let baseMap := fun n (x : E4) => y n + ρ n • x
    let baseEnergy := fun n x => (ρ n)^4 * e (baseIndex n) (baseMap n x)
    let windows :=
      ∀ (Cpt : Set E4) (radius : E4 → ℝ), IsCompact Cpt →
        (∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1 / 8) →
        let base := baseMap
        let l := fun n c => ρ n * radius c
        let ψ := fun n c (x : E4) => base n c + l n c • x
        let eChart := fun n c x => (l n c)^4 * e (baseIndex n) (ψ n c x)
        ∃ (centers : Finset E4) (N : ℕ) (fAtlas : ℕ → E4 → E4 → ℝ)
          (sAtlas : (↑centers : Set E4) → ℕ → NativeCoulombStage XAtlas),
          let tail := fun n : ℕ => n + N
          (centers : Set E4) ⊆ Cpt ∧
          Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
          StrictMono tail ∧ (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
        (∀ c (hc : c ∈ centers),
          ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
            (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
            (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
            (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
            (Ain a : ℕ → Fin 4 → XAtlas) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
            let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
            let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
            let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
            (∀ n, sAtlas ⟨c, hc⟩ n =
              { a := a n
                a₄ := a₄ n
                aGauge := aGauge n
                rawCurvature := fun i j x => F n i j x
                ξ := fun x p => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p
                q := q n
                G := G n
                gm := gm n
                d := d n
                normal := normal n
                scale := l (tail n) c
                Γ := Γ n
                e := eChart (tail n) c }) ∧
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
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ‖gm n x - 1‖ ≤ εAtlas') ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ εAtlas') ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ∀ i j k, ‖Γ n x j i k‖ ≤ εAtlas') ∧
            (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
              l (tail n) c • A (baseIndex (tail n)) i (ψ (tail n) c x)) ∧
            (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
              (l (tail n) c)^2 • J (baseIndex (tail n)) j i (ψ (tail n) c x)) ∧
            (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x =>
              (l (tail n) c)^2 • F₀ (baseIndex (tail n)) (ψ (tail n) c x) i j) ∧
            (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
              ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
            (∀ n (k : ℤ), (fun x => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
              fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
            (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
              (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
                matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
            (∀ n, ‖a₄ n‖ ≤ δAtlas ∧ traceNormal trAtlas (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
              metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
              SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) EAtlas 8 QAtlas C₃Atlas C₆Atlas C_secAtlas M) ∧
            (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
            (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
            (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p)
              ⊤ (physicalVolume Ball (d n)) ∧
              eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p)
                ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
            (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
              let ξ := (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p
              ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
                positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ) ∧
            (∀ n, f n =ᵐ[μ] eChart (tail n) c) ∧
            (∀ n, Integrable (eChart (tail n) c) (volume : Measure E4) ∧
              (∫ x in Ball, eChart (tail n) c x) < εAtlas^2) ∧
            (∀ n, (∫ x in Metric.closedBall (0 : E4) (1 / 8), f n x) =
              (∫ x in Metric.closedBall (0 : E4) (1 / 8), eChart (tail n) c x)) ∧
            (∀ n (B : Set E4), MeasurableSet B →
              (∫ x in B, eChart (tail n) c x) =
                (∫ x in ψ (tail n) c '' B, e (baseIndex (tail n)) x)) ∧
            (∀ n x, fAtlas n c x = f n x))

    Tendsto ρ atTop (𝓝 0) → windows →
    ∀ (c : E4) (r : ℝ), 0 < r → r ≤ 1 / 8 →
      let l := fun n => ρ n * r
      let ψ := fun n (x : E4) => baseMap n c + l n • x
      let eChart := fun n x => (l n)^4 * e (baseIndex n) (ψ n x)
      let fixed := ∀ n (k : ℤ), integerDeck ν k (baseMap n c - x₀) = baseMap n c - x₀
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      ∃ (N localOrder : ℕ) (_ : NeZero localOrder) (s : ℕ → NativeCoulombStage XAtlas)
        (v : ℕ → GaugeSecondJet) (Ain : ℕ → Fin 4 → XAtlas) (f : ℕ → E4 → ℝ),
        let tail := fun n : ℕ => n + N
        NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
          C_secAtlas δAtlas M s ∧
        (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
        (∀ n, (s n).scale = l (tail n) ∧ (s n).e = eChart (tail n) ∧
          0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ (tail n) '' ClosedBall ⊆ U) ∧
        (∀ n x, x ∈ ClosedBall → (s n).q x = g₀ (ψ (tail n) x)) ∧
        (∀ n k x, ψ (tail n) (integerDeck localOrder k x) =
          x₀ + integerDeck localOrder k (ψ (tail n) x - x₀)) ∧
        (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
          l (tail n) • A (baseIndex (tail n)) i (ψ (tail n) x)) ∧
        (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
          (l (tail n))^2 • J (baseIndex (tail n)) j i (ψ (tail n) x)) ∧
        (∀ n i j, (s n).rawCurvature i j =ᵐ[μ] fun x =>
          (l (tail n))^2 • F₀ (baseIndex (tail n)) (ψ (tail n) x) i j) ∧
        (∀ n, weakMatrixSecond (v n) ∧
          ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => ((s n).aGauge x : Matrix2))) ∧
        (∀ n k, (fun x : E4 => (s n).aGauge (integerDeck localOrder k x)) =ᵐ[μ]
          fun x => integerLift localOrder ell k * (s n).aGauge x * (integerLift localOrder ell k)⁻¹) ∧
        (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
          ((s n).aGauge x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
            matrixRead (((s n).a i).val.1 x) * ((s n).aGauge x : Matrix2)) ∧
        (∀ n x, stageEnergy (s n) x = f n x) ∧
        (∀ n, Integrable (eChart (tail n)) (volume : Measure E4) ∧
          (∫ x in Ball, eChart (tail n) x) < εAtlas^2) ∧
        (∀ n, (∫ x in P, f n x) = (∫ x in P, eChart (tail n) x)) ∧
        (∀ n (B : Set E4), MeasurableSet B →
          (∫ x in B, eChart (tail n) x) = (∫ x in ψ (tail n) '' B, e (baseIndex (tail n)) x))

set_option maxHeartbeats 9000000 in
theorem the_actual_observed_rescale_supplies_its_same_individual_coulomb_charts :
    ExpectedActualObservedRescaleSuppliesItsSameIndividualCoulombCharts := by
  classical
  intro m basisColor ν ell hν XAtlas trAtlas εAtlas δAtlas EAtlas QAtlas C₃Atlas C₆Atlas
    C_secAtlas M α x₀ U g₀ A J e baseIndex y ρ d₀ F₀ ξ₀ baseMap baseEnergy windows
    hρ hWindows c r hr hrUpper l ψ eChart fixed K P
  obtain ⟨centers, N, fAtlas, sAtlas, hCenters, hCover, hTailMono, _, hCharts⟩ :=
    hWindows ({c} : Set E4) (fun _ => r) isCompact_singleton (fun _ _ => ⟨hr, hrUpper⟩)
  have hc : c ∈ centers := by
    have hCovered := hCover (show c ∈ ({c} : Set E4) by simp)
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hCovered
    obtain ⟨hzCenter, _⟩ := Set.mem_iUnion.mp hz
    have hzEq : z = c := Set.mem_singleton_iff.mp (hCenters hzCenter)
    exact hzEq ▸ hzCenter
  obtain ⟨localOrder, hLocalOrder, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄,
    hFields, hFixed, hMoving, hEquiv, hScale, hSmooth, hMetric, hCoeff, hGM, hGMInv,
    hΓ, hΓAt, hGMNear, hGMInvNear, hΓNear, hAin, hJin, hF, hWeakGauge, hDeckGauge,
    hGaugeRelation, hCoulomb, hRepresent, hCurvGauge, hXi, hXiAE, hGaugeAE, hEChart,
    hGaugeMass, hEChartChange, hDensity⟩ := hCharts c hc
  let s : ℕ → NativeCoulombStage XAtlas := sAtlas ⟨c, hc⟩
  let tail (n : ℕ) : ℕ := n + N
  let protectedDensity (n : ℕ) (x : E4) : ℝ :=
    protectedCurvatureDensity (d n x) (q n) x
      (curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x))
  have hDensityEq (n : ℕ) : fAtlas n c = protectedDensity n := funext (hDensity n)
  have hStageFields (n : ℕ) :
      s n =
        { a := a n
          a₄ := a₄ n
          aGauge := aGauge n
          rawCurvature := fun i j x => F n i j x
          ξ := fun x p => (l (tail n))^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) x) p
          q := q n
          G := G n
          gm := gm n
          d := d n
          normal := normal n
          scale := l (tail n)
          Γ := Γ n
          e := eChart (tail n) } := hFields n
  have hKUnit : K ⊆ ClosedBall := Metric.closedBall_subset_closedBall (by norm_num)
  have hStages : NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
      C_secAtlas δAtlas M s := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hScaleT : Tendsto (fun n => l (tail n)) atTop (𝓝 0) := by
        simpa only [zero_mul, Function.comp_apply] using
          (hρ.comp hTailMono.tendsto_atTop).mul_const r
      exact hScaleT.congr (fun n => by rw [hStageFields n])
    · intro ε hε
      filter_upwards [hGMNear ε hε] with n hn
      rw [hStageFields n]
      exact hn
    · intro ε hε
      filter_upwards [hGMInvNear ε hε] with n hn
      rw [hStageFields n]
      exact hn
    · intro ε hε
      filter_upwards [hΓNear ε hε] with n hn
      rw [hStageFields n]
      intro x hx j i k
      exact hn x hx i j k
    · intro n
      have hGmRows : ∀ x ∈ K, gm n x = q n x ∧ 0 ≤ d n x ∧ d n x ≤ 2 := by
        intro x hx
        obtain ⟨_, _, hqgm, hdLower, hdUpper⟩ := hMetric n x (hKUnit hx)
        exact ⟨hqgm.symm, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hdLower, hdUpper⟩
      rw [hStageFields n]
      exact ⟨hRepresent n, (hCoulomb n).1, (hCoulomb n).2.2.2,
        hGM n, hGMInv n, hΓ n, hGmRows, fun x hx j i k => hΓAt n x j i k hx,
        hSmooth n, fun x hx => (hMetric n x hx).1, hCoeff n, (hWeakGauge n).2.1,
        (hCoulomb n).2.2.1, fun p => (hXi n p).1, hXiAE n, hCurvGauge n, hGaugeAE n⟩
  refine ⟨N, localOrder, hLocalOrder, s, v, Ain, fun n => fAtlas n c, hStages, hFixed,
    hMoving, ?_, ?_,
    hEquiv, hAin, hJin, ?_, ?_, ?_, ?_, ?_, hEChart, ?_, hEChartChange⟩
  · intro n
    rw [hStageFields n]
    exact ⟨rfl, rfl, hScale n⟩
  · intro n x hx
    rw [hStageFields n]
    exact (hMetric n x hx).2.1
  · intro n i j
    rw [hStageFields n]
    exact hF n i j
  · intro n
    rw [hStageFields n]
    exact ⟨(hWeakGauge n).1, (hWeakGauge n).2.2⟩
  · intro n k
    rw [hStageFields n]
    exact hDeckGauge n k
  · intro n
    rw [hStageFields n]
    exact hGaugeRelation n
  · intro n x
    change stageEnergy (s n) x = fAtlas n c x
    rw [hStageFields n, hDensityEq n]
    rfl
  · intro n
    change (∫ x in P, fAtlas n c x) = ∫ x in P, eChart (tail n) x
    rw [hDensityEq n]
    exact hGaugeMass n

end KnotHolonomy.ProofExecution20261113.OriginalObservedRescaleSuppliesItsActualIndividualCoulombCharts

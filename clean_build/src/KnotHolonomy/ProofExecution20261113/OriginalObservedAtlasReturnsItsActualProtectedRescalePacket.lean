import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSuppliesItsActualPuncturedMass
import KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasReturnsItsActualProtectedRescalePacketWholeType
import KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasReadsItsActualProtectedWindowOrEscape

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasReturnsItsActualProtectedRescalePacket

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open S4StereographicTransitionPositive (transition jacobian)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta sameTraceRead)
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
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf NativeCoulombStageBounds stageEnergy)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)

open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)

open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet onAmbient)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (IsActualOverlapCompactExhaustion)

open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit OverlapWindowLimitOf)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (ExhaustedOverlapRowsOf)

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitOrderedJet)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (actualFiniteDeckLift)

open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (dilatedConnection originalCurvature originalBallCurvatureEnergy)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed (GaugeJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open OriginalBallMetricChoicesShareTheirActualFirstRows (normalFromGram)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

open scoped TensorProduct

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace

open OriginalObservedCountableAtlasSuppliesItsSameActualTwistedSpinGenerator (SameSelectedTwistedSpinGeneratorResults)
open S4LocalTwistedCharts (TwistedPlus TwistedMinus TensorModel)
open S4NativeSpinBundles (NativePlus NativeMinus)
open Module (Basis)
open scoped InnerProductSpace

universe v

open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

open private fixed_window_mass from
  KnotHolonomy.ProofExecution20261113.OriginalRoundCurvatureReachesItsActualRescaledEnergyWindows
open private exists_bufferedWindow_mass bufferedWindow_compact local_integrals_tendsto
  eventually_avoids_moving_holes from
  KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass

private theorem protectedObservedWindow_of_local_energy
    {U : Set E4} {raw e q : ℕ → E4 → ℝ} {fEnergy : E4 → ℝ}
    {sourceIndex : ℕ → ℕ} {ψ : ℕ → E4 → E4}
    (hf : Integrable fEnergy (volume : Measure E4))
    (hPositive : 0 < ∫ x, fEnergy x ∂(volume : Measure E4))
    (hq : ∀ n, Integrable (q n) (volume : Measure E4)) (hqNonneg : ∀ n x, 0 ≤ q n x)
    (he : ∀ n, Integrable (e n) (volume : Measure E4)) (heNonneg : ∀ n x, 0 ≤ e n x)
    (hImage : ∀ n (Q : Set E4), MeasurableSet Q →
      MeasurableSet (ψ n '' Q) ∧
      (∫ x in Q, q n x) = ∫ x in ψ n '' Q, e (sourceIndex n) x)
    (hLocal : ∀ R : ℝ, 0 < R → Tendsto
      (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - fEnergy x‖) atTop (𝓝 0))
    (hRaw : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      ψ n '' Metric.closedBall (0 : E4) R ⊆ U ∧
      ∀ Q : Set E4, MeasurableSet Q → Q ⊆ Metric.closedBall (0 : E4) R →
        (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw (sourceIndex n)) (ψ n '' Q) =
          (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e (sourceIndex n)) (ψ n '' Q) ∧
        (∫ x in ψ n '' Q, raw (sourceIndex n) x) = ∫ x in ψ n '' Q, e (sourceIndex n) x) :
    protectedObservedWindow U raw e q fEnergy sourceIndex ψ := by
  obtain ⟨R, hR, hBallMass, _⟩ := fixed_window_mass hf hq hLocal hPositive
  refine ⟨hq, hqNonneg, (fun n Q hQ => (hImage n Q hQ).2), R, hR, ?_⟩
  intro P
  obtain ⟨δ, hδ, hMass⟩ := exists_bufferedWindow_mass R _ P hf hBallMass
  let W := Metric.closedBall (0 : E4) R \ ⋃ p ∈ P, Metric.ball p δ
  have hCompact : IsCompact W := bufferedWindow_compact R P δ
  have hMeas : MeasurableSet W := hCompact.isClosed.measurableSet
  have hSubset : W ⊆ Metric.closedBall (0 : E4) R := Set.sdiff_subset
  refine ⟨δ, hδ, hCompact, hMeas, hMass, (fun n => (hImage n W hMeas).1), ?_⟩
  intro pseq hole hpseq hhole
  have hRPos := zero_lt_one.trans hR
  have hLimit := local_integrals_tendsto hSubset hf hq (hLocal R hRPos)
  have hHalf := ((tendsto_order.1 hLimit).1 _ hMass).mono (fun _ hn => hn.le)
  filter_upwards [eventually_avoids_moving_holes R P hδ pseq hole hpseq hhole,
    hHalf, hRaw R hRPos] with n hDisjoint hLower hOriginal
  refine ⟨hDisjoint, hLower, ?_, (Set.image_mono hSubset).trans hOriginal.1,
    (hOriginal.2 W hMeas hSubset).1, (hOriginal.2 W hMeas hSubset).2⟩
  calc
    ENNReal.ofReal ((∫ x, fEnergy x ∂(volume : Measure E4)) / 2) ≤
        ENNReal.ofReal (∫ x in W, q n x) := ENNReal.ofReal_le_ofReal hLower
    _ = ENNReal.ofReal (∫ x in ψ n '' W, e (sourceIndex n) x) :=
      congrArg ENNReal.ofReal (hImage n W hMeas).2
    _ = _ := by
      rw [withDensity_apply _ (hImage n W hMeas).1]
      exact ofReal_integral_eq_lintegral_ofReal (he (sourceIndex n)).integrableOn
        (Eventually.of_forall (heNonneg (sourceIndex n)))


set_option maxHeartbeats 30000000 in
theorem the_same_original_observed_atlas_returns_its_actual_protected_rescale_packet :
    ExpectedWholeB2696.{v} := by
  delta ExpectedWholeB2696
  conv => whnf
  intro m basisColor selectedOrder selectedWeight selectedNeZero K₀ O U θ g₀ A J M E₀
    raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  have hAtlas31 :=
    @OriginalObservedCountableAtlasSuppliesItsActualPuncturedMass.the_same_original_observed_countable_atlas_supplies_its_actual_punctured_mass.{v}
      m basisColor selectedOrder selectedWeight selectedNeZero K₀ O U θ g₀ A J M E₀
      hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound hM hSource
  obtain ⟨witness32, hAtlas32⟩ := hAtlas31
  obtain ⟨witness33, hAtlas33⟩ := hAtlas32
  obtain ⟨witness34, hAtlas34⟩ := hAtlas33
  obtain ⟨witness35, hAtlas35⟩ := hAtlas34
  obtain ⟨witness36, hAtlas36⟩ := hAtlas35
  obtain ⟨witness37, hAtlas37⟩ := hAtlas36
  obtain ⟨witness38, hAtlas38⟩ := hAtlas37
  obtain ⟨witness39, hAtlas39⟩ := hAtlas38
  obtain ⟨witness40, hAtlas40⟩ := hAtlas39
  obtain ⟨hGraph, hClosed, hComplete, hε, hδ, hEA, hQA, hC₃, hC₆, hSec, hAtlas41⟩ := hAtlas40
  refine ⟨witness32, witness33, witness34, witness35, witness36, witness37, witness38,
    witness39, witness40, hGraph, hClosed, hComplete, hε, hδ, hEA, hQA, hC₃, hC₆, hSec, ?_⟩
  intro input42 input43 input44 input45 input46 centered input47 input48 input49 input50
    input51 input52 input53 input54 input55
  obtain ⟨hAgreement, hAtlas56⟩ := @hAtlas41 input42 input43 input44 input45 input46
    input47 input48 input49 input50 input51 input52 input53 input54 input55
  refine ⟨hAgreement, ?_⟩
  obtain ⟨witness57, hAtlas57⟩ := hAtlas56
  obtain ⟨witness58, hAtlas58⟩ := hAtlas57
  obtain ⟨witness59, hAtlas59⟩ := hAtlas58
  obtain ⟨witness60, hAtlas60⟩ := hAtlas59
  obtain ⟨witness61, hAtlas61⟩ := hAtlas60
  obtain ⟨witness62, hAtlas62⟩ := hAtlas61
  obtain ⟨witness63, hAtlas63⟩ := hAtlas62
  obtain ⟨witness64, hAtlas64⟩ := hAtlas63
  obtain ⟨hStrictS₀, _, _, _, _, _, _, _, _, _, _, _, _, hY, hRho, hPositiveBall,
    _, _, _, _, _, _, hAtlas65⟩ := hAtlas64
  have hPositiveRho (n : ℕ) : 0 < witness64 n := (hPositiveBall n).2.1
  obtain ⟨hAtlas66, _⟩ := hAtlas65
  let input67 : ℝ := 1 / 8
  have hAtlas69 := @hAtlas66 input67 (by norm_num [input67]) (by norm_num [input67])
  obtain ⟨witness70, hAtlas70⟩ := hAtlas69
  obtain ⟨witness71, hAtlas71⟩ := hAtlas70
  obtain ⟨witness72, hAtlas72⟩ := hAtlas71
  obtain ⟨witness73, hAtlas73⟩ := hAtlas72
  obtain ⟨witness74, hAtlas74⟩ := hAtlas73
  obtain ⟨witness75, hAtlas75⟩ := hAtlas74
  obtain ⟨witness76, hAtlas76⟩ := hAtlas75
  obtain ⟨witness77, hAtlas77⟩ := hAtlas76
  obtain ⟨witness78, hAtlas78⟩ := hAtlas77
  obtain ⟨_, _, _, _, _, _, hAtlas79⟩ := hAtlas78
  obtain ⟨witness80, hAtlas80⟩ := hAtlas79
  obtain ⟨witness81, hAtlas81⟩ := hAtlas80
  obtain ⟨witness82, hAtlas82⟩ := hAtlas81
  obtain ⟨witness83, hAtlas83⟩ := hAtlas82
  obtain ⟨witness84, hAtlas84⟩ := hAtlas83
  obtain ⟨witness85, hAtlas85⟩ := hAtlas84
  obtain ⟨witness86, hAtlas86⟩ := hAtlas85
  obtain ⟨witness87, hAtlas87⟩ := hAtlas86
  obtain ⟨witness88, hAtlas88⟩ := hAtlas87
  obtain ⟨witness89, hAtlas89⟩ := hAtlas88
  obtain ⟨witness90, hAtlas90⟩ := hAtlas89
  obtain ⟨witness91, hAtlas91⟩ := hAtlas90
  obtain ⟨witness92, hAtlas92⟩ := hAtlas91
  obtain ⟨witness93, hAtlas93⟩ := hAtlas92
  obtain ⟨_, hStrictT₀, hStrictR₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAtlas94⟩ := hAtlas93
  obtain ⟨witness95, hAtlas95⟩ := hAtlas94
  obtain ⟨witness96, hAtlas96⟩ := hAtlas95
  obtain ⟨witness97, hAtlas97⟩ := hAtlas96
  obtain ⟨hStrictR₁, _, _, _, _, _, _, _, hAtlas98⟩ := hAtlas97
  obtain ⟨_, _, _, _, _, _, hAtlas99⟩ := hAtlas98
  obtain ⟨witness100, hAtlas100⟩ := hAtlas99
  obtain ⟨witness101, hAtlas101⟩ := hAtlas100
  obtain ⟨_, _, hAtlas102⟩ := hAtlas101
  obtain ⟨witness103, hAtlas103⟩ := hAtlas102
  obtain ⟨witness104, hAtlas104⟩ := hAtlas103
  obtain ⟨witness105, hAtlas105⟩ := hAtlas104
  obtain ⟨witness106, hAtlas106⟩ := hAtlas105
  obtain ⟨witness107, hAtlas107⟩ := hAtlas106
  obtain ⟨hStrictR₂, _, _, _, _, _, _, _, _, _, hAtlas108⟩ := hAtlas107
  obtain ⟨_, _, hAtlas109⟩ := hAtlas108
  obtain ⟨witness110, hAtlas110⟩ := hAtlas109
  obtain ⟨_, hAtlas111⟩ := hAtlas110
  obtain ⟨hAtlas112, _⟩ := hAtlas111
  obtain ⟨_, _, _, _, hContinuous, hNonnegative, _, _, _, hAtlas113⟩ := hAtlas112
  obtain ⟨_, _, _, hCompactEnergy, hIntegralEnergy, _, _, hBudgetEnergy, hBallQ, hBallLimit,
    _, hPositiveAlpha, hEnergyFloor, hAtlas114⟩ := hAtlas113
  obtain ⟨witness115, witness116, hAtlas116⟩ := hAtlas114
  let g : ℕ → ℕ := (fun n => witness86 (witness87 n) + witness81) ∘ witness95
  have hg : StrictMono g := by
    intro a b hab
    exact Nat.add_lt_add_right (hStrictT₀ (hStrictR₀ (hStrictR₁ hab))) witness81
  let picked : ℕ → ℕ := g ∘ witness103
  let sourceIndex : ℕ → ℕ := fun n => witness57 (picked n + witness59)
  let center : ℕ → E4 := fun n => witness63 (picked n)
  let radius : ℕ → ℝ := fun n => witness64 (picked n)
  let ψ : ℕ → E4 → E4 := fun n x => center n + radius n • x
  let q : ℕ → E4 → ℝ := fun n x => (radius n)^4 * e (sourceIndex n) (ψ n x)
  let centerAll : Option (ℕ × DeckGroup selectedOrder) → E4 :=
    fun i => i.elim witness84 witness71
  let p := fun i (x : E4) => input67⁻¹ • (x - centerAll i)
  let C := fun i => nativeLimitValue basisColor (witness97 i)
  let Fv := fun i x j k => input67⁻¹ ^ 2 •
    curvatureRow (fun t => C i t (p i x)) (fun d t => derivativeRow (C i t) d (p i x)) j k
  let curvature : E4 → Fin 4 → Fin 4 → V := fun x => Fv (witness110 x) x
  let fEnergy : E4 → ℝ := fun x => coordinateTwoSquare (curvature x)
  have hWindow : protectedObservedWindow U raw e q fEnergy sourceIndex ψ := by
    as_aux_lemma =>
      rcases @OriginalObservedAtlasReadsItsActualProtectedWindowOrEscape.the_same_original_native_suffix_supplies_its_protected_window_or_escape.{v}
        m basisColor selectedOrder selectedWeight selectedNeZero U K₀ θ g₀ A J E₀
        witness32 input42 witness57 witness59 witness61 witness63 witness64 input67 witness71
        witness72 witness75 witness76 witness80 witness81 witness83 witness84 witness85
        witness86 witness87 witness90 witness95 witness97 witness103 witness106 witness110
        witness115 witness116 hAtlas116 with hNative | hFar
      · exact hNative
      · have hRead :=
          @OriginalObservedCutoffReadsItsActualPuncturedWindows.the_same_observed_cutoff_reads_its_actual_punctured_windows
            K₀ O U θ g₀ A J E₀ hK₀ hUO hOK hθ hθBounds hθOne
            (fun i j => (hgRegular i j).1) hgPositive hWeak hA hE₀ hRawBound
            input42 witness57 witness59 witness63 witness64 g witness103 witness61 selectedOrder
            Fv witness110 input47 hU hY hRho hPositiveRho hStrictS₀ hg hStrictR₂
            hCompactEnergy hIntegralEnergy hPositiveAlpha hEnergyFloor
        obtain ⟨hCutoff, _, _, _, _, _, _, _, _, _, _, _, hQ, hImage, _, hLocal, _, _, _, hRaw⟩ := hRead
        exact protectedObservedWindow_of_local_energy hIntegralEnergy
          (hPositiveAlpha.trans_le hEnergyFloor) (fun n => (hQ n).1) (fun n => (hQ n).2.1)
          (fun n => (hCutoff n).2.1) (fun n => (hCutoff n).2.2.1) hImage hLocal hRaw
  have hPicked : StrictMono picked := hg.comp hStrictR₂
  have hIndex : StrictMono sourceIndex :=
    fun _ _ hab => hStrictS₀ (Nat.add_lt_add_right (hPicked hab) witness59)
  refine ⟨witness57, witness59, witness61, witness63, witness64, g, witness103, curvature,
    hStrictS₀, hg, hStrictR₂, hIndex, hY.comp hPicked.tendsto_atTop,
    hRho.comp hPicked.tendsto_atTop, (fun n => hPositiveRho (picked n)),
    hContinuous, hNonnegative, hCompactEnergy, hIntegralEnergy, hBudgetEnergy,
    hBallQ, hBallLimit, hPositiveAlpha, hEnergyFloor, hWindow⟩

end KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasReturnsItsActualProtectedRescalePacket

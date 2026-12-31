import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSuppliesItsSameActualTwistedSpinGenerator
import KnotHolonomy.ProofExecution20261113.SameSelectedSphereDiracGeneratorHasItsActualAxisSpectralInputs
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSameActualDiracAxisInputsWholeType
import KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalSuffixSuppliesItsActualDiracAxisInputs

/-! Carry the original reconstructed atlas suffix through its same selected Dirac axis data. -/

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSuppliesItsSameActualDiracAxisInputs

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
open ASDGeometry (pairFirst pairSecond complementaryPair)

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

private theorem map_same_witness.{u} (α : Sort u) (old new : α → Prop)
    (carry : ∀ witness, old witness → new witness) :
    (∃ witness, old witness) → ∃ witness, new witness :=
  Exists.imp carry
private theorem map_left_conjunct (old new unchanged : Prop) (carry : old → new) :
    old ∧ unchanged → new ∧ unchanged :=
  And.imp_left carry
private theorem map_and_1 {P1 A B : Prop} (carry : A → B) :
    P1 ∧ A →
      P1 ∧ B :=
  fun ⟨h1, h⟩ => ⟨h1, carry h⟩
private theorem map_and_2 {P1 P2 A B : Prop} (carry : A → B) :
    P1 ∧ P2 ∧ A →
      P1 ∧ P2 ∧ B :=
  fun ⟨h1, h2, h⟩ => ⟨h1, h2, carry h⟩
private theorem map_and_6 {P1 P2 P3 P4 P5 P6 A B : Prop} (carry : A → B) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ A →
      P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ B :=
  fun ⟨h1, h2, h3, h4, h5, h6, h⟩ => ⟨h1, h2, h3, h4, h5, h6, carry h⟩
private theorem map_and_8 {P1 P2 P3 P4 P5 P6 P7 P8 A B : Prop} (carry : A → B) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ A →
      P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ B :=
  fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, carry h⟩
private theorem map_and_9 {P1 P2 P3 P4 P5 P6 P7 P8 P9 A B : Prop} (carry : A → B) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ A →
      P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ B :=
  fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, carry h⟩
private theorem map_and_10 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 A B : Prop} (carry : A → B) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ A →
      P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ B :=
  fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, carry h⟩
private theorem map_and_13 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 A B : Prop} (carry : A → B) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ A →
      P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ B :=
  fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, carry h⟩
private theorem map_and_22 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 P21 P22 A B : Prop} (carry : A → B) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17 ∧ P18 ∧ P19 ∧ P20 ∧ P21 ∧ P22 ∧ A →
      P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17 ∧ P18 ∧ P19 ∧ P20 ∧ P21 ∧ P22 ∧ B :=
  fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, carry h⟩

set_option maxHeartbeats 30000000 in
theorem the_same_original_observed_countable_atlas_supplies_its_same_actual_dirac_axis_inputs :
    ExpectedWholeB2512 := by
  delta ExpectedWholeB2512
  intro m basisColor selectedOrder selectedWeight selectedNeZero K₀ O U θ g₀ A J M E₀
    raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  have hAtlas31 :=
    @OriginalObservedCountableAtlasSuppliesItsSameActualTwistedSpinGenerator.the_same_original_observed_countable_atlas_supplies_its_same_actual_twisted_spin_generator
      m basisColor selectedOrder selectedWeight selectedNeZero K₀ O U θ g₀ A J M E₀
      hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
      hM hSource
  with_reducible
    refine map_same_witness _ _ _ ?_ hAtlas31
    intro witness32 hAtlas32
    clear hAtlas31
    refine map_same_witness _ _ _ ?_ hAtlas32
    intro witness33 hAtlas33
    clear hAtlas32
    refine map_same_witness _ _ _ ?_ hAtlas33
    intro witness34 hAtlas34
    clear hAtlas33
    refine map_same_witness _ _ _ ?_ hAtlas34
    intro witness35 hAtlas35
    clear hAtlas34
    refine map_same_witness _ _ _ ?_ hAtlas35
    intro witness36 hAtlas36
    clear hAtlas35
    refine map_same_witness _ _ _ ?_ hAtlas36
    intro witness37 hAtlas37
    clear hAtlas36
    refine map_same_witness _ _ _ ?_ hAtlas37
    intro witness38 hAtlas38
    clear hAtlas37
    refine map_same_witness _ _ _ ?_ hAtlas38
    intro witness39 hAtlas39
    clear hAtlas38
    refine map_same_witness _ _ _ ?_ hAtlas39
    intro witness40 hAtlas40
    clear hAtlas39
    refine map_and_10 ?_ hAtlas40
    intro hAtlas41
    clear hAtlas40
    intro input42
    have hAtlas42 := @hAtlas41 input42
    clear hAtlas41
    intro input43
    have hAtlas43 := @hAtlas42 input43
    clear hAtlas42
    intro input44
    have hAtlas44 := @hAtlas43 input44
    clear hAtlas43
    intro input45
    have hAtlas45 := @hAtlas44 input45
    clear hAtlas44
    intro input46
    have hAtlas46 := @hAtlas45 input46
    clear hAtlas45
    conv => whnf
    intro input47
    have hAtlas47 := @hAtlas46 input47
    clear hAtlas46
    intro input48
    have hAtlas48 := @hAtlas47 input48
    clear hAtlas47
    intro input49
    have hAtlas49 := @hAtlas48 input49
    clear hAtlas48
    intro input50
    have hAtlas50 := @hAtlas49 input50
    clear hAtlas49
    intro input51
    have hAtlas51 := @hAtlas50 input51
    clear hAtlas50
    intro input52
    have hAtlas52 := @hAtlas51 input52
    clear hAtlas51
    intro input53
    have hAtlas53 := @hAtlas52 input53
    clear hAtlas52
    intro input54
    have hAtlas54 := @hAtlas53 input54
    clear hAtlas53
    intro input55
    have hAtlas55 := @hAtlas54 input55
    clear hAtlas54
    refine map_and_1 ?_ hAtlas55
    intro hAtlas56
    clear hAtlas55
    refine map_same_witness _ _ _ ?_ hAtlas56
    intro witness57 hAtlas57
    clear hAtlas56
    refine map_same_witness _ _ _ ?_ hAtlas57
    intro witness58 hAtlas58
    clear hAtlas57
    refine map_same_witness _ _ _ ?_ hAtlas58
    intro witness59 hAtlas59
    clear hAtlas58
    refine map_same_witness _ _ _ ?_ hAtlas59
    intro witness60 hAtlas60
    clear hAtlas59
    refine map_same_witness _ _ _ ?_ hAtlas60
    intro witness61 hAtlas61
    clear hAtlas60
    refine map_same_witness _ _ _ ?_ hAtlas61
    intro witness62 hAtlas62
    clear hAtlas61
    refine map_same_witness _ _ _ ?_ hAtlas62
    intro witness63 hAtlas63
    clear hAtlas62
    refine map_same_witness _ _ _ ?_ hAtlas63
    intro witness64 hAtlas64
    clear hAtlas63
    -- Continue from the original baseMap binding.
    as_aux_lemma =>
      refine map_and_22 ?_ hAtlas64
      intro hAtlas65
      clear hAtlas64
      refine map_left_conjunct _ _ _ ?_ hAtlas65
      intro hAtlas66
      clear hAtlas65
      intro input67
      have hAtlas67 := @hAtlas66 input67
      clear hAtlas66
      intro input68
      have hAtlas68 := @hAtlas67 input68
      clear hAtlas67
      intro input69
      have hAtlas69 := @hAtlas68 input69
      clear hAtlas68
      refine map_same_witness _ _ _ ?_ hAtlas69
      intro witness70 hAtlas70
      clear hAtlas69
      refine map_same_witness _ _ _ ?_ hAtlas70
      intro witness71 hAtlas71
      clear hAtlas70
      refine map_same_witness _ _ _ ?_ hAtlas71
      intro witness72 hAtlas72
      clear hAtlas71
      refine map_same_witness _ _ _ ?_ hAtlas72
      intro witness73 hAtlas73
      clear hAtlas72
      refine map_same_witness _ _ _ ?_ hAtlas73
      intro witness74 hAtlas74
      clear hAtlas73
      refine map_same_witness _ _ _ ?_ hAtlas74
      intro witness75 hAtlas75
      clear hAtlas74
      refine map_same_witness _ _ _ ?_ hAtlas75
      intro witness76 hAtlas76
      clear hAtlas75
      refine map_same_witness _ _ _ ?_ hAtlas76
      intro witness77 hAtlas77
      clear hAtlas76
      refine map_same_witness _ _ _ ?_ hAtlas77
      intro witness78 hAtlas78
      clear hAtlas77
      refine map_and_6 ?_ hAtlas78
      intro hAtlas79
      clear hAtlas78
      as_aux_lemma =>
        refine map_same_witness _ _ _ ?_ hAtlas79
        intro witness80 hAtlas80
        clear hAtlas79
        refine map_same_witness _ _ _ ?_ hAtlas80
        intro witness81 hAtlas81
        clear hAtlas80
        refine map_same_witness _ _ _ ?_ hAtlas81
        intro witness82 hAtlas82
        clear hAtlas81
        refine map_same_witness _ _ _ ?_ hAtlas82
        intro witness83 hAtlas83
        clear hAtlas82
        refine map_same_witness _ _ _ ?_ hAtlas83
        intro witness84 hAtlas84
        clear hAtlas83
        refine map_same_witness _ _ _ ?_ hAtlas84
        intro witness85 hAtlas85
        clear hAtlas84
        refine map_same_witness _ _ _ ?_ hAtlas85
        intro witness86 hAtlas86
        clear hAtlas85
        refine map_same_witness _ _ _ ?_ hAtlas86
        intro witness87 hAtlas87
        clear hAtlas86
        refine map_same_witness _ _ _ ?_ hAtlas87
        intro witness88 hAtlas88
        clear hAtlas87
        refine map_same_witness _ _ _ ?_ hAtlas88
        intro witness89 hAtlas89
        clear hAtlas88
        refine map_same_witness _ _ _ ?_ hAtlas89
        intro witness90 hAtlas90
        clear hAtlas89
        refine map_same_witness _ _ _ ?_ hAtlas90
        intro witness91 hAtlas91
        clear hAtlas90
        refine map_same_witness _ _ _ ?_ hAtlas91
        intro witness92 hAtlas92
        clear hAtlas91
        refine map_same_witness _ _ _ ?_ hAtlas92
        intro witness93 hAtlas93
        clear hAtlas92
        -- Continue from the original centerAll binding.
        as_aux_lemma =>
          refine map_and_22 ?_ hAtlas93
          intro hAtlas94
          clear hAtlas93
          refine map_same_witness _ _ _ ?_ hAtlas94
          intro witness95 hAtlas95
          clear hAtlas94
          refine map_same_witness _ _ _ ?_ hAtlas95
          intro witness96 hAtlas96
          clear hAtlas95
          refine map_same_witness _ _ _ ?_ hAtlas96
          intro witness97 hAtlas97
          clear hAtlas96
          refine map_and_8 ?_ hAtlas97
          intro hAtlas98
          clear hAtlas97
          refine map_and_6 ?_ hAtlas98
          intro hAtlas99
          clear hAtlas98
          refine map_same_witness _ _ _ ?_ hAtlas99
          intro witness100 hAtlas100
          clear hAtlas99
          refine map_same_witness _ _ _ ?_ hAtlas100
          intro witness101 hAtlas101
          clear hAtlas100
          refine map_and_2 ?_ hAtlas101
          intro hAtlas102
          clear hAtlas101
          refine map_same_witness _ _ _ ?_ hAtlas102
          intro witness103 hAtlas103
          clear hAtlas102
          as_aux_lemma =>
            refine map_same_witness _ _ _ ?_ hAtlas103
            intro witness104 hAtlas104
            clear hAtlas103
            refine map_same_witness _ _ _ ?_ hAtlas104
            intro witness105 hAtlas105
            clear hAtlas104
            refine map_same_witness _ _ _ ?_ hAtlas105
            intro witness106 hAtlas106
            clear hAtlas105
            refine map_same_witness _ _ _ ?_ hAtlas106
            intro witness107 hAtlas107
            clear hAtlas106
            refine map_and_10 ?_ hAtlas107
            intro hAtlas108
            clear hAtlas107
            refine map_and_2 ?_ hAtlas108
            intro hAtlas109
            clear hAtlas108
            refine map_same_witness _ _ _ ?_ hAtlas109
            intro witness110 hAtlas110
            clear hAtlas109
            as_aux_lemma =>
              refine map_and_1 ?_ hAtlas110
              intro hAtlas111
              clear hAtlas110
              refine map_left_conjunct _ _ _ ?_ hAtlas111
              intro hAtlas112
              clear hAtlas111
              refine map_and_9 ?_ hAtlas112
              intro hAtlas113
              clear hAtlas112
              refine map_and_13 ?_ hAtlas113
              intro hAtlas114
              clear hAtlas113
              refine map_same_witness _ _ _ ?_ hAtlas114
              intro witness115 hAtlas115
              clear hAtlas114
              refine map_same_witness _ _ _ ?_ hAtlas115
              intro witness116 hAtlas116
              clear hAtlas115
              with_implicit
                exact @KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalSuffixSuppliesItsActualDiracAxisInputs.the_original_observed_atlas_fglobal_suffix_supplies_its_actual_dirac_axis_inputs
                  m basisColor selectedOrder selectedWeight selectedNeZero K₀ θ g₀
                  A J E₀ witness32 input42 witness57 witness59 witness61
                  witness63 witness64 input67 witness71 witness72 witness75 witness76 witness80
                  witness81 witness83 witness84 witness85 witness86 witness87 witness90 witness95
                  witness97 witness103 witness106 witness110 witness115 witness116 hAtlas116

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSuppliesItsSameActualDiracAxisInputs

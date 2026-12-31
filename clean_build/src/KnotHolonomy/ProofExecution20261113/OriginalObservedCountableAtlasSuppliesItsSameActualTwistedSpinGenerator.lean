import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereLiftSuppliesItsActualTwistedSpinGenerator
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSameActualTwistedSpinGeneratorWholeType
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereActualLiftSuppliesItsSameTwistedEndpoint

/-! The same selected reconstructed sphere has its actual signed twisted generator. -/

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSuppliesItsSameActualTwistedSpinGenerator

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

set_option maxRecDepth 4096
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


set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

open OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck
  (the_actual_observed_countable_atlas_transports_its_same_selected_sphere_connection_by_the_deck)
open OriginalSelectedSphereLiftSuppliesItsActualTwistedSpinGenerator
  (the_original_selected_sphere_lift_supplies_its_actual_twisted_spin_generator)

private abbrev DeckSphere := RoundS4CyclicGeometry.S4
private abbrev DeckChartE := S4StereographicMetric.E4
private abbrev DeckSphereI := 𝓘(ℝ, DeckChartE)
private abbrev DeckSphereF := ASDSectors.SU2Model


open private selectedSphereMove from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck

open OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck
  (ExpectedSameSelectedSphereIsEquivariantWithItsActualCyclicConnection)

private theorem actual_atlas_with_its_original_inputs :
    ExpectedSameSelectedSphereIsEquivariantWithItsActualCyclicConnection := by
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  exact the_actual_observed_countable_atlas_transports_its_same_selected_sphere_connection_by_the_deck
    m basisColor ν ell K₀ O U θ g₀ A J M E₀
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource

private theorem map_same_witness.{u} (α : Sort u) (old new : α → Prop)
    (carry : ∀ witness, old witness → new witness) :
    (∃ witness, old witness) → ∃ witness, new witness :=
  Exists.imp carry

private theorem map_left_conjunct (old new unchanged : Prop) (carry : old → new) :
    old ∧ unchanged → new ∧ unchanged :=
  And.imp_left carry

private theorem map_unchanged_conjuncts (unchanged : List Prop) (old new : Prop)
    (carry : old → new) : unchanged.foldr And old → unchanged.foldr And new := by
  induction unchanged with
  | nil => exact carry
  | cons _ _ ih => exact And.imp_right ih

private theorem map_bounded_branch (old new far : Prop) (carry : old → new) :
    old ∨ far → new ∨ far :=
  Or.imp_left carry

private theorem extend_original_atlas_at_its_selected_sphere
    (hOriginal : ExpectedSameSelectedSphereIsEquivariantWithItsActualCyclicConnection) :
    ExpectedWholeB2392 := by
  conv => whnf
  intro input1
  have hAtlas1 := @hOriginal input1
  clear hOriginal
  intro input2
  have hAtlas2 := @hAtlas1 input2
  clear hAtlas1
  intro selectedOrder
  have hAtlas3 := @hAtlas2 selectedOrder
  clear hAtlas2
  intro input4
  have hAtlas4 := @hAtlas3 input4
  clear hAtlas3
  intro input5
  have hAtlas5 := @hAtlas4 input5
  clear hAtlas4
  intro input6
  have hAtlas6 := @hAtlas5 input6
  clear hAtlas5
  intro input7
  have hAtlas7 := @hAtlas6 input7
  clear hAtlas6
  intro input8
  have hAtlas8 := @hAtlas7 input8
  clear hAtlas7
  intro input9
  have hAtlas9 := @hAtlas8 input9
  clear hAtlas8
  intro input10
  have hAtlas10 := @hAtlas9 input10
  clear hAtlas9
  intro input11
  have hAtlas11 := @hAtlas10 input11
  clear hAtlas10
  intro input12
  have hAtlas12 := @hAtlas11 input12
  clear hAtlas11
  intro input13
  have hAtlas13 := @hAtlas12 input13
  clear hAtlas12
  intro input14
  have hAtlas14 := @hAtlas13 input14
  clear hAtlas13
  conv => whnf
  intro input15
  have hAtlas15 := @hAtlas14 input15
  clear hAtlas14
  intro input16
  have hAtlas16 := @hAtlas15 input16
  clear hAtlas15
  intro input17
  have hAtlas17 := @hAtlas16 input17
  clear hAtlas16
  intro input18
  have hAtlas18 := @hAtlas17 input18
  clear hAtlas17
  intro input19
  have hAtlas19 := @hAtlas18 input19
  clear hAtlas18
  intro input20
  have hAtlas20 := @hAtlas19 input20
  clear hAtlas19
  intro input21
  have hAtlas21 := @hAtlas20 input21
  clear hAtlas20
  intro input22
  have hAtlas22 := @hAtlas21 input22
  clear hAtlas21
  intro input23
  have hAtlas23 := @hAtlas22 input23
  clear hAtlas22
  intro input24
  have hAtlas24 := @hAtlas23 input24
  clear hAtlas23
  intro input25
  have hAtlas25 := @hAtlas24 input25
  clear hAtlas24
  intro input26
  have hAtlas26 := @hAtlas25 input26
  clear hAtlas25
  intro input27
  have hAtlas27 := @hAtlas26 input27
  clear hAtlas26
  intro input28
  have hAtlas28 := @hAtlas27 input28
  clear hAtlas27
  intro input29
  have hAtlas29 := @hAtlas28 input29
  clear hAtlas28
  intro input30
  have hAtlas30 := @hAtlas29 input30
  clear hAtlas29
  intro input31
  have hAtlas31 := @hAtlas30 input31
  clear hAtlas30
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
  refine map_unchanged_conjuncts
    [type_of% (hAtlas40.1),
     type_of% (hAtlas40.2.1),
     type_of% (hAtlas40.2.2.1),
     type_of% (hAtlas40.2.2.2.1),
     type_of% (hAtlas40.2.2.2.2.1),
     type_of% (hAtlas40.2.2.2.2.2.1),
     type_of% (hAtlas40.2.2.2.2.2.2.1),
     type_of% (hAtlas40.2.2.2.2.2.2.2.1),
     type_of% (hAtlas40.2.2.2.2.2.2.2.2.1),
     type_of% (hAtlas40.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas40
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
  refine map_unchanged_conjuncts
    [type_of% (hAtlas55.1)] _ _ ?_ hAtlas55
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
    refine map_unchanged_conjuncts
      [type_of% (hAtlas64.1),
       type_of% (hAtlas64.2.1),
       type_of% (hAtlas64.2.2.1),
       type_of% (hAtlas64.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       type_of% (hAtlas64.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas64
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
    refine map_unchanged_conjuncts
      [type_of% (hAtlas78.1),
       type_of% (hAtlas78.2.1),
       type_of% (hAtlas78.2.2.1),
       type_of% (hAtlas78.2.2.2.1),
       type_of% (hAtlas78.2.2.2.2.1),
       type_of% (hAtlas78.2.2.2.2.2.1)] _ _ ?_ hAtlas78
    intro hAtlas79
    clear hAtlas78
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
      refine map_unchanged_conjuncts
        [type_of% (hAtlas93.1),
         type_of% (hAtlas93.2.1),
         type_of% (hAtlas93.2.2.1),
         type_of% (hAtlas93.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas93.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas93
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
      refine map_unchanged_conjuncts
        [type_of% (hAtlas97.1),
         type_of% (hAtlas97.2.1),
         type_of% (hAtlas97.2.2.1),
         type_of% (hAtlas97.2.2.2.1),
         type_of% (hAtlas97.2.2.2.2.1),
         type_of% (hAtlas97.2.2.2.2.2.1),
         type_of% (hAtlas97.2.2.2.2.2.2.1),
         type_of% (hAtlas97.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas97
      intro hAtlas98
      clear hAtlas97
      refine map_unchanged_conjuncts
        [type_of% (hAtlas98.1),
         type_of% (hAtlas98.2.1),
         type_of% (hAtlas98.2.2.1),
         type_of% (hAtlas98.2.2.2.1),
         type_of% (hAtlas98.2.2.2.2.1),
         type_of% (hAtlas98.2.2.2.2.2.1)] _ _ ?_ hAtlas98
      intro hAtlas99
      clear hAtlas98
      refine map_same_witness _ _ _ ?_ hAtlas99
      intro witness100 hAtlas100
      clear hAtlas99
      refine map_same_witness _ _ _ ?_ hAtlas100
      intro witness101 hAtlas101
      clear hAtlas100
      refine map_unchanged_conjuncts
        [type_of% (hAtlas101.1),
         type_of% (hAtlas101.2.1)] _ _ ?_ hAtlas101
      intro hAtlas102
      clear hAtlas101
      refine map_same_witness _ _ _ ?_ hAtlas102
      intro witness103 hAtlas103
      clear hAtlas102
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
      refine map_unchanged_conjuncts
        [type_of% (hAtlas107.1),
         type_of% (hAtlas107.2.1),
         type_of% (hAtlas107.2.2.1),
         type_of% (hAtlas107.2.2.2.1),
         type_of% (hAtlas107.2.2.2.2.1),
         type_of% (hAtlas107.2.2.2.2.2.1),
         type_of% (hAtlas107.2.2.2.2.2.2.1),
         type_of% (hAtlas107.2.2.2.2.2.2.2.1),
         type_of% (hAtlas107.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas107.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas107
      intro hAtlas108
      clear hAtlas107
      refine map_unchanged_conjuncts
        [type_of% (hAtlas108.1),
         type_of% (hAtlas108.2.1)] _ _ ?_ hAtlas108
      intro hAtlas109
      clear hAtlas108
      refine map_same_witness _ _ _ ?_ hAtlas109
      intro witness110 hAtlas110
      clear hAtlas109
      refine map_unchanged_conjuncts
        [type_of% (hAtlas110.1)] _ _ ?_ hAtlas110
      intro hAtlas111
      clear hAtlas110
      refine map_left_conjunct _ _ _ ?_ hAtlas111
      intro hAtlas112
      clear hAtlas111
      refine map_unchanged_conjuncts
        [type_of% (hAtlas112.1),
         type_of% (hAtlas112.2.1),
         type_of% (hAtlas112.2.2.1),
         type_of% (hAtlas112.2.2.2.1),
         type_of% (hAtlas112.2.2.2.2.1),
         type_of% (hAtlas112.2.2.2.2.2.1),
         type_of% (hAtlas112.2.2.2.2.2.2.1),
         type_of% (hAtlas112.2.2.2.2.2.2.2.1),
         type_of% (hAtlas112.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas112
      intro hAtlas113
      clear hAtlas112
      refine map_unchanged_conjuncts
        [type_of% (hAtlas113.1),
         type_of% (hAtlas113.2.1),
         type_of% (hAtlas113.2.2.1),
         type_of% (hAtlas113.2.2.2.1),
         type_of% (hAtlas113.2.2.2.2.1),
         type_of% (hAtlas113.2.2.2.2.2.1),
         type_of% (hAtlas113.2.2.2.2.2.2.1),
         type_of% (hAtlas113.2.2.2.2.2.2.2.1),
         type_of% (hAtlas113.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas113.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas113.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas113.2.2.2.2.2.2.2.2.2.2.2.1),
         type_of% (hAtlas113.2.2.2.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas113
      intro hAtlas114
      clear hAtlas113
      refine map_same_witness _ _ _ ?_ hAtlas114
      intro witness115 hAtlas115
      clear hAtlas114
      refine map_same_witness _ _ _ ?_ hAtlas115
      intro witness116 hAtlas116
      clear hAtlas115
      -- Continue from the original Fglobal binding.
      as_aux_lemma =>
        refine map_unchanged_conjuncts
          [type_of% (hAtlas116.1),
           type_of% (hAtlas116.2.1),
           type_of% (hAtlas116.2.2.1),
           type_of% (hAtlas116.2.2.2.1),
           type_of% (hAtlas116.2.2.2.2.1),
           type_of% (hAtlas116.2.2.2.2.2.1),
           type_of% (hAtlas116.2.2.2.2.2.2.1),
           type_of% (hAtlas116.2.2.2.2.2.2.2.1),
           type_of% (hAtlas116.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas116
        intro hAtlas117
        clear hAtlas116
        refine map_same_witness _ _ _ ?_ hAtlas117
        intro witness118 hAtlas118
        clear hAtlas117
        refine map_unchanged_conjuncts
          [type_of% (hAtlas118.1),
           type_of% (hAtlas118.2.1),
           type_of% (hAtlas118.2.2.1),
           type_of% (hAtlas118.2.2.2.1),
           type_of% (hAtlas118.2.2.2.2.1),
           type_of% (hAtlas118.2.2.2.2.2.1),
           type_of% (hAtlas118.2.2.2.2.2.2.1),
           type_of% (hAtlas118.2.2.2.2.2.2.2.1),
           type_of% (hAtlas118.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas118
        intro hAtlas119
        clear hAtlas118
        refine map_bounded_branch _ _ _ ?_ hAtlas119
        intro hAtlas120
        clear hAtlas119
        refine map_same_witness _ _ _ ?_ hAtlas120
        intro witness121 hAtlas121
        clear hAtlas120
        refine map_same_witness _ _ _ ?_ hAtlas121
        intro witness122 hAtlas122
        clear hAtlas121
        refine map_unchanged_conjuncts
          [type_of% (hAtlas122.1),
           type_of% (hAtlas122.2.1),
           type_of% (hAtlas122.2.2.1),
           type_of% (hAtlas122.2.2.2.1),
           type_of% (hAtlas122.2.2.2.2.1),
           type_of% (hAtlas122.2.2.2.2.2.1),
           type_of% (hAtlas122.2.2.2.2.2.2.1),
           type_of% (hAtlas122.2.2.2.2.2.2.2.1),
           type_of% (hAtlas122.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas122
        intro hAtlas123
        clear hAtlas122
        refine map_unchanged_conjuncts
          [type_of% (hAtlas123.1),
           type_of% (hAtlas123.2.1),
           type_of% (hAtlas123.2.2.1),
           type_of% (hAtlas123.2.2.2.1),
           type_of% (hAtlas123.2.2.2.2.1),
           type_of% (hAtlas123.2.2.2.2.2.1),
           type_of% (hAtlas123.2.2.2.2.2.2.1),
           type_of% (hAtlas123.2.2.2.2.2.2.2.1),
           type_of% (hAtlas123.2.2.2.2.2.2.2.2.1),
           type_of% (hAtlas123.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas123
        intro hAtlas124
        clear hAtlas123
        refine map_unchanged_conjuncts
          [type_of% (hAtlas124.1),
           type_of% (hAtlas124.2.1)] _ _ ?_ hAtlas124
        intro hAtlas125
        clear hAtlas124
        refine map_unchanged_conjuncts
          [type_of% (hAtlas125.1)] _ _ ?_ hAtlas125
        intro hAtlas126
        clear hAtlas125
        refine map_same_witness _ _ _ ?_ hAtlas126
        intro witness127 hAtlas127
        clear hAtlas126
        refine map_same_witness _ _ _ ?_ hAtlas127
        intro witness128 hAtlas128
        clear hAtlas127
        refine map_same_witness _ _ _ ?_ hAtlas128
        intro witness129 hAtlas129
        clear hAtlas128
        refine map_same_witness _ _ _ ?_ hAtlas129
        intro witness130 hAtlas130
        clear hAtlas129
        refine map_same_witness _ _ _ ?_ hAtlas130
        intro witness131 hAtlas131
        clear hAtlas130
        refine map_same_witness _ _ _ ?_ hAtlas131
        intro witness132 hAtlas132
        clear hAtlas131
        refine map_unchanged_conjuncts
          [type_of% (hAtlas132.1),
           type_of% (hAtlas132.2.1),
           type_of% (hAtlas132.2.2.1),
           type_of% (hAtlas132.2.2.2.1),
           type_of% (hAtlas132.2.2.2.2.1),
           type_of% (hAtlas132.2.2.2.2.2.1),
           type_of% (hAtlas132.2.2.2.2.2.2.1),
           type_of% (hAtlas132.2.2.2.2.2.2.2.1),
           type_of% (hAtlas132.2.2.2.2.2.2.2.2.1),
           type_of% (hAtlas132.2.2.2.2.2.2.2.2.2.1),
           type_of% (hAtlas132.2.2.2.2.2.2.2.2.2.2.1),
           type_of% (hAtlas132.2.2.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas132
        intro hAtlas133
        clear hAtlas132
        refine map_same_witness _ _ _ ?_ hAtlas133
        intro witness134 hAtlas134
        clear hAtlas133
        refine map_unchanged_conjuncts
          [type_of% (hAtlas134.1),
           type_of% (hAtlas134.2.1),
           type_of% (hAtlas134.2.2.1),
           type_of% (hAtlas134.2.2.2.1),
           type_of% (hAtlas134.2.2.2.2.1)] _ _ ?_ hAtlas134
        intro hAtlas135
        clear hAtlas134
        refine map_unchanged_conjuncts
          [type_of% (hAtlas135.1),
           type_of% (hAtlas135.2.1),
           type_of% (hAtlas135.2.2.1),
           type_of% (hAtlas135.2.2.2.1),
           type_of% (hAtlas135.2.2.2.2.1),
           type_of% (hAtlas135.2.2.2.2.2.1),
           type_of% (hAtlas135.2.2.2.2.2.2.1),
           type_of% (hAtlas135.2.2.2.2.2.2.2.1),
           type_of% (hAtlas135.2.2.2.2.2.2.2.2.1),
           type_of% (hAtlas135.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas135
        intro hAtlas136
        clear hAtlas135
        refine map_same_witness _ _ _ ?_ hAtlas136
        intro witness137 hAtlas137
        clear hAtlas136
        refine map_same_witness _ _ _ ?_ hAtlas137
        intro witness138 hAtlas138
        clear hAtlas137
        refine map_same_witness _ _ _ ?_ hAtlas138
        intro witness139 hAtlas139
        clear hAtlas138
        refine map_same_witness _ _ _ ?_ hAtlas139
        intro witness140 hAtlas140
        clear hAtlas139
        refine map_unchanged_conjuncts
          [type_of% (hAtlas140.1),
           type_of% (hAtlas140.2.1),
           type_of% (hAtlas140.2.2.1),
           type_of% (hAtlas140.2.2.2.1),
           type_of% (hAtlas140.2.2.2.2.1),
           type_of% (hAtlas140.2.2.2.2.2.1),
           type_of% (hAtlas140.2.2.2.2.2.2.1),
           type_of% (hAtlas140.2.2.2.2.2.2.2.1),
           type_of% (hAtlas140.2.2.2.2.2.2.2.2.1),
           type_of% (hAtlas140.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas140
        intro hAtlas141
        clear hAtlas140
        refine map_unchanged_conjuncts
          [type_of% (hAtlas141.1),
           type_of% (hAtlas141.2.1),
           type_of% (hAtlas141.2.2.1),
           type_of% (hAtlas141.2.2.2.1),
           type_of% (hAtlas141.2.2.2.2.1),
           type_of% (hAtlas141.2.2.2.2.2.1),
           type_of% (hAtlas141.2.2.2.2.2.2.1),
           type_of% (hAtlas141.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas141
        intro hAtlas142
        clear hAtlas141
        refine map_same_witness _ _ _ ?_ hAtlas142
        intro witness143 hAtlas143
        clear hAtlas142
        refine map_same_witness _ _ _ ?_ hAtlas143
        intro witness144 hAtlas144
        clear hAtlas143
        refine map_same_witness _ _ _ ?_ hAtlas144
        intro witness145 hAtlas145
        clear hAtlas144
        refine map_same_witness _ _ _ ?_ hAtlas145
        intro witness146 hAtlas146
        clear hAtlas145
        refine map_same_witness _ _ _ ?_ hAtlas146
        intro witness147 hAtlas147
        clear hAtlas146
        refine map_unchanged_conjuncts
          [type_of% (hAtlas147.1),
           type_of% (hAtlas147.2.1),
           type_of% (hAtlas147.2.2.1),
           type_of% (hAtlas147.2.2.2.1),
           type_of% (hAtlas147.2.2.2.2.1),
           type_of% (hAtlas147.2.2.2.2.2.1)] _ _ ?_ hAtlas147
        intro hAtlas148
        clear hAtlas147
        intro input149
        have hAtlas149 := @hAtlas148 input149
        clear hAtlas148
        intro input150
        have hAtlas150 := @hAtlas149 input150
        clear hAtlas149
        refine map_same_witness _ _ _ ?_ hAtlas150
        intro witness151 hAtlas151
        clear hAtlas150
        refine map_same_witness _ _ _ ?_ hAtlas151
        intro witness152 hAtlas152
        clear hAtlas151
        refine map_same_witness _ _ _ ?_ hAtlas152
        intro witness153 hAtlas153
        clear hAtlas152
        refine map_unchanged_conjuncts
          [type_of% (hAtlas153.1),
           type_of% (hAtlas153.2.1),
           type_of% (hAtlas153.2.2.1),
           type_of% (hAtlas153.2.2.2.1),
           type_of% (hAtlas153.2.2.2.2.1),
           type_of% (hAtlas153.2.2.2.2.2.1),
           type_of% (hAtlas153.2.2.2.2.2.2.1)] _ _ ?_ hAtlas153
        intro hAtlas154
        clear hAtlas153
        refine map_same_witness _ _ _ ?_ hAtlas154
        intro witness155 hAtlas155
        clear hAtlas154
        refine map_unchanged_conjuncts
          [type_of% (hAtlas155.1),
           type_of% (hAtlas155.2.1),
           type_of% (hAtlas155.2.2.1),
           type_of% (hAtlas155.2.2.2.1),
           type_of% (hAtlas155.2.2.2.2.1)] _ _ ?_ hAtlas155
        intro hAtlas156
        clear hAtlas155
        refine map_same_witness _ _ _ ?_ hAtlas156
        intro witness157 hAtlas157
        clear hAtlas156
        refine map_same_witness _ _ _ ?_ hAtlas157
        intro witness158 hAtlas158
        clear hAtlas157
        refine map_same_witness _ _ _ ?_ hAtlas158
        intro witness159 hAtlas159
        clear hAtlas158
        refine map_same_witness _ _ _ ?_ hAtlas159
        intro witness160 hAtlas160
        clear hAtlas159
        refine map_same_witness _ _ _ ?_ hAtlas160
        intro witness161 hAtlas161
        clear hAtlas160
        refine map_same_witness _ _ _ ?_ hAtlas161
        intro witness162 hAtlas162
        clear hAtlas161
        refine map_same_witness _ _ _ ?_ hAtlas162
        intro witness163 hAtlas163
        clear hAtlas162
        refine map_same_witness _ _ _ ?_ hAtlas163
        intro witness164 hAtlas164
        clear hAtlas163
        refine map_unchanged_conjuncts
          [type_of% (hAtlas164.1),
           type_of% (hAtlas164.2.1),
           type_of% (hAtlas164.2.2.1),
           type_of% (hAtlas164.2.2.2.1),
           type_of% (hAtlas164.2.2.2.2.1),
           type_of% (hAtlas164.2.2.2.2.2.1),
           type_of% (hAtlas164.2.2.2.2.2.2.1)] _ _ ?_ hAtlas164
        intro hAtlas165
        clear hAtlas164
        refine map_same_witness _ _ _ ?_ hAtlas165
        intro witness166 hAtlas166
        clear hAtlas165
        refine map_same_witness _ _ _ ?_ hAtlas166
        intro witness167 hAtlas167
        clear hAtlas166
        refine map_unchanged_conjuncts
          [type_of% (hAtlas167.1),
           type_of% (hAtlas167.2.1),
           type_of% (hAtlas167.2.2.1),
           type_of% (hAtlas167.2.2.2.1),
           type_of% (hAtlas167.2.2.2.2.1),
           type_of% (hAtlas167.2.2.2.2.2.1),
           type_of% (hAtlas167.2.2.2.2.2.2.1)] _ _ ?_ hAtlas167
        intro hAtlas168
        clear hAtlas167
        refine map_same_witness _ _ _ ?_ hAtlas168
        intro witness169 hAtlas169
        clear hAtlas168
        refine map_same_witness _ _ _ ?_ hAtlas169
        intro witness170 hAtlas170
        clear hAtlas169
        refine map_unchanged_conjuncts
          [type_of% (hAtlas170.1),
           type_of% (hAtlas170.2.1),
           type_of% (hAtlas170.2.2.1),
           type_of% (hAtlas170.2.2.2.1),
           type_of% (hAtlas170.2.2.2.2.1),
           type_of% (hAtlas170.2.2.2.2.2.1)] _ _ ?_ hAtlas170
        intro hAtlas171
        clear hAtlas170
        refine map_same_witness _ _ _ ?_ hAtlas171
        intro witness172 hAtlas172
        clear hAtlas171
        refine map_same_witness _ _ _ ?_ hAtlas172
        intro witness173 hAtlas173
        clear hAtlas172
        refine map_same_witness _ _ _ ?_ hAtlas173
        intro witness174 hAtlas174
        clear hAtlas173
        refine map_unchanged_conjuncts
          [type_of% (hAtlas174.1),
           type_of% (hAtlas174.2.1),
           type_of% (hAtlas174.2.2.1),
           type_of% (hAtlas174.2.2.2.1),
           type_of% (hAtlas174.2.2.2.2.1),
           type_of% (hAtlas174.2.2.2.2.2.1),
           type_of% (hAtlas174.2.2.2.2.2.2.1),
           type_of% (hAtlas174.2.2.2.2.2.2.2.1),
           type_of% (hAtlas174.2.2.2.2.2.2.2.2.1),
           type_of% (hAtlas174.2.2.2.2.2.2.2.2.2.1),
           type_of% (hAtlas174.2.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas174
        intro hAtlas175
        clear hAtlas174
        refine map_same_witness _ _ _ ?_ hAtlas175
        intro witness176 hAtlas176
        clear hAtlas175
        refine map_same_witness _ _ _ ?_ hAtlas176
        intro witness177 hAtlas177
        clear hAtlas176
        refine map_same_witness _ _ _ ?_ hAtlas177
        intro witness178 hAtlas178
        clear hAtlas177
        refine map_unchanged_conjuncts
          [type_of% (hAtlas178.1),
           type_of% (hAtlas178.2.1)] _ _ ?_ hAtlas178
        intro hAtlas179
        clear hAtlas178
        refine map_same_witness _ _ _ ?_ hAtlas179
        intro witness180 hAtlas180
        clear hAtlas179
        -- Continue from the original rcut binding.
        as_aux_lemma =>
          refine map_unchanged_conjuncts
            [type_of% (hAtlas180.1),
             type_of% (hAtlas180.2.1)] _ _ ?_ hAtlas180
          intro hAtlas181
          clear hAtlas180
          refine map_same_witness _ _ _ ?_ hAtlas181
          intro witness182 hAtlas182
          clear hAtlas181
          refine map_same_witness _ _ _ ?_ hAtlas182
          intro witness183 hAtlas183
          clear hAtlas182
          refine map_unchanged_conjuncts
            [type_of% (hAtlas183.1),
             type_of% (hAtlas183.2.1),
             type_of% (hAtlas183.2.2.1),
             type_of% (hAtlas183.2.2.2.1),
             type_of% (hAtlas183.2.2.2.2.1),
             type_of% (hAtlas183.2.2.2.2.2.1),
             type_of% (hAtlas183.2.2.2.2.2.2.1)] _ _ ?_ hAtlas183
          intro hAtlas184
          clear hAtlas183
          refine map_same_witness _ _ _ ?_ hAtlas184
          intro witness185 hAtlas185
          clear hAtlas184
          refine map_same_witness _ _ _ ?_ hAtlas185
          intro witness186 hAtlas186
          clear hAtlas185
          refine map_same_witness _ _ _ ?_ hAtlas186
          intro witness187 hAtlas187
          clear hAtlas186
          refine map_unchanged_conjuncts
            [type_of% (hAtlas187.1)] _ _ ?_ hAtlas187
          intro hAtlas188
          clear hAtlas187
          refine map_unchanged_conjuncts
            [type_of% (hAtlas188.1),
             type_of% (hAtlas188.2.1),
             type_of% (hAtlas188.2.2.1),
             type_of% (hAtlas188.2.2.2.1),
             type_of% (hAtlas188.2.2.2.2.1),
             type_of% (hAtlas188.2.2.2.2.2.1),
             type_of% (hAtlas188.2.2.2.2.2.2.1)] _ _ ?_ hAtlas188
          intro hAtlas189
          clear hAtlas188
          refine map_same_witness _ _ _ ?_ hAtlas189
          intro witness190 hAtlas190
          clear hAtlas189
          refine map_same_witness _ _ _ ?_ hAtlas190
          intro witness191 hAtlas191
          clear hAtlas190
          refine map_same_witness _ _ _ ?_ hAtlas191
          intro witness192 hAtlas192
          clear hAtlas191
          refine map_same_witness _ _ _ ?_ hAtlas192
          intro witness193 hAtlas193
          clear hAtlas192
          refine map_same_witness _ _ _ ?_ hAtlas193
          intro witness194 hAtlas194
          clear hAtlas193
          refine map_same_witness _ _ _ ?_ hAtlas194
          intro witness195 hAtlas195
          clear hAtlas194
          refine map_same_witness _ _ _ ?_ hAtlas195
          intro witness196 hAtlas196
          clear hAtlas195
          refine map_same_witness _ _ _ ?_ hAtlas196
          intro witness197 hAtlas197
          clear hAtlas196
          refine map_same_witness _ _ _ ?_ hAtlas197
          intro witness198 hAtlas198
          clear hAtlas197
          refine map_same_witness _ _ _ ?_ hAtlas198
          intro witness199 hAtlas199
          clear hAtlas198
          refine map_same_witness _ _ _ ?_ hAtlas199
          intro witness200 hAtlas200
          clear hAtlas199
          refine map_same_witness _ _ _ ?_ hAtlas200
          intro witness201 hAtlas201
          clear hAtlas200
          refine map_same_witness _ _ _ ?_ hAtlas201
          intro witness202 hAtlas202
          clear hAtlas201
          refine map_same_witness _ _ _ ?_ hAtlas202
          intro witness203 hAtlas203
          clear hAtlas202
          refine map_same_witness _ _ _ ?_ hAtlas203
          intro witness204 hAtlas204
          clear hAtlas203
          refine map_unchanged_conjuncts
            [type_of% (hAtlas204.1),
             type_of% (hAtlas204.2.1),
             type_of% (hAtlas204.2.2.1),
             type_of% (hAtlas204.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas204.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas204
          intro hAtlas205
          clear hAtlas204
          intro input206
          have hAtlas206 := @hAtlas205 input206
          clear hAtlas205
          intro input207
          have hAtlas207 := @hAtlas206 input207
          clear hAtlas206
          refine map_same_witness _ _ _ ?_ hAtlas207
          intro witness208 hAtlas208
          clear hAtlas207
          refine map_same_witness _ _ _ ?_ hAtlas208
          intro witness209 hAtlas209
          clear hAtlas208
          refine map_unchanged_conjuncts
            [type_of% (hAtlas209.1),
             type_of% (hAtlas209.2.1),
             type_of% (hAtlas209.2.2.1),
             type_of% (hAtlas209.2.2.2.1)] _ _ ?_ hAtlas209
          intro hAtlas210
          clear hAtlas209
          intro input211
          have hAtlas211 := @hAtlas210 input211
          clear hAtlas210
          intro input212
          have hAtlas212 := @hAtlas211 input212
          clear hAtlas211
          refine map_same_witness _ _ _ ?_ hAtlas212
          intro witness213 hAtlas213
          clear hAtlas212
          refine map_same_witness _ _ _ ?_ hAtlas213
          intro witness214 hAtlas214
          clear hAtlas213
          refine map_same_witness _ _ _ ?_ hAtlas214
          intro witness215 hAtlas215
          clear hAtlas214
          refine map_same_witness _ _ _ ?_ hAtlas215
          intro witness216 hAtlas216
          clear hAtlas215
          refine map_same_witness _ _ _ ?_ hAtlas216
          intro witness217 hAtlas217
          clear hAtlas216
          refine map_same_witness _ _ _ ?_ hAtlas217
          intro witness218 hAtlas218
          clear hAtlas217
          refine map_unchanged_conjuncts
            [type_of% (hAtlas218.1),
             type_of% (hAtlas218.2.1),
             type_of% (hAtlas218.2.2.1)] _ _ ?_ hAtlas218
          intro hAtlas219
          clear hAtlas218
          refine map_same_witness _ _ _ ?_ hAtlas219
          intro witness220 hAtlas220
          clear hAtlas219
          refine map_same_witness _ _ _ ?_ hAtlas220
          intro witness221 hAtlas221
          clear hAtlas220
          refine map_same_witness _ _ _ ?_ hAtlas221
          intro witness222 hAtlas222
          clear hAtlas221
          refine map_unchanged_conjuncts
            [type_of% (hAtlas222.1),
             type_of% (hAtlas222.2.1),
             type_of% (hAtlas222.2.2.1),
             type_of% (hAtlas222.2.2.2.1),
             type_of% (hAtlas222.2.2.2.2.1),
             type_of% (hAtlas222.2.2.2.2.2.1),
             type_of% (hAtlas222.2.2.2.2.2.2.1),
             type_of% (hAtlas222.2.2.2.2.2.2.2.1),
             type_of% (hAtlas222.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas222.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas222.2.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas222.2.2.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas222
          intro hAtlas223
          clear hAtlas222
          intro input224
          have hAtlas224 := @hAtlas223 input224
          clear hAtlas223
          refine map_unchanged_conjuncts
            [type_of% (hAtlas224.1),
             type_of% (hAtlas224.2.1)] _ _ ?_ hAtlas224
          intro hAtlas225
          clear hAtlas224
          refine map_same_witness _ _ _ ?_ hAtlas225
          intro witness226 hAtlas226
          clear hAtlas225
          refine map_unchanged_conjuncts
            [type_of% (hAtlas226.1),
             type_of% (hAtlas226.2.1),
             type_of% (hAtlas226.2.2.1),
             type_of% (hAtlas226.2.2.2.1)] _ _ ?_ hAtlas226
          intro hAtlas227
          clear hAtlas226
          refine map_same_witness _ _ _ ?_ hAtlas227
          intro witness228 hAtlas228
          clear hAtlas227
          refine map_same_witness _ _ _ ?_ hAtlas228
          intro witness229 hAtlas229
          clear hAtlas228
          refine map_same_witness _ _ _ ?_ hAtlas229
          intro witness230 hAtlas230
          clear hAtlas229
          refine map_unchanged_conjuncts
            [type_of% (hAtlas230.1),
             type_of% (hAtlas230.2.1),
             type_of% (hAtlas230.2.2.1)] _ _ ?_ hAtlas230
          intro hAtlas231
          clear hAtlas230
          refine map_same_witness _ _ _ ?_ hAtlas231
          intro witness232 hAtlas232
          clear hAtlas231
          refine map_same_witness _ _ _ ?_ hAtlas232
          intro witness233 hAtlas233
          clear hAtlas232
          refine map_unchanged_conjuncts
            [type_of% (hAtlas233.1),
             type_of% (hAtlas233.2.1),
             type_of% (hAtlas233.2.2.1),
             type_of% (hAtlas233.2.2.2.1),
             type_of% (hAtlas233.2.2.2.2.1),
             type_of% (hAtlas233.2.2.2.2.2.1),
             type_of% (hAtlas233.2.2.2.2.2.2.1),
             type_of% (hAtlas233.2.2.2.2.2.2.2.1),
             type_of% (hAtlas233.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas233.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas233
          intro hAtlas234
          clear hAtlas233
          refine map_unchanged_conjuncts
            [type_of% (hAtlas234.1),
             type_of% (hAtlas234.2.1),
             type_of% (hAtlas234.2.2.1)] _ _ ?_ hAtlas234
          intro hAtlas235
          clear hAtlas234
          refine map_unchanged_conjuncts
            [type_of% (hAtlas235.1),
             type_of% (hAtlas235.2.1),
             type_of% (hAtlas235.2.2.1),
             type_of% (hAtlas235.2.2.2.1),
             type_of% (hAtlas235.2.2.2.2.1),
             type_of% (hAtlas235.2.2.2.2.2.1),
             type_of% (hAtlas235.2.2.2.2.2.2.1),
             type_of% (hAtlas235.2.2.2.2.2.2.2.1),
             type_of% (hAtlas235.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas235.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas235.2.2.2.2.2.2.2.2.2.2.1),
             type_of% (hAtlas235.2.2.2.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas235
          intro hAtlas236
          clear hAtlas235
          refine map_unchanged_conjuncts
            [type_of% (hAtlas236.1),
             type_of% (hAtlas236.2.1)] _ _ ?_ hAtlas236
          intro hAtlas237
          clear hAtlas236
          refine map_same_witness _ _ _ ?_ hAtlas237
          intro witness238 hAtlas238
          clear hAtlas237
          refine map_same_witness _ _ _ ?_ hAtlas238
          intro witness239 hAtlas239
          clear hAtlas238
          refine map_unchanged_conjuncts
            [type_of% (hAtlas239.1),
             type_of% (hAtlas239.2.1),
             type_of% (hAtlas239.2.2.1),
             type_of% (hAtlas239.2.2.2.1),
             type_of% (hAtlas239.2.2.2.2.1),
             type_of% (hAtlas239.2.2.2.2.2.1),
             type_of% (hAtlas239.2.2.2.2.2.2.1),
             type_of% (hAtlas239.2.2.2.2.2.2.2.1),
             type_of% (hAtlas239.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas239
          intro hAtlas240
          clear hAtlas239
          -- Continue from the original Sphere4 binding.
          as_aux_lemma =>
            refine map_same_witness _ _ _ ?_ hAtlas240
            intro witness241 hAtlas241
            clear hAtlas240
            refine map_unchanged_conjuncts
              [type_of% (hAtlas241.1),
               type_of% (hAtlas241.2.1),
               type_of% (hAtlas241.2.2.1),
               type_of% (hAtlas241.2.2.2.1)] _ _ ?_ hAtlas241
            intro hAtlas242
            clear hAtlas241
            refine map_same_witness _ _ _ ?_ hAtlas242
            intro witness243 hAtlas243
            clear hAtlas242
            refine map_same_witness _ _ _ ?_ hAtlas243
            intro witness244 hAtlas244
            clear hAtlas243
            refine map_unchanged_conjuncts
              [type_of% (hAtlas244.1),
               type_of% (hAtlas244.2.1),
               type_of% (hAtlas244.2.2.1),
               type_of% (hAtlas244.2.2.2.1)] _ _ ?_ hAtlas244
            intro hAtlas245
            clear hAtlas244
            refine map_same_witness _ _ _ ?_ hAtlas245
            intro selectedBundle hAtlas246
            clear hAtlas245
            refine map_unchanged_conjuncts
              [type_of% (hAtlas246.1),
               type_of% (hAtlas246.2.1),
               type_of% (hAtlas246.2.2.1),
               type_of% (hAtlas246.2.2.2.1),
               type_of% (hAtlas246.2.2.2.2.1),
               type_of% (hAtlas246.2.2.2.2.2.1),
               type_of% (hAtlas246.2.2.2.2.2.2.1),
               type_of% (hAtlas246.2.2.2.2.2.2.2.1),
               type_of% (hAtlas246.2.2.2.2.2.2.2.2.1)] _ _ ?_ hAtlas246
            intro hAtlas247
            clear hAtlas246
            refine map_same_witness _ _ _ ?_ hAtlas247
            intro witness248 hAtlas248
            clear hAtlas247
            refine map_same_witness _ _ _ ?_ hAtlas248
            intro witness249 hAtlas249
            clear hAtlas248
            refine map_same_witness _ _ _ ?_ hAtlas249
            intro witness250 hAtlas250
            clear hAtlas249
            refine map_unchanged_conjuncts
              [type_of% (hAtlas250.1),
               type_of% (hAtlas250.2.1),
               type_of% (hAtlas250.2.2.1),
               type_of% (hAtlas250.2.2.2.1)] _ _ ?_ hAtlas250
            intro hAtlas251
            clear hAtlas250
            obtain ⟨hMoveOne, hMoveMul, hMoveSmooth, hMoveAxis, hMovesChart, hMoveCoord, hMoveIndex,
              hMoveGauge, read, lift, hRead, hReadLift, hTotalOne, hTotalMul, hTotalSmooth, hDetLift,
              hAngle, hPower, hCovariance, hQuotientAndClutch⟩ := hAtlas251
            refine ⟨hMoveOne, hMoveMul, hMoveSmooth, hMoveAxis, hMovesChart, hMoveCoord, hMoveIndex,
              hMoveGauge, read, lift, hRead, hReadLift, hTotalOne, hTotalMul, hTotalSmooth, hDetLift,
              hAngle, hPower, hCovariance, ?_, hQuotientAndClutch⟩
            intro hν
            exact the_actual_selected_sphere_lift_supplies_its_same_twisted_endpoint selectedBundle selectedOrder hν hMoveOne hMoveMul
              lift hTotalOne hTotalMul hTotalSmooth


/-- This uses the original atlas data and adds the twisted lift on its very same sphere. -/
theorem the_same_original_observed_countable_atlas_supplies_its_same_actual_twisted_spin_generator :
    ExpectedWholeB2392 :=
  extend_original_atlas_at_its_selected_sphere actual_atlas_with_its_original_inputs

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSuppliesItsSameActualTwistedSpinGenerator

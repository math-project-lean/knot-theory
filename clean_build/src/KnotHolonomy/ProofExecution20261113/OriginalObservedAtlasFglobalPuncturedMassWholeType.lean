import KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalSuffixReadsItsActualPhysicalQuotientGap
import KnotHolonomy.ProofExecution20261113.OriginalRadialAtlasSuppliesItsActualPuncturedMass
import KnotHolonomy.ProofExecution20261113.OriginalObservedCutoffReadsItsActualPuncturedWindows

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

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

open S4StereographicMetric (S4 E5)
universe v

private abbrev protectedObservedWindow
    (U : Set E4) (raw e q : ℕ → E4 → ℝ) (fEnergy : E4 → ℝ)
    (index : ℕ → ℕ) (ψ : ℕ → E4 → E4) : Prop :=
  let rawObs := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw n)
  let cutObs := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e n)
  (∀ n, Integrable (q n) (volume : Measure E4)) ∧
  (∀ n x, 0 ≤ q n x) ∧
  (∀ n (Q : Set E4), MeasurableSet Q →
    (∫ x in Q, q n x) = ∫ x in ψ n '' Q, e (index n) x) ∧
  let total := ∫ x, fEnergy x ∂(volume : Measure E4)
  ∃ Rwin : ℝ, 1 < Rwin ∧
    ∀ (P : Finset E4), ∃ δ : ℝ, 0 < δ ∧
      let W := Metric.closedBall (0 : E4) Rwin \ ⋃ p ∈ P, Metric.ball p δ
      IsCompact W ∧ MeasurableSet W ∧
      total / 2 < (∫ x in W, fEnergy x) ∧
      (∀ n, MeasurableSet (ψ n '' W)) ∧
      ∀ (pseq : E4 → ℕ → E4) (hole : E4 → ℕ → ℝ),
        (∀ p ∈ P, Tendsto (pseq p) atTop (𝓝 p)) →
        (∀ p ∈ P, Tendsto (hole p) atTop (𝓝 0)) →
        ∀ᶠ n in atTop,
          (∀ p ∈ P, Disjoint W (Metric.closedBall (pseq p n) (hole p n))) ∧
          total / 2 ≤ (∫ x in W, q n x) ∧
          ENNReal.ofReal (total / 2) ≤ cutObs (index n) (ψ n '' W) ∧
          ψ n '' W ⊆ U ∧
          rawObs (index n) (ψ n '' W) = cutObs (index n) (ψ n '' W) ∧
          (∫ x in ψ n '' W, raw (index n) x) = (∫ x in ψ n '' W, e (index n) x)

set_option linter.unusedVariables false in
abbrev fglobalSuffixWithActualPuncturedMass
  (m : ℕ)
  (basisColor :
    OrthonormalBasis (Fin m) ℝ
      KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
  (selectedOrder selectedWeight : ℕ) [selectedNeZero : NeZero selectedOrder]
  (U₀ : Set E4)
  (K₀ : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
  (θ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
  (g₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
  (A :
    ℕ →
      Fin 4 →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
  (J :
    ℕ →
      Fin 4 →
        Fin 4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
  (E₀ : ℝ)
      (witness32 :
      Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2))
    (input42 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness57 : ℕ → ℕ) (witness59 : ℕ) (witness61 : ℝ)
    (witness63 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness64 : ℕ → ℝ) (input67 : ℝ)
    (witness71 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness72 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        ℕ)
    (witness75 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        ℕ →
          KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
            witness32)
    (witness76 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
    (witness80 : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness81 : ℕ)
    (witness83 :
      ↑↑witness80 →
        ℕ →
          KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
            witness32)
    (witness84 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness85 : witness84 ∈ witness80) (witness86 witness87 : ℕ → ℕ)
    (witness90 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
    (witness95 : ℕ → ℕ)
    (witness97 :
      Option
          (ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder) →
        KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombLimit
          (Metric.closedBall 0 (3 / 16)) m)
    (witness103 : ℕ → ℕ)
    (witness106 :
      Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) ×
          Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
    (witness110 :
      KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
        Option
          (ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder))
    (witness115 :
      Option
          (ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder) →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          ↥KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
    (witness116 :
      Fin 4 →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let e := fun n =>
    KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.nativeCutoffEnergyDensity
      K₀ θ g₀ (A n) (J n)
  let rawObservedField := fun n => nativeObservedEnergyDensity g₀ (A n) (J n)
  let ν := selectedOrder
  let ell := selectedWeight
  let XAtlas := witness32
  let x₀ := input42
  let s₀ := witness57
  let N := witness59
  let α := witness61
  let y := witness63
  let ρ := witness64
  let baseIndex := fun n => s₀ (n + N)
  let baseMap := fun n (x : E4) => y n + ρ n • x
  let baseEnergy := fun n x => (ρ n)^4 * e (baseIndex n) (baseMap n x)
  let r := input67
  let I := ℕ × DeckGroup ν
  let K := Metric.closedBall (0 : E4) (3 / 16)
  let P := Metric.closedBall (0 : E4) (1 / 8)
  let z := witness71
  let N := witness72
  let s := witness75
  let v := witness76
  let centers := witness80
  let offset := witness81
  let sAtlas := witness83
  let c₀ := witness84
  let hc₀ := witness85
  let t₀ := witness86
  let r₀ := witness87
  let v₀ := witness90
  let i₀ : (↑centers : Set E4) := ⟨c₀, hc₀⟩
  let startAll := fun i : Option I => i.elim offset N
  let stageAll := fun i : Option I => i.elim (sAtlas i₀) s
  let centerAll := fun i : Option I => i.elim c₀ z
  let t := fun n => t₀ (r₀ n) + offset
  let r₁ := witness95
  let L := witness97
  let g := t ∘ r₁
  let T := fun i j (x : E4) => r⁻¹ • (centerAll i - centerAll j) + x
  let Uloc := Metric.ball (0 : E4) (1 / 8)
  let W := fun ij : Option I × Option I => Uloc ∩ T ij.1 ij.2 ⁻¹' Uloc
  let stored := fun i n => stageAll i (g n - startAll i)
  let u := fun i n => (stored i n).aGauge
  let a := fun i n k (x : E4) => ((stored i n).a k).val.1 x
  let J := fun i n l k (x : E4) => ((stored i n).a k).val.2 l x
  let ψ := fun n i (x : E4) => baseMap n (centerAll i) + (ρ n * r) • x
  let r₂ := witness103
  let H := witness106
  let aLim := fun i => nativeLimitValue basisColor (L i)
  let ι := Option I
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
  let I := 𝓘(ℝ, E)
  let s := fun (_ : ι) => r
  let f := fun (i : ι) (x : E4) => centerAll i + s i • x
  let p := fun (i : ι) (y : E4) => (s i)⁻¹ • (y - centerAll i)
  let Uphys := fun i => f i '' Uloc
  let h := fun (i j : ι) x => H (i, j) (p i x)
  let C := aLim
  let B := fun i k y => (s i)⁻¹ • C i k (p i y)
  let indexAt := witness110
  let Jcl := fun i d k => derivativeRow (C i k) d
  let Fcl := fun i x => curvatureRow (fun k => C i k x) (fun d k => Jcl i d k x)
  let Fv := fun i y k l => (s i)⁻¹ ^ 2 • Fcl i (p i y) k l
  let Bp := fun i k y => matrixRead (B i k y)
  let Fp := fun i => nativeMatrixCurvature (Bp i)
    (fun d k => derivativeRow (Bp i k) d)
  let fEnergy := fun y => coordinateTwoSquare (Fv (indexAt y) y)
  let q := fun n => baseEnergy (g (r₂ n))
  let observedWindowIndex := fun n => baseIndex (g (r₂ n))
  let observedWindowMap := fun n => baseMap (g (r₂ n))
  let Gu := witness115
  let Av := witness116
   let Am := fun k x => matrixRead (Av k x)
   let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
   let Fglobal := fun y k l => actualAd ((Gu (indexAt y) y)⁻¹) (Fv (indexAt y) y k l)
   Gu (indexAt 0) 0 = 1 ∧
   (∀ i, ContDiffOn ℝ ∞ (fun x => (Gu i x : Matrix2)) (Uphys i)) ∧
   (∀ i j x, x ∈ Uphys i → x ∈ Uphys j →
     (Gu i x : Matrix2) = h i j x * (Gu j x : Matrix2)) ∧
   (∀ k, ContDiff ℝ ∞ (Av k)) ∧
   (∀ i y, y ∈ Uphys i → ∀ k,
     Am k y = (((Gu i y)⁻¹ : SU2) : Matrix2) *
       (Bp i k y * (Gu i y : Matrix2) +
         derivativeRow (fun z => (Gu i z : Matrix2)) k y)) ∧
   (∀ i y, y ∈ Uphys i → ∀ k l,
     Fglobal y k l = actualAd ((Gu i y)⁻¹) (Fv i y k l)) ∧
   (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧
     Fglobal y k l = -Fglobal y l k) ∧
     ∀ p : Fin 6, Fglobal y (pairFirst p) (pairSecond p) +
     Fglobal y (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0) ∧
   (∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y) ∧
   Integrable (fun y => coordinateTwoSquare (Fglobal y)) (volume : Measure E4) ∧
  (let seq := fun n => g (r₂ n)
   let yseq := y ∘ seq
   let rseq := ρ ∘ seq
   let ψdeck := fun n (x : E4) => yseq n + rseq n • x
   let zAxis := fun n => x₀ + ASDGeometry.tangentialProjection (yseq n - x₀)
   let off := fun n => (rseq n)⁻¹ • (yseq n - zAxis n)
   let normRatio := fun n => ‖ASDGeometry.normalProjection (yseq n - x₀)‖ / rseq n
   let τdeck := actualFiniteDeckLift ν ell
   ∃ Odeck : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4,
     let Ddeck := fun h (x : E4) => x₀ + Odeck h (x - x₀)
     let Tdeck := fun n h (x : E4) => Odeck h (x + off n) - off n
     let orbit := fun (R : ℝ) n (h : DeckGroup ν) =>
       Tdeck n h '' Metric.closedBall (0 : E4) R
     (∀ k : ℤ, ∀ x : E4, Odeck (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
     (∀ k : ℤ, τdeck (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) ∧
     τdeck 1 = 1 ∧ (∀ h j, τdeck (h * j) = τdeck h * τdeck j) ∧
     (∀ n h x, ψdeck n (Tdeck n h x) = Ddeck h (ψdeck n x)) ∧
     (∀ n x, Tdeck n 1 x = x) ∧
     (∀ n h j x, Tdeck n (h * j) x = Tdeck n h (Tdeck n j x)) ∧
     (∀ n h, Isometry (Tdeck n h) ∧ Function.Surjective (Tdeck n h) ∧
       MeasurePreserving (Tdeck n h) (volume : Measure E4) (volume : Measure E4)) ∧
     (∀ h (K : Set E4), IsCompact K → ∀ᶠ n in atTop,
       (fun x => q n (Tdeck n h x)) =ᵐ[(volume : Measure E4).restrict K] q n) ∧
     ((∃ (sub : ℕ → ℕ) (b : E4),
       let Tlim := fun (h : DeckGroup ν) (x : E4) => Odeck h (x + b) - b
       StrictMono sub ∧ Tendsto (off ∘ sub) atTop (𝓝 b) ∧
       (∀ x, Tlim 1 x = x) ∧
       (∀ h j x, Tlim (h * j) x = Tlim h (Tlim j x)) ∧
       (∀ h, TendstoUniformly (fun n => Tdeck (sub n) h) (Tlim h) atTop) ∧
       (∀ h, MeasurePreserving (Tlim h) (volume : Measure E4) (volume : Measure E4)) ∧
       (∀ h x, fEnergy (Tlim h x) = fEnergy x) ∧
       (∀ h (S : Set E4), MeasurableSet S →
         (∫ x in Tlim h '' S, fEnergy x) = (∫ x in S, fEnergy x)) ∧
       (let axisMap := fun n (x : E4) => zAxis (sub n) + rseq (sub n) • x
        let qAxis := fun n (x : E4) => q (sub n) (x - off (sub n))
        let fAxis := fun (x : E4) => fEnergy (x - b)
        (∀ n, ASDGeometry.normalProjection (zAxis n - x₀) = 0) ∧
        (∀ n, ASDGeometry.tangentialProjection (off n) = 0) ∧
        ASDGeometry.tangentialProjection b = 0 ∧
        (∀ n x, axisMap n x = ψdeck (sub n) (x - off (sub n))) ∧
        (∀ n h x, axisMap n (Odeck h x) = Ddeck h (axisMap n x)) ∧
        (∀ n x, qAxis n x = (rseq (sub n)) ^ 4 *
          e (baseIndex (seq (sub n))) (axisMap n x)) ∧
        (∀ n, Integrable (qAxis n) (volume : Measure E4) ∧
          (∫ x, qAxis n x ∂(volume : Measure E4)) =
            (∫ x, q (sub n) x ∂(volume : Measure E4))) ∧
        (∀ (S : Set E4), IsCompact S →
          Tendsto (fun n => ∫ x in S, ‖qAxis n x - fAxis x‖ ∂(volume : Measure E4))
            atTop (𝓝 0)) ∧
        (∀ h (S : Set E4), IsCompact S → ∀ᶠ n in atTop,
          (fun x => qAxis n (Odeck h x)) =ᵐ[(volume : Measure E4).restrict S] qAxis n) ∧
        Continuous fAxis ∧ (∀ x, 0 ≤ fAxis x) ∧
        Integrable fAxis (volume : Measure E4) ∧
        (∀ h x, fAxis (Odeck h x) = fAxis x) ∧
        (∀ h (S : Set E4), MeasurableSet S →
          (∫ x in Odeck h '' S, fAxis x) = (∫ x in S, fAxis x)) ∧
        (∀ n, (∫ x in Metric.closedBall (off (sub n)) 1, qAxis n x) = α) ∧
        (∫ x in Metric.closedBall b 1, fAxis x) = α ∧
        (∫ x, fAxis x ∂(volume : Measure E4)) =
          (∫ x, fEnergy x ∂(volume : Measure E4))) ∧
       (let idx := fun n => r₂ (sub n)
        let move := fun n (d : DeckGroup ν) (i j : ι) (x : E4) =>
          p j (Tdeck (sub n) d (f i x))
        let moveLim := fun (d : DeckGroup ν) (i j : ι) (x : E4) =>
          p j (Tlim d (f i x))
        let Wlim := fun (d : DeckGroup ν) (i j : ι) =>
          Uloc ∩ (moveLim d i j) ⁻¹' Uloc
        let liftStage := fun n (d : DeckGroup ν) (i j : ι) (x : E4) =>
          u j (idx n) (move n d i j x) * τdeck d * (u i (idx n) x)⁻¹
        (∀ n d i j x, f j (move n d i j x) = Tdeck (sub n) d (f i x)) ∧
        (∀ n d i j x, ψ (seq (sub n)) j (move n d i j x) =
          Ddeck d (ψ (seq (sub n)) i x)) ∧
        (∀ n i j x, move n 1 i j x = T i j x) ∧
        (∀ n d d' i j k x, move n d' j k (move n d i j x) =
          move n (d' * d) i k x) ∧
        (∀ d i j, TendstoUniformly (fun n => move n d i j) (moveLim d i j) atTop) ∧
        (∀ d i j, IsOpen (Wlim d i j)) ∧
        (∀ d i j (S : Set E4), IsCompact S → S ⊆ Wlim d i j →
          ∀ᶠ n in atTop, MapsTo (move n d i j) S Uloc) ∧
        (∀ i j : ι, ∀ᶠ n in atTop,
          startAll i ≤ seq (sub n) ∧ startAll j ≤ seq (sub n)) ∧
        (∀ n i j x, (liftStage n 1 i j x : Matrix2) =
          (overlapGaugeValue (u i (idx n)) (u j (idx n) ∘ T i j) x)ᴴ) ∧
        (∀ n d d' i j k x,
          liftStage n d' j k (move n d i j x) * liftStage n d i j x =
            liftStage n (d' * d) i k x) ∧
        (let vAll := fun (i : ι) => i.elim v₀ v
         let w := fun n (i : ι) => vAll i (seq (sub n) - startAll i)
         let rows := fun (d : DeckGroup ν) (l k : Fin 4) =>
           (Odeck d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
         let input := fun n (i : ι) (k : Fin 4) (x : E4) =>
           (rseq (sub n) * r) •
             A (baseIndex (seq (sub n))) k (ψ (seq (sub n)) i x)
         let pulledGauge := fun n d i j x =>
           u j (idx n) (move n d i j x) * τdeck d
         let pulledA := fun n d i j k (x : E4) =>
           ∑ l : Fin 4, rows d l k • a j (idx n) l (move n d i j x)
         let pulledD := fun n d i j k (x : E4) =>
           (∑ l : Fin 4, rows d l k • (w n j).2.1 l (move n d i j x)) *
             (τdeck d : Matrix2)
         (∀ n i, weakMatrixSecond (w n i)) ∧
         (∀ d i j (S : Set E4), IsCompact S → S ⊆ Wlim d i j →
           ∀ᶠ n in atTop, ∀ᵐ x ∂((volume : Measure E4).restrict S),
             (w n i).1 x = (u i (idx n) x : Matrix2) ∧
             (w n j).1 (move n d i j x) = (u j (idx n) (move n d i j x) : Matrix2) ∧
             (∀ k, input n i k x =
               ∑ l : Fin 4, rows d l k •
                 actualAd (τdeck d)⁻¹ (input n j l (move n d i j x))) ∧
             (∀ k, (w n i).2.1 k x =
               (u i (idx n) x : Matrix2) * matrixRead (input n i k x) -
               matrixRead (a i (idx n) k x) * (u i (idx n) x : Matrix2)) ∧
             (∀ k, pulledD n d i j k x =
               (pulledGauge n d i j x : Matrix2) * matrixRead (input n i k x) -
               matrixRead (pulledA n d i j k x) * (pulledGauge n d i j x : Matrix2))) ∧
         (let fibreStage := fun n d i j x => (liftStage n d i j x : Matrix2)
          let pulledJ := fun n d i j l k (x : E4) =>
            ∑ t : Fin 4, ∑ s : Fin 4, (rows d t l * rows d s k) •
              J j (idx n) t s (move n d i j x)
          let D := fun n d i j =>
            overlapRelativeRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
          let Q := fun n d i j =>
            overlapRelativeSecondRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
              (pulledJ n d i j) (J i (idx n))
          (∀ d i j, ∃ C : ℝ, 0 ≤ C ∧
            ∀ W₀ : Set E4, IsOpen W₀ → IsCompact (closure W₀) →
              closure W₀ ⊆ Wlim d i j → ∀ᶠ n in atTop,
              let μ₀ := (volume : Measure E4).restrict W₀
              MatrixOverlapJet W₀ (fibreStage n d i j) (D n d i j) (Q n d i j) ∧
              (eLpNorm (fibreStage n d i j) 6 μ₀).toReal ≤ C ∧
              (∀ k, (eLpNorm (D n d i j k) 6 μ₀).toReal ≤ C) ∧
              (∀ l k, (eLpNorm (Q n d i j l k) 6 μ₀).toReal ≤ C)) ∧
          ∃ (rDeck : ℕ → ℕ)
            (KDeck : DeckGroup ν → ι → ι → ℕ → Set E4)
            (startDeck : DeckGroup ν → ι → ι → ℕ → ℕ)
            (LDeck : ∀ d i j k, OverlapWindowLimit (KDeck d i j k))
            (liftLim : DeckGroup ν → ι → ι → E4 → Matrix2)
            (liftRows : DeckGroup ν → ι → ι → Fin 4 → E4 → Matrix2),
            StrictMono rDeck ∧
            (∀ d i j, IsActualOverlapCompactExhaustion (Wlim d i j) (KDeck d i j)) ∧
            (∀ d i j k,
              OverlapWindowLimitOf
                (fun n => fibreStage (rDeck (startDeck d i j k + n)) d i j)
                (fun n => D (rDeck (startDeck d i j k + n)) d i j) (LDeck d i j k)) ∧
            (∀ d i j, ContinuousOn (liftLim d i j) (Wlim d i j) ∧
              ∀ l, ContinuousOn (liftRows d i j l) (Wlim d i j)) ∧
            (∀ d i j k,
              EqOn (onAmbient (LDeck d i j k).value) (liftLim d i j)
                (interior (KDeck d i j k)) ∧
              ∀ l, EqOn (onAmbient ((LDeck d i j k).firstValue l)) (liftRows d i j l)
                (interior (KDeck d i j k))) ∧
            (∀ d i j x, x ∈ Wlim d i j →
              liftLim d i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ i j x, moveLim 1 i j x = T i j x) ∧
            (∀ d d' i j k x,
              moveLim d' j k (moveLim d i j x) = moveLim (d' * d) i k x) ∧
            (∀ i j x, x ∈ Wlim 1 i j → liftLim 1 i j x = (H (i,j) x)ᴴ) ∧
            (∀ i x, x ∈ Uloc → liftLim 1 i i x = 1) ∧
            (∀ d d' i j k x,
              x ∈ Wlim d i j → moveLim d i j x ∈ Wlim d' j k →
              liftLim d' j k (moveLim d i j x) * liftLim d i j x =
                liftLim (d' * d) i k x) ∧
            (let pulledLimit := fun d i j k x =>
               ∑ l : Fin 4, rows d l k • aLim j l (moveLim d i j x)
             ∀ d i j,
               ContDiffOn ℝ ∞ (liftLim d i j) (Wlim d i j) ∧
               (∀ k, ContDiffOn ℝ ∞ (liftRows d i j k) (Wlim d i j)) ∧
               ∀ k x, x ∈ Wlim d i j →
                 derivativeRow (liftLim d i j) k x = liftRows d i j k x ∧
                 liftRows d i j k x =
                   overlapRelativeRow (liftLim d i j) (pulledLimit d i j) (aLim i) k x) ∧
            ∃ Λ : DeckGroup ν → E4 → SU2,
              let globalMatrix := fun d x => (Λ d x : Matrix2)
              let transformedA := fun d (k : Fin 4) y =>
                ∑ l : Fin 4, rows d l k • Av l (Tlim d y)
              (∀ d (y : E4) i j, y ∈ Uphys i → Tlim d y ∈ Uphys j →
                globalMatrix d y =
                  ((Gu j (Tlim d y))⁻¹ : SU2).val *
                    liftLim d i j (p i y) * (Gu i y : Matrix2)) ∧
              (∀ d, ContDiff ℝ ∞ (globalMatrix d)) ∧
              (∀ y, Λ 1 y = 1) ∧
              (∀ d d' y, Λ d' (Tlim d y) * Λ d y = Λ (d' * d) y) ∧
              (∀ d k y,
                derivativeRow (globalMatrix d) k y =
                  overlapRelativeRow (globalMatrix d) (transformedA d) Av k y) ∧
              (let axisA := fun k x => Av k (x - b)
               let axisF := fun x k l => Fglobal (x - b) k l
               let axisLift := fun d x => Λ d (x - b)
               let axisMatrix := fun d x => (axisLift d x : Matrix2)
               let axisAread := fun k x => matrixRead (axisA k x)
               let axisPullA := fun d (k : Fin 4) x =>
                 ∑ l : Fin 4, rows d l k • axisA l (Odeck d x)
               let axisPullF := fun d x (k l : Fin 4) =>
                 ∑ i : Fin 4, ∑ j : Fin 4,
                   (rows d i k * rows d j l) • axisF (Odeck d x) i j
               (∀ k, ContDiff ℝ ∞ (axisA k)) ∧
               (∀ d, ContDiff ℝ ∞ (axisMatrix d)) ∧
               (∀ x, axisLift 1 x = 1) ∧
               (∀ d d' x, axisLift d' (Odeck d x) * axisLift d x = axisLift (d' * d) x) ∧
               (∀ d k x, derivativeRow (axisMatrix d) k x =
                 overlapRelativeRow (axisMatrix d) (axisPullA d) axisA k x) ∧
               (∀ x k l, matrixRead (axisF x k l) =
                 nativeMatrixCurvature axisAread (fun j k => derivativeRow (axisAread k) j) k l x) ∧
               (∀ x (q : Fin 6), axisF x (pairFirst q) (pairSecond q) +
                 axisF x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
               (∀ d x k l, axisPullF d x k l = actualAd (axisLift d x) (axisF x k l)) ∧
               (∀ x, coordinateTwoSquare (axisF x) = fEnergy (x - b)) ∧
               (∀ d x, ASDGeometry.normalProjection x = 0 →
                 Matrix.trace (axisMatrix d x) =
                   Matrix.trace (τdeck d : Matrix2)) ∧
               ∃ (Q : SU2) (P : E4 → ℝ → Matrix2) (Ru : E4 → SU2)
                 (Arad : Fin 4 → E4 → V),
                 let radRead := fun k x => matrixRead (Arad k x)
                 let Frad := fun x k l => actualAd (Ru x)⁻¹ (axisF x k l)
                 (∀ d, axisLift d 0 * Q = Q * τdeck d) ∧
                 (∀ x, P x 0 = (Q : Matrix2) ∧
                   ∀ t ∈ Icc (0 : ℝ) 1, P x t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                     HasDerivWithinAt (P x)
                       (-((∑ k : Fin 4, x k • matrixRead (axisA k (t • x))) * P x t))
                       (Icc (0 : ℝ) 1) t) ∧
                 (∀ x, (Ru x : Matrix2) = P x 1) ∧
                 Ru 0 = Q ∧
                 ContDiff ℝ ∞ (fun x => (Ru x : Matrix2)) ∧
                 (∀ d x, axisLift d x * Ru x = Ru (Odeck d x) * τdeck d) ∧
                 (∀ k, ContDiff ℝ ∞ (Arad k)) ∧
                 (∀ k x, radRead k x = (((Ru x)⁻¹ : SU2) : Matrix2) *
                   (matrixRead (axisA k x) * (Ru x : Matrix2) +
                     derivativeRow (fun z => (Ru z : Matrix2)) k x)) ∧
                 (∀ d k x, (∑ l : Fin 4, rows d l k • Arad l (Odeck d x)) =
                   actualAd (τdeck d) (Arad k x)) ∧
                 (∀ x, (∀ k l, matrixRead (Frad x k l) =
                     nativeMatrixCurvature radRead (fun j k => derivativeRow (radRead k) j) k l x ∧
                   Frad x k l = -Frad x l k) ∧
                   (∀ q : Fin 6, Frad x (pairFirst q) (pairSecond q) +
                     Frad x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                   coordinateTwoSquare (Frad x) = fEnergy (x - b)) ∧
                 (let Pstar := {x : E4 | x ≠ 0}
                  let Ainv := fun (k : Fin 4) x =>
                    ∑ l : Fin 4, jacobian x l k • Arad l (transition x)
                  let Finv := fun x (k l : Fin 4) =>
                    ∑ i : Fin 4, ∑ j : Fin 4,
                      (jacobian x i k * jacobian x j l) • Frad (transition x) i j
                  let AinvRead := fun k x => matrixRead (Ainv k x)
                  let fInv := fun x => ((‖x‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition x - b)
                  Function.Involutive transition ∧
                  (∀ d x, transition (Odeck d x) = Odeck d (transition x)) ∧
                  (∀ k, ContDiffOn ℝ ∞ (Ainv k) Pstar) ∧
                  (∀ x ∈ Pstar,
                    (∀ k l, matrixRead (Finv x k l) =
                      nativeMatrixCurvature AinvRead (fun j k => derivativeRow (AinvRead k) j) k l x ∧
                      Finv x k l = -Finv x l k) ∧
                    (∀ q : Fin 6, Finv x (pairFirst q) (pairSecond q) +
                      Finv x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                    coordinateTwoSquare (Finv x) = fInv x) ∧
                  (∀ d k x, x ∈ Pstar →
                    (∑ l : Fin 4, rows d l k • Ainv l (Odeck d x)) =
                      actualAd (τdeck d) (Ainv k x)) ∧
                  (∀ d x k l, x ∈ Pstar →
                    (∑ i : Fin 4, ∑ j : Fin 4, (rows d i k * rows d j l) • Finv (Odeck d x) i j) =
                      actualAd (τdeck d) (Finv x k l)) ∧
                  (∀ Q : Set E4, MeasurableSet Q → Q ⊆ Pstar →
                    IntegrableOn fInv Q (volume : Measure E4) ∧
                    (∫ x in Q, fInv x ∂(volume : Measure E4)) =
                      (∫ y in transition '' Q, fEnergy (y - b) ∂(volume : Measure E4))) ∧
                  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
                    ∀ Q : Set E4, MeasurableSet Q → Q ⊆ Pstar ∩ Metric.ball (0 : E4) δ →
                    0 ≤ (∫ x in Q, fInv x ∂(volume : Measure E4)) ∧
                    (∫ x in Q, fInv x ∂(volume : Measure E4)) < ε) ∧
                  (∃ (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (tr : KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.BoundaryTrace 2 X) (δg ε C : ℝ),
                    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.actualTraceGraph X tr ∧ IsClosed (X : Set (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) ∧ CompleteSpace X ∧
                    0 < δg ∧ 0 < ε ∧ 0 < C ∧
                    ∀ (ρ : ℝ), 0 < ρ →
                      let a : ℝ := 1/4
                      let a' : ℝ := 1/2
                      let b' : ℝ := 1
                      let b : ℝ := 2
                      let band := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a' ≤ ‖x‖ ∧ ‖x‖ ≤ b'}
                      let outer := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a < ‖x‖ ∧ ‖x‖ < b}
                      let B := Ainv
                      let Gv := fun i j x => Finv x i j
                      let Br := fun (r : ℝ) i x => r • B i (r • x)
                      let Gr := fun (r : ℝ) i j x => r ^ 2 • Gv i j (r • x)
                      let g : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField := fun _ => 1
                      let d : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ := fun _ => 1
                      ∃ (s δ : ℝ) (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), 0 < s ∧ s ≤ 1 ∧ 0 < δ ∧ δ * b ≤ ρ⁻¹ ∧
                        (centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ⊆ band ∧ band ⊆ ⋃ c ∈ centers, Metric.ball c (s / 8) ∧
                        (∀ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x) '' KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.ClosedBall ⊆ outer) ∧
                        ∃ R : ℝ, 0 < R ∧ R < δ ∧
                        (⋃ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n}) =
                          Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) R \ {0} ∧
                        (∀ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n} ⊆
                          ⋃ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (R / (2 : ℝ)^n) • (c + s • x)) ''
                            Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1/8)) ∧
                        (let rad := fun n : ℕ => R / (2 : ℝ)^n
                         let ann := fun n : ℕ => {x : E4 | rad n / 4 < ‖x‖ ∧ ‖x‖ < 2 * rad n}
                         let patch := fun n (c x : E4) => rad n • (c + s • x)
                         let invEnergy := fun (x : E4) => coordinateTwoSquare (fun i j => Gv i j x)
                         let patchEnergy := fun n (c x : E4) =>
                           coordinateTwoSquare (fun i j => (rad n * s)^2 • Gv i j (patch n c x))
                         (∀ x : E4, x ≠ 0 →
                           invEnergy x = fInv x) ∧
                         Measurable invEnergy ∧
                         IntegrableOn invEnergy (Metric.ball (0 : E4) (2 * R))
                           (volume : Measure E4) ∧
                         (∀ n, 0 < rad n ∧ rad n ≤ R ∧ rad (n+1) = rad n / 2) ∧
                         (∀ n, IsOpen (ann n)) ∧
                         (∀ n m, n + 3 ≤ m → Disjoint (ann n) (ann m)) ∧
                         (∀ n c, c ∈ centers → patch n c '' ClosedBall ⊆ ann n) ∧
                         (∀ n m c b, c ∈ centers → b ∈ centers →
                           let M := fun x : E4 => s⁻¹ • (((rad n / rad m) • (c + s • x)) - b)
                           (∀ x, patch m b (M x) = patch n c x) ∧
                           (∀ x, s⁻¹ • (((rad m / rad n) • (b + s • M x)) - c) = x)) ∧
                         (∀ n c, c ∈ centers → ∀ Q : Set E4, MeasurableSet Q → Q ⊆ ClosedBall →
                           IntegrableOn (patchEnergy n c) Q (volume : Measure E4) ∧
                           (∫ x in Q, patchEnergy n c x ∂(volume : Measure E4)) =
                             ∫ y in patch n c '' Q, invEnergy y ∂(volume : Measure E4)) ∧
                         (∑' n : ℕ, ∑ c ∈ centers, ∫⁻ x in ClosedBall,
                             ENNReal.ofReal (patchEnergy n c x) ∂(volume : Measure E4)) ≤
                           (3 : ℝ≥0∞) * (centers.card : ℝ≥0∞) *
                             (∫⁻ x in Metric.ball (0 : E4) (2 * R),
                               ENNReal.ofReal (invEnergy x) ∂(volume : Measure E4)) ∧
                         (∑' n : ℕ, ∑ c ∈ centers, ∫⁻ x in ClosedBall,
                             ENNReal.ofReal (patchEnergy n c x) ∂(volume : Measure E4)) < ⊤ ∧
                         Summable (fun n : ℕ => ∑ c ∈ centers, ∫ x in ClosedBall,
                           patchEnergy n c x ∂(volume : Measure E4))) ∧
                        ∃ (N₀ : ℕ) (Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec Csup : ℝ),
                          0 < Eboot ∧ 0 ≤ Zboot ∧ 0 ≤ Qboot ∧ 0 < Cboot₃ ∧ 0 < Cboot₆ ∧ 0 < CbootSec ∧ 0 < Csup ∧
                        ∃ (Asmall : ℕ → ↥(centers : Set E4) → Fin 4 → E4 → V)
                          (Usmall : ℕ → ↥(centers : Set E4) → E4 → SU2),
                          let Wpatch := Metric.ball (0 : E4) (1 / 8)
                          let patchMap := fun (c : (centers : Set E4)) (x : E4) => c.1 + s • x
                          let movePatch := fun (d : DeckGroup ν) (c c' : (centers : Set E4)) (x : E4) =>
                            s⁻¹ • (Odeck d (patchMap c x) - c'.1)
                          let patchOverlap := fun d c c' => Wpatch ∩ (movePatch d c c') ⁻¹' Wpatch
                          let patchLift := fun n (d : DeckGroup ν) c c' x =>
                            Usmall n c' (movePatch d c c' x) * τdeck d * (Usmall n c x)⁻¹
                          let patchLiftMatrix := fun n d c c' x => (patchLift n d c c' x : Matrix2)
                          let patchPull := fun n d c c' k x =>
                            ∑ l : Fin 4, rows d l k • Asmall n c' l (movePatch d c c' x)
                          let patchJet := fun n c j k => derivativeRow (Asmall n c k) j
                          let patchPullJet := fun n d c c' j k x =>
                            ∑ p : Fin 4, ∑ l : Fin 4, (rows d p j * rows d l k) • patchJet n c' p l (movePatch d c c' x)
                          let liftJet := fun n d c c' k => derivativeRow (patchLiftMatrix n d c c') k
                          let liftJet₂ := fun n d c c' j k => derivativeRow (liftJet n d c c' k) j
                          (∀ (n : ℕ), let r := R / (2 : ℝ)^n
                          ∀ c (hc : c ∈ centers),
                          let ψ := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x
                          let J := fun l k x =>
                            fderiv ℝ (Br r k) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis l)
                          let H := fun i j x => s ^ 2 • Gr r i j (ψ x)
                          let energy := fun x => KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (fun i j => H i j x)
                          ∃ (Ain a : Fin 4 → X) (Fchart : KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots.Curvature 2)
                            (v : KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet) (U : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (a₄ : Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ),
                            (∀ i, (fun x => (Ain i).val.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s • Br r i (ψ x)) ∧
                            (∀ j i, (fun x => (Ain i).val.2 j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s ^ 2 • J j i (ψ x)) ∧
                            (∀ i j, (fun x => Fchart i j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] H i j) ∧
                            Integrable energy KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ ∧
                            KnotHolonomy.ProofExecution20261113.OriginalWeakCurvatureKeepsItsActualWeightedEnergy.actualWeakBallCurvatureEnergy g d Fchart = ENNReal.ofReal (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
                            (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) < ε ^ 2 ∧
                            KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond v ∧ Measurable U ∧
                            ((fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => v.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
                            (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i, v.2.1 i x =
                              (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((Ain i).val.1 x) -
                                KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((a i).val.1 x) * (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
                            KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.traceNormal tr (KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows.normalFromGram g) a =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
                            KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.metricDelta d g (fun i => (a i).val) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
                            (∀ i, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => a₄ i x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (a i).val.1 x) ∧
                            ‖a₄‖ < δg ∧ ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
                            (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
                              KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun k => (a k).val.1 x) (fun l k => (a k).val.2 l x) i j =
                                KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (U x) (H i j x)) ∧
                              (N₀ ≤ n → SamePhysicalLocalW16 basisColor a a₄
                                (fun _ => 1) Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec 0 ∧
                                let Asmooth := Asmall n ⟨c, hc⟩
                                  let Osmall := Metric.ball (0 : E4) (3 / 16)
                                  let Wsmall := Metric.ball (0 : E4) (1 / 8)
                                  let μsmall := (volume : Measure E4).restrict Wsmall
                                  let Jsmooth := fun j k => derivativeRow (Asmooth k) j
                                  let Fsmooth := fun x =>
                                    curvatureRow (fun k => Asmooth k x) (fun j k => Jsmooth j k x)
                                  (∀ k, ContDiffOn ℝ ∞ (Asmooth k) Osmall) ∧
                                  (∀ k x, x ∈ Wsmall → ‖Asmooth k x‖ ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                  (∀ j k, MemLp (Jsmooth j k) 6 μsmall ∧
                                    (eLpNorm (Jsmooth j k) 6 μsmall).toReal ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                  (∀ᵐ x ∂μsmall, (∀ k, Asmooth k x = (a k).val.1 x) ∧
                                    (∀ j k, Jsmooth j k x = (a k).val.2 j x) ∧
                                    ∀ i j, Fsmooth x i j = actualAd (U x) (H i j x)) ∧
                                  (∀ x ∈ Wsmall, (∑ i : Fin 4, Jsmooth i i x) = 0 ∧
                                    ∀ p : Fin 6, Fsmooth x (pairFirst p) (pairSecond p) +
                                      Fsmooth x (pairFirst (complementaryPair p))
                                        (pairSecond (complementaryPair p)) = 0) ∧
                                  let Usharp := Usmall n ⟨c, hc⟩
                                    let mat := fun x => (Usharp x : Matrix2)
                                    let source := fun k x => s • Br r k (ψ x)
                                    ContDiffOn ℝ ∞ mat Wsmall ∧
                                    mat =ᵐ[μsmall] (fun x => (U x : Matrix2)) ∧
                                    (∀ x ∈ Wsmall, ∀ k,
                                      derivativeRow mat k x =
                                        mat x * matrixRead (source k x) -
                                        matrixRead (Asmooth k x) * mat x) ∧
                                    (∀ᵐ x ∂μsmall, ∀ k,
                                      derivativeRow mat k x = v.2.1 k x) ∧
                                    (∀ x ∈ Wsmall, ∀ i j,
                                      Fsmooth x i j = actualAd (Usharp x) (H i j x)))) ∧                                              
                          (∀ d c c' x, patchMap c' (movePatch d c c' x) = Odeck d (patchMap c x)) ∧
                          (∀ d d' c c' c'' x, movePatch d' c' c'' (movePatch d c c' x) = movePatch (d' * d) c c'' x) ∧
                          (∀ n c x, patchLift n 1 c c x = 1) ∧
                          (∀ n d d' c c' c'' x,
                            patchLift n d' c' c'' (movePatch d c c' x) * patchLift n d c c' x =
                              patchLift n (d' * d) c c'' x) ∧
                          (∀ n, N₀ ≤ n → ∀ d c c',
                            IsOpen (patchOverlap d c c') ∧ Convex ℝ (patchOverlap d c c') ∧
                            ContDiffOn ℝ ∞ (patchLiftMatrix n d c c') (patchOverlap d c c') ∧
                            (∀ k x, x ∈ patchOverlap d c c' →
                              liftJet n d c c' k x =
                                overlapRelativeRow (patchLiftMatrix n d c c') (patchPull n d c c') (Asmall n c) k x) ∧
                            ∀ j k x, x ∈ patchOverlap d c c' →
                              liftJet₂ n d c c' j k x =
                                overlapRelativeSecondRow (patchLiftMatrix n d c c') (patchPull n d c c') (Asmall n c)
                                  (patchPullJet n d c c') (patchJet n c) j k x) ∧
                          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, N₀ ≤ N ∧ ∀ n, N ≤ n → ∀ d c c',
                            let vol := (volume : Measure E4).restrict (patchOverlap d c c')
                            (∀ x y, x ∈ patchOverlap d c c' → y ∈ patchOverlap d c c' →
                              ‖patchLiftMatrix n d c c' x - patchLiftMatrix n d c c' y‖ ≤ ε * dist x y) ∧
                            (∀ k, MemLp (liftJet n d c c' k) 6 vol ∧
                              (eLpNorm (liftJet n d c c' k) 6 vol).toReal ≤ ε) ∧
                            (∀ j k, MemLp (liftJet₂ n d c c' j k) 6 vol ∧
                            (eLpNorm (liftJet₂ n d c c' j k) 6 vol).toReal ≤ ε)) ∧
                          ∃ (tShell : ℕ → ℕ)
                            (rowLim : DeckGroup ν → ↥(centers : Set E4) → ↥(centers : Set E4) → SU2),
                            StrictMono tShell ∧ (∀ n, N₀ ≤ tShell n) ∧
                            (∀ d c c', (patchOverlap d c c').Nonempty →
                              TendstoUniformlyOn (fun n => patchLiftMatrix (tShell n) d c c')
                                (fun _ => (rowLim d c c' : Matrix2)) atTop (patchOverlap d c c')) ∧
                            (∀ c, rowLim 1 c c = 1) ∧
                            (∀ d d' c c' c'' x, x ∈ patchOverlap d c c' →
                              movePatch d c c' x ∈ patchOverlap d' c' c'' →
                              rowLim d' c' c'' * rowLim d c c' = rowLim (d' * d) c c'') ∧
                            (∀ c x, x ∈ Wpatch → ASDGeometry.normalProjection (patchMap c x) = 0 →
                              ∃ J : SU2, ∀ d, rowLim d c c * J = J * τdeck d) ∧
                            ∃ (inner outer : ℝ) (frame : ↥(centers : Set E4) → E4 → SU2),
                              let annulus := {y : E4 | inner < ‖y‖ ∧ ‖y‖ < outer}
                              let chartDomain := fun c => annulus ∩ patchMap c '' Wpatch
                              0 < inner ∧ inner < 1 / 2 ∧ 1 < outer ∧ outer < 2 ∧
                              IsOpen annulus ∧ IsSimplyConnected annulus ∧
                              (∀ d, MapsTo (Odeck d) annulus annulus) ∧
                              (∀ y ∈ annulus, ∃ c, y ∈ chartDomain c) ∧
                              (∀ c y, y ∈ chartDomain c → ∀ᶠ z in 𝓝 y, frame c z = frame c y) ∧
                              (∀ c c' y, y ∈ chartDomain c → y ∈ chartDomain c' →
                                frame c' y = rowLim 1 c c' * frame c y) ∧
                              (∀ d c c' y, y ∈ chartDomain c → Odeck d y ∈ chartDomain c' →
                                rowLim d c c' * frame c y = frame c' (Odeck d y) * τdeck d) ∧
                              ∃ (Ntail : ℕ) (uAnn : ℕ → E4 → SU2) (aAnn : ℕ → Fin 4 → E4 → V),
                                let scale := fun n => R / (2 : ℝ) ^ (tShell n)
                                let rawAnn := fun n k x => scale n • Ainv k (scale n • x)
                                let rawAnnF := fun n x k l => (scale n)^2 • Finv (scale n • x) k l
                                let annRead := fun n k x => matrixRead (aAnn n k x)
                                let annCurv := fun n x k l => actualAd (uAnn n x) (rawAnnF n x k l)
                                let closedBand := {x : E4 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
                                let bandVolume := (volume : Measure E4).restrict closedBand
                                (∀ n, Ntail ≤ n →
                                  ContDiffOn ℝ ∞ (fun x => (uAnn n x : Matrix2)) annulus ∧
                                  (∀ k, ContDiffOn ℝ ∞ (aAnn n k) annulus) ∧
                                  (∀ d x, x ∈ annulus → uAnn n (Odeck d x) = τdeck d * uAnn n x * (τdeck d)⁻¹) ∧
                                  (∀ d k x, x ∈ annulus →
                                    (∑ l : Fin 4, rows d l k • aAnn n l (Odeck d x)) = actualAd (τdeck d) (aAnn n k x)) ∧
                                  (∀ k x, x ∈ annulus →
                                    derivativeRow (fun z => (uAnn n z : Matrix2)) k x =
                                      overlapRelativeRow (fun z => (uAnn n z : Matrix2)) (aAnn n) (rawAnn n) k x) ∧
                                  (∀ x ∈ annulus,
                                    (∀ k l, matrixRead (annCurv n x k l) =
                                      nativeMatrixCurvature (annRead n) (fun j k => derivativeRow (annRead n k) j) k l x ∧
                                      annCurv n x k l = -annCurv n x l k) ∧
                                    (∀ q : Fin 6, annCurv n x (pairFirst q) (pairSecond q) +
                                      annCurv n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                    coordinateTwoSquare (annCurv n x) = (scale n)^4 * fInv (scale n • x))) ∧
                                (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                  (∀ k x, x ∈ closedBand → ‖aAnn n k x‖ ≤ ε) ∧
                                  (∀ j k, MemLp (derivativeRow (aAnn n k) j) 6 bandVolume ∧
                                    (eLpNorm (derivativeRow (aAnn n k) j) 6 bandVolume).toReal ≤ ε)) ∧
                                  ∃ cutRadius : ℕ → Set.Ioi (0 : ℝ),
                                    let S := Metric.sphere (0 : E4) 1
                                    let surf : Measure S := (volume : Measure E4).toSphere
                                    let cAnn := fun n k (x : E4) => (3 / 4 : ℝ) • aAnn n k ((3 / 4 : ℝ) • x)
                                    let cJet := fun n j k => derivativeRow (cAnn n k) j
                                    let rcut := fun n => (cutRadius n : ℝ)
                                    let cutPoint := fun n (θ : S) => rcut n • θ.1
                                    let coeffTrace := fun n i (θ : S) => cAnn n i (cutPoint n θ)
                                    let dTrace := fun n j i (θ : S) => rcut n •
                                      (cJet n j i (cutPoint n θ) - θ.1 j • ∑ k : Fin 4, θ.1 k • cJet n k i (cutPoint n θ))
                                    let normalTrace := fun n (θ : S) => ∑ i : Fin 4, θ.1 i • coeffTrace n i θ
                                    let tangentialTrace := fun n i (θ : S) => coeffTrace n i θ - θ.1 i • normalTrace n θ
                                    let projection := fun (j i : Fin 4) (θ : S) => (if j = i then (1 : ℝ) else 0) - θ.1 j * θ.1 i
                                    let dNormal := fun n j (θ : S) => ∑ i : Fin 4,
                                      (projection j i θ • coeffTrace n i θ + θ.1 i • dTrace n j i θ)
                                    let dTangential := fun n j i (θ : S) =>
                                      dTrace n j i θ - projection j i θ • normalTrace n θ - θ.1 i • dNormal n j θ
                                    let clutchRead := fun n (θ : S) => uAnn n ((3 / 4 : ℝ) • cutPoint n θ)
                                    let size₆ := fun (f : S → V) (ε : ℝ) => MemLp f 6 surf ∧ (eLpNorm f 6 surf).toReal ≤ ε
                                    (∀ n, Ntail ≤ n → (3 / 4 : ℝ) < rcut n ∧ rcut n < (5 / 4 : ℝ) ∧
                                      Continuous (fun θ => (clutchRead n θ : Matrix2)) ∧
                                      (∀ i θ, coeffTrace n i θ = tangentialTrace n i θ + θ.1 i • normalTrace n θ) ∧
                                      ∀ d (θ θ' : S), θ'.1 = Odeck d θ.1 →
                                        clutchRead n θ' = τdeck d * clutchRead n θ * (τdeck d)⁻¹ ∧
                                        normalTrace n θ' = actualAd (τdeck d) (normalTrace n θ) ∧
                                        ∀ k, (∑ l : Fin 4, rows d l k • tangentialTrace n l θ') =
                                          actualAd (τdeck d) (tangentialTrace n k θ)) ∧
                                    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                      size₆ (normalTrace n) ε ∧ (∀ i, size₆ (tangentialTrace n i) ε) ∧
                                      (∀ j, size₆ (dNormal n j) ε) ∧ (∀ j i, size₆ (dTangential n j i) ε)) ∧
                                    ∃ (cutoff : ℝ → ℝ) (unitRead : E4 → S),
                                      let fill := fun n i (x : E4) =>
                                        cutoff (‖x‖ / rcut n) •
                                          ((rcut n / ‖x‖) • tangentialTrace n i (unitRead x) +
                                            (unitRead x).1 i • normalTrace n (unitRead x))
                                      let fillJet := fun n j i => derivativeRow (fill n i) j
                                      let fillCurvature := fun n x i j =>
                                        curvatureRow (fun k => fill n k x) (fun l k => fillJet n l k x) i j
                                      let innerVolume := fun n => (volume : Measure E4).restrict (Metric.closedBall (0 : E4) (rcut n))
                                      let sizeAt := fun n (f : E4 → V) (p : ℝ≥0∞) (ε : ℝ) =>
                                        MemLp f p (innerVolume n) ∧ (eLpNorm f p (innerVolume n)).toReal ≤ ε
                                      ContDiff ℝ ∞ cutoff ∧
                                      (∀ t, 0 ≤ cutoff t ∧ cutoff t ≤ 1) ∧
                                      (∀ t ≤ (1 / 2 : ℝ), cutoff t = 0) ∧ (∀ t ≥ (3 / 4 : ℝ), cutoff t = 1) ∧
                                      (∀ x : E4, x ≠ 0 → (unitRead x).1 = ‖x‖⁻¹ • x) ∧
                                      (∀ n, Ntail ≤ n →
                                        (∀ i, ContDiff ℝ ∞ (fill n i) ∧ ∀ x, ‖x‖ ≤ rcut n / 2 → fill n i x = 0) ∧
                                        (∀ i θ, fill n i (cutPoint n θ) = coeffTrace n i θ) ∧
                                        (∀ d k x, (∑ l : Fin 4, rows d l k • fill n l (Odeck d x)) =
                                          actualAd (τdeck d) (fill n k x))) ∧
                                      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                        (∀ k, sizeAt n (fill n k) 2 ε ∧ sizeAt n (fill n k) 4 ε) ∧
                                        (∀ j k, sizeAt n (fillJet n j k) 2 ε) ∧
                                        (∀ i j, sizeAt n (fun x => fillCurvature n x i j) 2 ε)) ∧
                                      ∃ (gap : ℕ → ℝ) (radiusExt : ℕ → ℝ → ℝ) (outerField : ℕ → Fin 4 → E4 → V),
                                        let Pout := {x : E4 | x ≠ 0}
                                        let physicalScale := fun n => (3 / 4 : ℝ) * (R / (2 : ℝ) ^ tShell n)
                                        let puncturedRaw := fun n i (x : E4) => physicalScale n • Ainv i (physicalScale n • x)
                                        let puncturedRawF := fun n x i j =>
                                          (physicalScale n) ^ 2 • Finv (physicalScale n • x) i j
                                        let outsideGauge := fun n (x : E4) =>
                                          uAnn n (((3 / 4 : ℝ) * radiusExt n ‖x‖) • (unitRead x).1)
                                        let outsideMatrix := fun n x => (outsideGauge n x : Matrix2)
                                        let outsideJet := fun n j k => derivativeRow (outerField n k) j
                                        let outsideF := fun n x i j =>
                                          curvatureRow (fun k => outerField n k x) (fun l k => outsideJet n l k x) i j
                                        (∀ n, Ntail ≤ n →
                                          0 < gap n ∧ (3 / 4 : ℝ) < rcut n - 2 * gap n ∧ rcut n + 2 * gap n < (5 / 4 : ℝ) ∧
                                          ContDiff ℝ ∞ (radiusExt n) ∧ (∀ t, (3 / 4 : ℝ) < radiusExt n t ∧ radiusExt n t < (5 / 4 : ℝ)) ∧
                                          (∀ t, |t - rcut n| < gap n → radiusExt n t = t) ∧
                                          (∀ t, rcut n + 2 * gap n ≤ t → radiusExt n t = rcut n) ∧
                                          ContDiffOn ℝ ∞ (outsideMatrix n) Pout ∧
                                          (∀ d x, x ∈ Pout → outsideGauge n (Odeck d x) =
                                            τdeck d * outsideGauge n x * (τdeck d)⁻¹) ∧
                                          (∀ x, x ∈ Pout → |‖x‖ - rcut n| < gap n →
                                            outsideGauge n x = uAnn n ((3 / 4 : ℝ) • x)) ∧
                                          (∀ (θ : S) t, rcut n + 2 * gap n ≤ t →
                                            outsideGauge n (t • θ.1) = clutchRead n θ) ∧
                                          (∀ k, ContDiffOn ℝ ∞ (outerField n k) Pout) ∧
                                          (∀ k x, x ∈ Pout → |‖x‖ - rcut n| < gap n → outerField n k x = cAnn n k x) ∧
                                          (∀ d k x, x ∈ Pout → (∑ l : Fin 4, rows d l k • outerField n l (Odeck d x)) =
                                            actualAd (τdeck d) (outerField n k x)) ∧
                                          (∀ k x, x ∈ Pout → derivativeRow (outsideMatrix n) k x =
                                            overlapRelativeRow (outsideMatrix n) (outerField n) (puncturedRaw n) k x) ∧
                                          (∀ x ∈ Pout,
                                            (∀ i j, outsideF n x i j = actualAd (outsideGauge n x) (puncturedRawF n x i j)) ∧
                                            (∀ q : Fin 6, outsideF n x (pairFirst q) (pairSecond q) +
                                              outsideF n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                            coordinateTwoSquare (outsideF n x) = (physicalScale n) ^ 4 * fInv (physicalScale n • x))) ∧
                                          (let physicalCut := fun n => physicalScale n * rcut n
                                           let coordinate := fun n (x : E4) => (physicalScale n)⁻¹ • x
                                           let joined := fun n k (x : E4) => (physicalScale n)⁻¹ •
                                             (if ‖x‖ ≤ physicalCut n then fill n k (coordinate n x) else outerField n k (coordinate n x))
                                           let joinedJet := fun n j k (x : E4) => ((physicalScale n)⁻¹) ^ 2 •
                                             (if ‖x‖ ≤ physicalCut n then fillJet n j k (coordinate n x) else outsideJet n j k (coordinate n x))
                                           let joinedF := fun n x i j =>
                                             curvatureRow (fun k => joined n k x) (fun l k => joinedJet n l k x) i j
                                           let joinedPlus := fun n (q : Fin 6) x =>
                                             joinedF n x (pairFirst q) (pairSecond q) +
                                               joinedF n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
                                           Tendsto physicalCut atTop (𝓝 0) ∧
                                           (∀ n, Ntail ≤ n → 0 < physicalCut n) ∧
                                           (∀ n, Ntail ≤ n → ∀ k x, ‖x‖ = physicalCut n →
                                             fill n k (coordinate n x) = outerField n k (coordinate n x)) ∧
                                           (∀ n, Ntail ≤ n → ∀ Rb : ℝ, 0 < Rb →
                                             let Kb := Metric.closedBall (0 : E4) Rb
                                             let Ob := Metric.ball (0 : E4) Rb
                                             let μb := (volume : Measure E4).restrict Kb
                                             OriginalNativeAffineWeakRows Kb Ob (joined n) (joinedJet n) ∧
                                             (∀ i, MemLp (joined n i) 4 μb) ∧ (∀ i j, MemLp (fun x => joinedF n x i j) 2 μb) ∧
                                             Integrable (fun x => coordinateTwoSquare (joinedF n x)) μb) ∧
                                           (∀ n, Ntail ≤ n → ∀ d k x,
                                             (∑ l : Fin 4, rows d l k • joined n l (Odeck d x)) = actualAd (τdeck d) (joined n k x)) ∧
                                           (∀ n, Ntail ≤ n → ∀ x, physicalCut n < ‖x‖ →
                                             (∀ i j, joinedF n x i j = actualAd (outsideGauge n (coordinate n x)) (Finv x i j)) ∧
                                             (∀ q, joinedPlus n q x = 0) ∧ coordinateTwoSquare (joinedF n x) = fInv x) ∧
                                           (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                             (∫ x in Metric.closedBall (0 : E4) (physicalCut n),
                                               coordinateTwoSquare (joinedF n x) ∂(volume : Measure E4)) ≤ ε ∧
                                             ∀ q, MemLp (joinedPlus n q) 2 (volume : Measure E4) ∧
                                               (eLpNorm (joinedPlus n q) 2 (volume : Measure E4)).toReal ≤ ε) ∧
                                             ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
                                               (X₃ : Submodule ℝ (Jet 3)) (tr₃ : BoundaryTrace 3 X₃) (P₃₂ : X₃ →L[ℝ] X₂)
                                               (εG δG CG δW EW ZW QW C₃W C₆W CsecW : ℝ),
                                               let flat : MetricField := fun _ => 1
                                               let density : E4 → ℝ := fun _ => 1
                                               let normal := normalFromGram flat
                                               actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X₃ tr₃ ∧
                                               IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X₃ : Set (Jet 3)) ∧
                                               CompleteSpace X₂ ∧ CompleteSpace X₃ ∧ sameTraceRead tr₂ tr₃ P₃₂ ∧
                                               0 < εG ∧ 0 < δG ∧ 0 < CG ∧
                                               0 < δW ∧ 0 < EW ∧ 0 ≤ ZW ∧ 0 ≤ QW ∧
                                               0 < C₃W ∧ 0 < C₆W ∧ 0 < CsecW ∧
                                               (∃ Rb : ℝ, Rb ∈ Ioo 0 1 ∧
                                                 let Kb := Metric.closedBall (0 : E4) Rb
                                                 IntegrableOn fInv Kb (volume : Measure E4) ∧
                                                 0 ≤ (∫ x in Kb, fInv x ∂(volume : Measure E4)) ∧
                                                 (∫ x in Kb, fInv x ∂(volume : Measure E4)) < εG ^ 2 / 2 ∧
                                                 CG * Real.sqrt (∫ x in Kb, fInv x ∂(volume : Measure E4)) < δW / 2) ∧
                                               ∀ Rb : ℝ, 0 < Rb →
                                                 let Kb := Metric.closedBall (0 : E4) Rb
                                                 let μb := (volume : Measure E4).restrict Kb
                                                 ∃ (Nsoft : ℕ) (soft : ℕ → Fin 4 → E4 → V),
                                                   let softJet := fun n j k => derivativeRow (soft n k) j
                                                   let softF := fun n x i j =>
                                                     curvatureRow (fun k => soft n k x) (fun l k => softJet n l k x) i j
                                                   let softPlus := fun n (q : Fin 6) x => softF n x (pairFirst q) (pairSecond q) +
                                                     softF n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
                                                   let small := fun (f : E4 → V) (p : ℝ≥0∞) (ε : ℝ) =>
                                                     MemLp f p μb ∧ (eLpNorm f p μb).toReal ≤ ε
                                                   let err := fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n
                                                   Ntail ≤ Nsoft ∧
                                                   (∀ n, Nsoft ≤ n → 4 * physicalCut n < Rb ∧
                                                     (∀ i, ContDiff ℝ ∞ (soft n i)) ∧
                                                     (∀ i x, 3 * physicalCut n ≤ ‖x‖ → soft n i x = joined n i x) ∧
                                                     (∀ i j x, 3 * physicalCut n < ‖x‖ → softF n x i j = joinedF n x i j) ∧
                                                     (∀ d k x, (∑ l : Fin 4, rows d l k • soft n l (Odeck d x)) =
                                                       actualAd (τdeck d) (soft n k x)) ∧
                                                     (∀ i, small (fun x => soft n i x - joined n i x) 2 (err n) ∧
                                                       small (fun x => soft n i x - joined n i x) 4 (err n)) ∧
                                                     (∀ j i, small (fun x => softJet n j i x - joinedJet n j i x) 2 (err n)) ∧
                                                     (∀ i j, small (fun x => softF n x i j - joinedF n x i j) 2 (err n))) ∧
                                                   (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Nsoft ≤ N ∧ ∀ n, N ≤ n → ∀ q,
                                                     small (softPlus n q) 2 ε) ∧
                                                   Tendsto (fun n => ∫ x, coordinateTwoSquare (softF n x) ∂μb) atTop
                                                     (𝓝 (∫ x, fInv x ∂μb))
                                                   ∧ (Rb ≤ 1 → (∫ x, fInv x ∂μb) < εG ^ 2 / 2 →
                                                     let normalized := fun n => dilatedConnection Rb (soft n)
                                                     let normalizedF := fun n x i j => originalCurvature (normalized n) i j x
                                                     ∃ (Ncg : ℕ) (v : ℕ → GaugeJet) (U : ℕ → E4 → SU2)
                                                       (a : ℕ → Fin 4 → X₃) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
                                                       (a₁₂ : ℕ → Fin 4 → Lp V 12 μ),
                                                       Nsoft ≤ Ncg ∧
                                                       (∀ n, Ncg ≤ n →
                                                         originalBallCurvatureEnergy flat density (normalized n) 1 =
                                                           ENNReal.ofReal (∫ x, coordinateTwoSquare (softF n x) ∂μb) ∧
                                                         originalBallCurvatureEnergy flat density (normalized n) 1 < ENNReal.ofReal (εG ^ 2) ∧
                                                         (∀ x i j, normalizedF n x i j = Rb ^ 2 • softF n (Rb • x) i j) ∧
                                                         weakJet (v n) ∧ Measurable (U n) ∧ ContinuousOn (U n) ClosedBall ∧
                                                         ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (U n x : Matrix2)) ∧
                                                         (∀ d x, x ∈ ClosedBall → U n (Odeck d x) = τdeck d * U n x * (τdeck d)⁻¹) ∧
                                                         (∀ᵐ x ∂μ, actualGaugeRows (U n x) (fun i => normalized n i x)
                                                           (fun k i => direction (normalized n i) k x) (fun i => (v n).2.1 i x)
                                                           (fun k i => (v n).2.2 i k x) (fun i => (a n i).val.1 x)
                                                           (fun k i => (a n i).val.2 k x)) ∧
                                                         traceNormal tr₃ normal (a n) =ᵐ[σ] (0 : Sphere → V) ∧
                                                         traceNormal tr₂ normal (fun i => P₃₂ (a n i)) =ᵐ[σ] (0 : Sphere → V) ∧
                                                         metricDelta density flat (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
                                                         (∀ i, ((fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
                                                           ((fun x : E4 => a₁₂ n i x) =ᵐ[μ] fun x => (a n i).val.1 x)) ∧
                                                         ‖a₄ n‖ < δG ∧
                                                         ‖(fun i => (P₃₂ (a n i)).val)‖ + ‖a₄ n‖ ≤
                                                           CG * Real.sqrt (originalBallCurvatureEnergy flat density (normalized n) 1).toReal ∧
                                                         (∀ᵐ x ∂μ, ∀ i j,
                                                           curvatureRow (fun k => (a n k).val.1 x) (fun l k => (a n k).val.2 l x) i j =
                                                             actualAd (U n x) (normalizedF n x i j))) ∧
                                                       (∀ q : Fin 6,
                                                         Tendsto (fun n => eLpNorm (fun x =>
                                                           curvatureRow (fun k => (a n k).val.1 x) (fun l k => (a n k).val.2 l x)
                                                             (pairFirst q) (pairSecond q) +
                                                           curvatureRow (fun k => (a n k).val.1 x) (fun l k => (a n k).val.2 l x)
                                                             (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))) 2 μ)
                                                           atTop (𝓝 0)) ∧
                                                       ∃ (sC : ℕ → ℕ) (w : Fin 4 → X₂) (w₄ : Fin 4 → Lp V 4 μ),
                                                         let wValue := fun i x => (w i).val.1 x
                                                         let wJet := fun j i x => (w i).val.2 j x
                                                         let wF := fun x i j => curvatureRow (fun k => wValue k x) (fun l k => wJet l k x) i j
                                                         StrictMono sC ∧ (∀ n, Ncg ≤ sC n) ∧
                                                         (∀ i, Tendsto (fun n => (P₃₂ (a (sC n) i)).val.1) atTop (𝓝 ((w i).val.1))) ∧
                                                         (∀ i, Tendsto (fun n => eLpNorm (fun x => (a (sC n) i).val.1 x - wValue i x) 3 μ) atTop (𝓝 0)) ∧
                                                         (∀ j i (L : Lp V 2 μ →L[ℝ] ℝ),
                                                           Tendsto (fun n => L ((P₃₂ (a (sC n) i)).val.2 j)) atTop (𝓝 (L ((w i).val.2 j)))) ∧
                                                         (∀ i, (fun x : E4 => w₄ i x) =ᵐ[μ] wValue i) ∧ ‖w₄‖ ≤ δG ∧
                                                         traceNormal tr₂ normal w =ᵐ[σ] (0 : Sphere → V) ∧
                                                         metricDelta density flat (fun i => (w i).val) =ᵐ[μ] (0 : E4 → V) ∧
                                                         (∀ q : Fin 6, (fun x => wF x (pairFirst q) (pairSecond q) +
                                                           wF x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))) =ᵐ[μ] (0 : E4 → V)) ∧
                                                         (∀ d i, (fun x => ∑ j : Fin 4, rows d j i • wValue j (Odeck d x)) =ᵐ[μ]
                                                           fun x => actualAd (τdeck d) (wValue i x)) ∧
                                                         (∀ Rinner : ℝ, 0 < Rinner →
                                                           ∀ᶠ n in atTop, 3 * physicalCut (sC n) < Rb * Rinner) ∧
                                                         (CG * Real.sqrt (∫ x, fInv x ∂μb) < δW / 2 →
                                                           ‖w₄‖ ≤ δW ∧ SamePhysicalLocalW16 basisColor w w₄ density EW ZW QW C₃W C₆W CsecW 0 ∧
                                                           ∃ Breg : Fin 4 → E4 → V,
                                                             let Oreg := Metric.ball (0 : E4) (3 / 16)
                                                             let Wreg := Metric.ball (0 : E4) (1 / 8)
                                                             let μreg := (volume : Measure E4).restrict Wreg
                                                             let Jreg := fun j i => derivativeRow (Breg i) j
                                                             let Freg := fun x i j => curvatureRow (fun k => Breg k x) (fun k l => Jreg k l x) i j
                                                             (∀ i, ContDiffOn ℝ ∞ (Breg i) Oreg) ∧
                                                             (∀ᵐ x ∂μreg, (∀ i, Breg i x = wValue i x) ∧
                                                               (∀ j i, Jreg j i x = wJet j i x) ∧ (∀ i j, Freg x i j = wF x i j)) ∧
                                                             (∀ x ∈ Wreg, (∑ i : Fin 4, Jreg i i x) = 0 ∧
                                                               ∀ q : Fin 6, Freg x (pairFirst q) (pairSecond q) +
                                                                 Freg x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                                             (∀ d i x, x ∈ Wreg →
                                                               (∑ j : Fin 4, rows d j i • Breg j (Odeck d x)) = actualAd (τdeck d) (Breg i x)) ∧
                                                             ∃ (Ncmp : ℕ) (Ccmp : ℝ) (Bseq : ℕ → Fin 4 → E4 → V),
                                                               let Ocmp : Set E4 := {x : E4 | (1 / 48 : ℝ) < ‖x‖ ∧ ‖x‖ < 7 / 64}
                                                               let μcmp := (volume : Measure E4).restrict Ocmp
                                                               let rcmp : ℝ := 1 / 16
                                                               let Jseq := fun n j i => derivativeRow (Bseq n i) j
                                                               let Fseq := fun n x i j => curvatureRow (fun k => Bseq n k x) (fun l k => Jseq n l k x) i j
                                                               let baseRead := fun i x => Rb • Ainv i (Rb • x)
                                                               let baseCurv := fun x i j => Rb ^ 2 • Finv (Rb • x) i j
                                                               let compare := fun n (x : E4) =>
                                                                 U (sC n) x * outsideGauge (sC n) (coordinate (sC n) (Rb • x))
                                                               let compareMat := fun n x => (compare n x : Matrix2)
                                                               0 < Ccmp ∧
                                                               (∀ n, Ncmp ≤ n →
                                                                 (∀ i, ContDiffOn ℝ ∞ (Bseq n i) Ocmp) ∧
                                                                 (∀ x ∈ Ocmp, ∀ i, ‖Bseq n i x‖ ≤ Ccmp) ∧
                                                                 (∀ j i, MemLp (Jseq n j i) 6 μcmp ∧ (eLpNorm (Jseq n j i) 6 μcmp).toReal ≤ Ccmp) ∧
                                                                 (∀ᵐ x ∂μcmp, (∀ i, Bseq n i x = (a (sC n) i).val.1 x) ∧
                                                                   ∀ j i, Jseq n j i x = (a (sC n) i).val.2 j x) ∧
                                                                 ContDiffOn ℝ ∞ (compareMat n) Ocmp ∧
                                                                 (∀ d x, x ∈ Ocmp → compare n (Odeck d x) =
                                                                   τdeck d * compare n x * (τdeck d)⁻¹) ∧
                                                                 (∀ k x, x ∈ Ocmp → derivativeRow (compareMat n) k x =
                                                                   compareMat n x * matrixRead (baseRead k x) - matrixRead (Bseq n k x) * compareMat n x) ∧
                                                                 (∀ j i, MemLp (derivativeRow (derivativeRow (compareMat n) i) j) 6 μcmp ∧
                                                                   (eLpNorm (derivativeRow (derivativeRow (compareMat n) i) j) 6 μcmp).toReal ≤ Ccmp) ∧
                                                                 (∀ x ∈ Ocmp, (∀ k, ‖derivativeRow (compareMat n) k x‖ ≤ Ccmp) ∧
                                                                   (∑ k : Fin 4, Jseq n k k x) = 0 ∧
                                                                   (∀ i j, Fseq n x i j = actualAd (compare n x) (baseCurv x i j))) ∧
                                                                 ∀ θ : S, compare n (rcmp • θ.1) =
                                                                   U (sC n) (rcmp • θ.1) * clutchRead (sC n) θ) ∧
                                                               (∀ i, Tendsto (fun n => eLpNorm (fun x => Bseq n i x - Breg i x) 3 μcmp) atTop (𝓝 0)) ∧
                                                               ∃ (sT : ℕ → ℕ) (Glim : E4 → SU2),
                                                                 let Kcmp : Set E4 := {x : E4 | (1 / 32 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 32}
                                                                 let Ocore : Set E4 := {x : E4 | (1 / 32 : ℝ) < ‖x‖ ∧ ‖x‖ < 3 / 32}
                                                                 let μcore := (volume : Measure E4).restrict Ocore
                                                                 let GlimMat := fun x => (Glim x : Matrix2)
                                                                 StrictMono sT ∧ (∀ k, Ncmp ≤ sT k) ∧
                                                                 ContinuousOn GlimMat Kcmp ∧
                                                                 TendstoUniformlyOn (fun k => compareMat (sT k)) GlimMat atTop Kcmp ∧
                                                                 ContDiffOn ℝ ∞ GlimMat Ocore ∧
                                                                 (∀ d x, x ∈ Kcmp → Glim (Odeck d x) = τdeck d * Glim x * (τdeck d)⁻¹) ∧
                                                                 (∀ i, Tendsto (fun k => eLpNorm
                                                                   (fun x => derivativeRow (compareMat (sT k)) i x - derivativeRow GlimMat i x) 3 μcore) atTop (𝓝 0)) ∧
                                                                 (∀ k x, x ∈ Ocore →
                                                                   derivativeRow GlimMat k x = GlimMat x * matrixRead (baseRead k x) -
                                                                     matrixRead (Breg k x) * GlimMat x) ∧
                                                                 (∀ x ∈ Ocore, ∀ i j, Freg x i j = actualAd (Glim x) (baseCurv x i j)) ∧
                                                                 TendstoUniformly
                                                                   (fun k (θ : S) =>
                                                                     ((U (sC (sT k)) (rcmp • θ.1) * clutchRead (sC (sT k)) θ : SU2) : Matrix2))
                                                                   (fun θ : S => GlimMat (rcmp • θ.1)) atTop ∧
                                                                 let Iseg := Set.Icc (0 : ℝ) 1
                                                                 let tzero : Iseg := ⟨0, by norm_num [Iseg]⟩
                                                                 let tone : Iseg := ⟨1, by norm_num [Iseg]⟩
                                                                 let hAux := fun k (t : Iseg) (θ : S) =>
                                                                   U (sC (sT k)) (((t : ℝ) * rcmp) • θ.1)
                                                                 let cUp : S → SU2 := fun θ => (Glim (rcmp • θ.1))⁻¹
                                                                 (∀ k, Continuous (fun p : Iseg × S => hAux k p.1 p.2) ∧
                                                                   (∀ θ : S, hAux k tzero θ = U (sC (sT k)) 0 ∧
                                                                     hAux k tone θ = U (sC (sT k)) (rcmp • θ.1)) ∧
                                                                   ∀ t d (θ θ' : S), θ'.1 = Odeck d θ.1 →
                                                                     hAux k t θ' = τdeck d * hAux k t θ * (τdeck d)⁻¹) ∧
                                                                 (∀ θ : S, cUp θ * Glim (rcmp • θ.1) = 1) ∧
                                                                 (∀ᶠ k in atTop, ∃ C : Iseg → S → SU2,
                                                                   Continuous (fun p : Iseg × S => C p.1 p.2) ∧
                                                                   (∀ θ : S, C tzero θ = (clutchRead (sC (sT k)) θ)⁻¹ ∧ C tone θ = cUp θ) ∧
                                                                   (∀ t d (θ θ' : S), θ'.1 = Odeck d θ.1 →
                                                                     C t θ' = τdeck d * C t θ * (τdeck d)⁻¹) ∧
                                                                   (0 < 2 * ell → 2 * ell < ν →
                                                                     ∀ t (θ : S), ASDGeometry.normalProjection θ.1 = 0 →
                                                                       let g := (C t θ : Matrix2)
                                                                       g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0‖ = 1)) ∧
                                                                 let Vinner := Metric.ball (0 : E4) (Rb * (3 / 32))
                                                                 let Vouter := Metric.ball (0 : E4) (32 / Rb)
                                                                 let Out : Set RoundS4CyclicGeometry.S4 := RoundS4CyclicGeometry.chartZero '' Vouter
                                                                 let Inn : Set RoundS4CyclicGeometry.S4 := RoundS4CyclicGeometry.chartInfinity '' Vinner
                                                                 let Vcut : Set E4 := {y : E4 | Rb / 32 < ‖y‖ ∧ ‖y‖ < Rb * (3 / 32)}
                                                                 let Ainner := fun i (y : E4) => Rb⁻¹ • Breg i (Rb⁻¹ • y)
                                                                 let Jinner := fun j i => derivativeRow (Ainner i) j
                                                                 let Finner := fun y i j => curvatureRow (fun k => Ainner k y) (fun k l => Jinner k l y) i j
                                                                 let innerGauge := fun (y : E4) => Glim (Rb⁻¹ • y)
                                                                 let innerGaugeMat := fun y => (innerGauge y : Matrix2)
                                                                 let chartClutch := fun (y : E4) => (innerGauge y)⁻¹
                                                                 IsOpen Out ∧ IsOpen Inn ∧ Out ∪ Inn = (Set.univ : Set RoundS4CyclicGeometry.S4) ∧
                                                                 Out ∩ Inn = RoundS4CyclicGeometry.chartInfinity '' Vcut ∧
                                                                 (∀ y ∈ Vcut, RoundS4CyclicGeometry.chartZeroOPH (RoundS4CyclicGeometry.chartInfinity y) =
                                                                   transition y) ∧
                                                                 (∀ i, ContDiffOn ℝ ∞ (Ainner i) Vinner) ∧
                                                                 (∀ y ∈ Vinner, (∑ i : Fin 4, Jinner i i y) = 0 ∧
                                                                   ∀ q : Fin 6, Finner y (pairFirst q) (pairSecond q) +
                                                                     Finner y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                                                 ContDiffOn ℝ ∞ innerGaugeMat Vcut ∧
                                                                 (∀ i y, y ∈ Vcut →
                                                                   derivativeRow innerGaugeMat i y =
                                                                     innerGaugeMat y * matrixRead (Ainv i y) - matrixRead (Ainner i y) * innerGaugeMat y) ∧
                                                                 (∀ y ∈ Vcut, ∀ i j, Finner y i j = actualAd (innerGauge y) (Finv y i j)) ∧
                                                                 (∀ d y, y ∈ Vcut → chartClutch (Odeck d y) = τdeck d * chartClutch y * (τdeck d)⁻¹) ∧
                                                                 (∀ θ : S, chartClutch ((Rb * rcmp) • θ.1) = cUp θ) ∧
                                                                 let chartSet := fun i : Bool => if i then Inn else Out
                                                                 let indexAt : RoundS4CyclicGeometry.S4 → Bool := by
                                                                   classical
                                                                   exact fun p => if p ∈ Out then false else true
                                                                 let changeGauge := fun (i j : Bool) (p : RoundS4CyclicGeometry.S4) =>
                                                                   if i = j then (1 : SU2)
                                                                   else if i then chartClutch (RoundS4CyclicGeometry.chartInfinityOPH p)
                                                                   else innerGauge (RoundS4CyclicGeometry.chartInfinityOPH p)
                                                                 let clutchMatrix := fun y : E4 => (chartClutch y : Matrix2)
                                                                 ContDiffOn ℝ ∞ clutchMatrix Vcut ∧
                                                                 (∀ k y, y ∈ Vcut →
                                                                   derivativeRow clutchMatrix k y =
                                                                     clutchMatrix y * matrixRead (Ainner k y) - matrixRead (Ainv k y) * clutchMatrix y) ∧
                                                                 ∃ (Zℝ : VectorBundleCore ℝ RoundS4CyclicGeometry.S4 ASDSectors.SU2Model Bool)
                                                                   (Zℂ : VectorBundleCore ℂ RoundS4CyclicGeometry.S4 ASDSectors.SU2Model Bool),
                                                                   Zℂ.baseSet = chartSet ∧ Zℝ.baseSet = chartSet ∧
                                                                   Zℂ.indexAt = indexAt ∧ Zℝ.indexAt = indexAt ∧
                                                                   (∀ i j p v, Zℂ.coordChange i j p v = Matrix.toEuclideanLin (changeGauge i j p : Matrix2) v) ∧
                                                                   (∀ i j p v, Zℝ.coordChange i j p v = Zℂ.coordChange i j p v) ∧
                                                                   (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
                                                                     (fun p => (changeGauge i j p : Matrix2) a b) (chartSet i ∩ chartSet j)) ∧
                                                                   (∀ i j p, Matrix.det (changeGauge i j p : Matrix2) = 1) ∧
                                                                   ∃ (hPhysicalUnitary : ∀ i j p v w, Inner.inner ℂ (Zℂ.coordChange i j p v) (Zℂ.coordChange i j p w) = Inner.inner ℂ v w),
                                                                   let Sphere4 := RoundS4CyclicGeometry.S4
                                                                   let Echart := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
                                                                   let Fphys := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
                                                                   let I4 := 𝓘(ℝ, Echart)
                                                                   let coord := fun (i : Bool) (p : Sphere4) =>
                                                                     if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p
                                                                   let actualFields := fun (i : Bool) k => if i then Ainner k else Arad k
                                                                   let coeff := fun (i : Bool) (a b : Fin 2) (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                     ∑ k : Fin 4, (show E4 from mfderiv I4 𝓘(ℝ, Echart) (coord i) p v) k •
                                                                       (matrixRead (actualFields i k (coord i p))) a b
                                                                   ∃ aForm : Bool → Fin 2 → Fin 2 → (p : Sphere4) → TangentSpace I4 p →L[ℝ] ℂ,
                                                                     let form := fun (i : Bool) (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                       Matrix.of (fun a b => aForm i a b p v)
                                                                     (∀ i a b p v, p ∈ chartSet i → aForm i a b p v = coeff i a b p v) ∧
                                                                     (∀ i a b, ContMDiffOn I4 (I4.prod 𝓘(ℝ, Echart →L[ℝ] ℂ)) ∞
                                                                       (fun p : Sphere4 => (⟨p, aForm i a b p⟩ :
                                                                         Bundle.TotalSpace (Echart →L[ℝ] ℂ) (fun p : Sphere4 => TangentSpace I4 p →L[ℝ] ℂ))) (chartSet i)) ∧
                                                                     (∀ i j p v, p ∈ chartSet i → p ∈ chartSet j →
                                                                       Matrix.of (fun l r : Fin 2 =>
                                                                         (show ℂ from mfderiv I4 𝓘(ℝ, ℂ) (fun p' => (changeGauge j i p' : Matrix2) l r) p v)) =
                                                                         (changeGauge j i p : Matrix2) * form j p v - form i p v * (changeGauge j i p : Matrix2)) ∧
                                                                     ∃ (hPhysicalCore : Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore),
                                                                     ∃ sm : Zℝ.IsContMDiff 𝓘(ℝ, Echart) ∞, ∃ Δ : Fphys [⋀^Fin 2]→L[ℂ] ℂ,
                                                                           (∀ v w : Fphys, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
                                                                           Δ ≠ 0 ∧
                                                                           (∀ v w : Fphys, ‖Δ ![v,w]‖ ^ 2 =
                                                                             ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖Inner.inner ℂ v w‖ ^ 2) ∧
                                                                           (∀ i j x, x ∈ chartSet i → x ∈ chartSet j → ∀ v w : Fphys,
                                                                             Inner.inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = Inner.inner ℂ v w ∧
                                                                             Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w])
                                                                           ∧ ∃ N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} Sphere4,
                                                                             ∃ (hPhysicalBundle : (
                                                                               N.Fiber = Zℝ.Fiber ∧
                                                                               HEq N.totalTopology Zℝ.toTopologicalSpace ∧
                                                                               HEq N.fiberBundle Zℝ.fiberBundle ∧
                                                                               HEq N.realVectorBundle Zℝ.vectorBundle ∧
                                                                               HEq N.complexVectorBundle Zℂ.vectorBundle ∧
                                                                               (∀ x : Sphere4, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup Fphys)) ∧
                                                                               (∀ x : Sphere4, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ Fphys)) ∧
                                                                               (∀ x : Sphere4, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ Fphys)) ∧
                                                                               (∀ x : Sphere4, HEq (N.determinant x) Δ)
                                                                             )),
                                                                             ∃ A : CovariantDerivative I4 Fphys N.Fiber,
                                                                               ∃ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
                                                                                 (hC : ∀ (f : Sphere4 → ℂ) (σ : (x : Sphere4) → N.Fiber x),
                                                                                 ContMDiff I4 𝓘(ℝ, ℂ) ∞ f →
                                                                                 ContMDiff I4 (I4.prod 𝓘(ℝ, Fphys)) ∞
                                                                                   (fun x => Bundle.TotalSpace.mk' Fphys x (σ x)) →
                                                                                 ∀ (x : Sphere4) (v : TangentSpace I4 x),
                                                                                   A (fun y => f y • σ y) x v =
                                                                                     f x • A σ x v + (mvfderiv I4 f x v) • σ x),
                                                                               ∃ (hPhysicalConnection : (
                                                                                 (∀ (s t : (p : Sphere4) → N.Fiber p),
                                                                                   ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (s p)) →
                                                                                   ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (t p)) →
                                                                                   ∀ (p : Sphere4) (v : TangentSpace I4 p),
                                                                                     mvfderiv I4 (fun q => Inner.inner ℂ (s q) (t q)) p v =
                                                                                       Inner.inner ℂ (A s p v) (t p) + Inner.inner ℂ (s p) (A t p v)) ∧
                                                                                 (∀ (s t : (p : Sphere4) → N.Fiber p),
                                                                                   ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (s p)) →
                                                                                   ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (t p)) →
                                                                                   ∀ (p : Sphere4) (v : TangentSpace I4 p),
                                                                                     mvfderiv I4 (fun q => N.determinant q ![s q,t q]) p v =
                                                                                       N.determinant p ![A s p v,t p] + N.determinant p ![s p,A t p v]) ∧
                                                                                 (∀ (a p : Sphere4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet),
                                                                                   S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt N A hA hC a p hp = 0)
                                                                               )),
                                                                               (letI : Zℝ.IsContMDiff I4 ∞ := sm;
                                                                                letI : ∀ x : Sphere4, NormedAddCommGroup (Zℝ.Fiber x) :=
                                                                                  fun _ => inferInstanceAs (NormedAddCommGroup Fphys);
                                                                                letI : ∀ x : Sphere4, NormedSpace ℝ (Zℝ.Fiber x) :=
                                                                                  fun _ => inferInstanceAs (NormedSpace ℝ Fphys);
                                                                                ∃ AZ : CovariantDerivative I4 Fphys Zℝ.Fiber,
                                                                                  HEq A AZ ∧
                                                                                  CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
                                                                                  (∀ (i : Bool) (σ : (x : Sphere4) → Zℝ.Fiber x) (x : Sphere4), x ∈ chartSet i →
                                                                                    MDifferentiableAt I4 (I4.prod 𝓘(ℝ, Fphys))
                                                                                      (fun y : Sphere4 => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
                                                                                    ∀ v : TangentSpace I4 x,
                                                                                      ((Zℝ.localTriv i) (⟨x, AZ σ x v⟩ : Zℝ.TotalSpace)).2 =
                                                                                        (show Fphys from mvfderiv I4
                                                                                          (fun y : Sphere4 => ((Zℝ.localTriv i) (⟨y, σ y⟩ : Zℝ.TotalSpace)).2) x v) +
                                                                                        Matrix.toEuclideanLin (form i x v)
                                                                                          (((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2)) ∧
                                                                                  protectedObservedWindow U₀
                                                                                    rawObservedField e q fEnergy
                                                                                    observedWindowIndex observedWindowMap) ∧
                                                                                let deckAngle := fun d : DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
                                                                                let move := fun d (p : Sphere4) => RoundS4CyclicGeometry.sphereRotate (deckAngle d) p
                                                                                (∀ p, move 1 p = p) ∧ (∀ d d' p, move (d' * d) p = move d' (move d p)) ∧
                                                                                (∀ d, ContMDiff I4 I4 ∞ (move d)) ∧
                                                                                (∀ p ∈ RoundS4CyclicGeometry.axis, ∀ d, move d p = p) ∧
                                                                                (∀ d i p, p ∈ chartSet i ↔ move d p ∈ chartSet i) ∧
                                                                                (∀ d i p, p ∈ chartSet i → coord i (move d p) = Odeck d (coord i p)) ∧
                                                                                (∀ d p, indexAt (move d p) = indexAt p) ∧
                                                                                (∀ d i j p, p ∈ chartSet i → p ∈ chartSet j →
                                                                                  changeGauge i j (move d p) = τdeck d * changeGauge i j p * (τdeck d)⁻¹) ∧
                                                                                ∃ (read : ∀ i p, p ∈ chartSet i → N.Fiber p ≃L[ℂ] Fphys)
                                                                                  (lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move d p)),
                                                                                  let totalLift := fun d (q : Bundle.TotalSpace Fphys N.Fiber) =>
                                                                                    (⟨move d q.1, lift d q.1 q.2⟩ : Bundle.TotalSpace Fphys N.Fiber)
                                                                                  (∀ i p (hp : p ∈ chartSet i),
                                                                                    HEq (fun z : N.Fiber p => read i p hp z)
                                                                                      (fun z : Zℂ.Fiber p => ((Zℂ.localTriv i) (⟨p,z⟩ : Zℂ.TotalSpace)).2)) ∧
                                                                                  (∀ d i p (hp : p ∈ chartSet i) (hm : move d p ∈ chartSet i) v,
                                                                                    read i (move d p) hm (lift d p v) =
                                                                                      Matrix.toEuclideanLin (τdeck d : Matrix2) (read i p hp v)) ∧
                                                                                  (∀ q, totalLift 1 q = q) ∧ (∀ d d' q, totalLift (d' * d) q = totalLift d' (totalLift d q)) ∧
                                                                                  (∀ d, ContMDiff (I4.prod 𝓘(ℝ,Fphys)) (I4.prod 𝓘(ℝ,Fphys)) ∞ (totalLift d)) ∧
                                                                                  (∀ d p v w, N.determinant (move d p) ![lift d p v, lift d p w] = N.determinant p ![v,w]) ∧
                                                                                  let actualGenerator := Multiplicative.ofAdd (1 : ZMod ν)
                                                                                  (0 < ν → move actualGenerator = RoundS4CyclicGeometry.sphereRotate (2 * Real.pi / (ν : ℝ))) ∧
                                                                                  ((totalLift actualGenerator)^[ν] = id) ∧
                                                                                  (∀ (d : DeckGroup ν) (σ : (p : Sphere4) → N.Fiber p),
                                                                                    ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞
                                                                                      (fun p => Bundle.TotalSpace.mk' Fphys p (σ p)) →
                                                                                    ∃ t : (p : Sphere4) → N.Fiber p,
                                                                                      ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞
                                                                                        (fun p => Bundle.TotalSpace.mk' Fphys p (t p)) ∧
                                                                                      (∀ p, t (move d p) = lift d p (σ p)) ∧
                                                                                      ∀ (p : Sphere4) (v : TangentSpace I4 p),
                                                                                        A t (move d p) (mfderiv I4 I4 (move d) p v) = lift d p (A σ p v)) ∧
                                                                                  (0 < ν → SameSelectedTwistedSpinGeneratorResults N ν move lift) ∧
                                                                                  And
                                                                                      (∀ (_hPos : 0 < 2 * ell) (_hLt : 2 * ell < ν),
                                                                                        let θselected : ℝ := 2 * Real.pi / (ν : ℝ)
                                                                                        let Rselected := RoundS4CyclicGeometry.sphereRotate θselected
                                                                                        let SmoothFund := fun s : (p : Sphere4) → N.Fiber p =>
                                                                                          ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (s p))
                                                                                        let determinantLeibniz :=
                                                                                          ∀ (σ τ : (p : Sphere4) → N.Fiber p), SmoothFund σ → SmoothFund τ →
                                                                                            ∀ (p : Sphere4) (v : TangentSpace I4 p),
                                                                                              mvfderiv I4 (fun q => N.determinant q ![σ q, τ q]) p v =
                                                                                                N.determinant p ![A σ p v, τ p] + N.determinant p ![σ p, A τ p v]
                                                                                        ∃ hGen : move actualGenerator = Rselected,
                                                                                          ∃ (d : (p : Sphere4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (Rselected p))
                                                                                                (P : (p : Sphere4) → TwistedPlus N p ≃ₗᵢ[ℂ] TwistedPlus N (Rselected p))
                                                                                                (M : (p : Sphere4) → TwistedMinus N p ≃ₗᵢ[ℂ] TwistedMinus N (Rselected p)),
                                                                                                let D := fun q : Bundle.TotalSpace Fphys N.Fiber =>
                                                                                                  Bundle.TotalSpace.mk' Fphys (Rselected q.proj) (d q.proj q.snd)
                                                                                                let TP := fun z : Bundle.TotalSpace TensorModel (TwistedPlus N) =>
                                                                                                  Bundle.TotalSpace.mk' TensorModel (Rselected z.proj) (P z.proj z.snd)
                                                                                                let TM := fun z : Bundle.TotalSpace TensorModel (TwistedMinus N) =>
                                                                                                  Bundle.TotalSpace.mk' TensorModel (Rselected z.proj) (M z.proj z.snd)
                                                                                                ∃ hOriginalAxis : (
                                                                                                  (∀ (p : Sphere4) (x : N.Fiber p), d p x =
                                                                                                    cast (congrArg N.Fiber (congrFun hGen p)) (lift actualGenerator p x)) ∧
                                                                                                  ContMDiff ((𝓡 4).prod 𝓘(ℝ,Fphys)) ((𝓡 4).prod 𝓘(ℝ,Fphys)) ∞ D ∧
                                                                                                  D^[ν] = id ∧
                                                                                                  (∀ (σ : (p : Sphere4) → N.Fiber p), SmoothFund σ →
                                                                                                    ∃ tR : (p : Sphere4) → N.Fiber p, SmoothFund tR ∧
                                                                                                      (∀ p, tR (Rselected p) = d p (σ p)) ∧
                                                                                                      ∀ (p : Sphere4) (v : TangentSpace (𝓡 4) p),
                                                                                                        A tR (Rselected p) (mfderiv (𝓡 4) (𝓡 4) Rselected p v) = d p (A σ p v)) ∧
                                                                                                  (∀ (p : Sphere4) (z : NativePlus p) (x : N.Fiber p),
                                                                                                    P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θselected p z ⊗ₜ[ℂ] d p x) ∧
                                                                                                  (∀ (p : Sphere4) (z : NativeMinus p) (x : N.Fiber p),
                                                                                                    M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θselected p z ⊗ₜ[ℂ] d p x) ∧
                                                                                                  (∀ z, TP^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
                                                                                                  (∀ z, TM^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
                                                                                                  TP^[2 * ν] = id ∧ TM^[2 * ν] = id ∧
                                                                                                  (∀ p, HEq (d p) (lift actualGenerator p)) ∧
                                                                                                  determinantLeibniz ∧
                                                                                              (∀ p : Sphere4, Nonempty (S4StereographicMetric.E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : S4StereographicMetric.E5))ᗮ)) ∧
                                                                                              (∀ a : Sphere4,
                                                                                                let chart := S4LocalTwistedCharts.fundamentalChart N a
                                                                                                ∀ p ∈ chart.baseSet, ∀ v w : ASDSectors.SU2Model,
                                                                                                  N.determinant p ![chart.symmL ℂ p v, chart.symmL ℂ p w] =
                                                                                                    v 0 * w 1 - v 1 * w 0) ∧
                                                                                              let AxisGeom := ↥RoundS4CyclicGeometry.axis
                                                                                              let fixedDeck : (p : AxisGeom) → N.Fiber (p : Sphere4) ≃ₗᵢ[ℂ] N.Fiber (p : Sphere4) :=
                                                                                                fun p => Eq.mp
                                                                                                  (congrArg (fun y : Sphere4 => N.Fiber (p : Sphere4) ≃ₗᵢ[ℂ] N.Fiber y)
                                                                                                    (RoundS4CyclicGeometry.axis_fixed θselected (p : Sphere4) p.property))
                                                                                                  (d (p : Sphere4))
                                                                                              let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θselected : ℂ))
                                                                                              let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θselected : ℂ))
                                                                                              ∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (N.Fiber (p : Sphere4)),
                                                                                                fixedDeck p (e 0) = eigFirst • e 0 ∧ fixedDeck p (e 1) = eigOther • e 1
                                                                                                ),
                                                                                                let θ := θselected
                                                                                                let rotate := Rselected
                                                                                                let gen := actualGenerator
                                                                                                let AxisGeom := ↥RoundS4CyclicGeometry.axis
                                                                                                let hAxisTotal := hOriginalAxis.2.1
                                                                                                let hAxisCovariance := hOriginalAxis.2.2.2.1
                                                                                                let hAxisPurePlus := hOriginalAxis.2.2.2.2.1
                                                                                                let hAxisPureMinus := hOriginalAxis.2.2.2.2.2.1
                                                                                                let hAxisHalfPlus := hOriginalAxis.2.2.2.2.2.2.1
                                                                                                let hAxisHalfMinus := hOriginalAxis.2.2.2.2.2.2.2.1
                                                                                                let hAxisFullPlus := hOriginalAxis.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisFullMinus := hOriginalAxis.2.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisLeibniz := hOriginalAxis.2.2.2.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisTangent := hOriginalAxis.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisDet := hOriginalAxis.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisEigen := hOriginalAxis.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                                                                                let Sector := fun j : Fin ν => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ)
                                                                                                let one : Fin ν := ⟨1, by omega⟩
                                                                                                let next := fun j : Fin ν => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν)
                                                                                                ∃ (L : (j : Fin ν) → (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (Sector j p))
                                                                                                  (hLTarget : ∀ j p, move (Multiplicative.ofAdd (j.val : ZMod ν)) p = Sector j p)
                                                                                                  (hLActual : ∀ j p, HEq (L j p) (lift (Multiplicative.ofAdd (j.val : ZMod ν)) p))
                                                                                                  (hLDet : ∀ j p (v w : N.Fiber p), N.determinant (Sector j p) ![L j p v, L j p w] =
                                                                                                    N.determinant p ![v,w])
                                                                                                  (hLSmooth : ∀ j (s : (p : S4) → N.Fiber p), SmoothFund s →
                                                                                                    ∃ t : (p : S4) → N.Fiber p, SmoothFund t ∧
                                                                                                      ∀ p, t (Sector j p) = L j p (s p))
                                                                                                  (hLOne : ∀ p (v : N.Fiber p), HEq (L one p v) (d p v))
                                                                                                  (hLStep : ∀ j p (v : N.Fiber p), HEq (L one (Sector j p) (L j p v)) (L (next j) p v))
                                                                                                  (hLiftDet : ∀ p (v w : N.Fiber p),
                                                                                                    N.determinant (rotate p) ![d p v, d p w] = N.determinant p ![v,w])
                                                                                                  (hUnique : ∀ (d' : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (rotate p)),
                                                                                                    (∀ p, HEq (d' p) (lift gen p)) → d' = d)
                                                                                                  (hAdapted : ∀ p : AxisGeom, ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (p : S4)),
                                                                                                    b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
                                                                                                    (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
                                                                                                    S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
                                                                                                    S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5)),
                                                                                                type_of% (@OriginalNativeSphereUsesItsSameActualKernelInTheOriginalPhysicalQuotientGap.the_same_native_sphere_uses_its_actual_kernel_in_the_original_physical_quotient_gap.{v}
                                                                                                  N A hA hC hPhysicalConnection.1 hPhysicalConnection.2.2 ν (lt_trans _hPos _hLt) d P M
                                                                                                  hAxisTotal hAxisCovariance hAxisPurePlus hAxisPureMinus hAxisHalfPlus hAxisHalfMinus
                                                                                                  hAxisFullPlus hAxisFullMinus ell _hPos _hLt hAxisEigen hAxisDet hAxisLeibniz hAxisTangent
                                                                                                  hLiftDet hAdapted L hLDet hLSmooth hLOne hLStep Zℝ Zℂ hPhysicalCore
                                                                                                  hPhysicalBundle.1 hPhysicalBundle.2.1 hPhysicalBundle.2.2.1 hPhysicalBundle.2.2.2.2.1 hPhysicalBundle.2.2.2.2.2.1 hPhysicalBundle.2.2.2.2.2.2.1 hPhysicalUnitary))
                                                                                    (
                                                                                  let fixedAxis := RoundS4CyclicGeometry.axis
                                                                                  let normal := fun p : Sphere4 => Complex.mk (p.1 3) (p.1 4)
                                                                                  let qNormal := fun z : ℂ =>
                                                                                    if z = 0 then 0 else z ^ ν / (((‖z‖ ^ (ν - 1) : ℝ)) : ℂ)
                                                                                  (∀ z, ‖qNormal z‖ = ‖z‖) ∧
                                                                                  (∀ (r θ : ℝ), 0 < r →
                                                                                    qNormal ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
                                                                                      (r : ℂ) * Complex.exp ((ν : ℂ) * (θ : ℂ) * Complex.I)) ∧
                                                                                  ∃ qCoarse : Sphere4 → Sphere4,
                                                                                    (∀ p (j : Fin 3), (qCoarse p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
                                                                                      p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) ∧
                                                                                    (∀ p, normal (qCoarse p) = qNormal (normal p)) ∧
                                                                                    Topology.IsQuotientMap qCoarse ∧
                                                                                    (∀ p ∈ fixedAxis, qCoarse p = p) ∧
                                                                                    (∀ p, qCoarse p ∈ fixedAxis ↔ p ∈ fixedAxis) ∧
                                                                                    (∀ p p', qCoarse p = qCoarse p' ↔ ∃ d, p' = move d p) ∧
                                                                                    (∀ p ∉ fixedAxis, ∀ d, move d p = p → d = 1) ∧
                                                                                    ContMDiffOn I4 I4 ∞ qCoarse fixedAxisᶜ ∧
                                                                                    (∃ R : Setoid Sphere4, ∃ eCoarse : Quotient R ≃ₜ Sphere4,
                                                                                      (∀ p p', R.r p p' ↔ ∃ d, p' = move d p) ∧
                                                                                      ∀ p, eCoarse (Quotient.mk R p) = qCoarse p) ∧
                                                                                    let regularSet := fixedAxisᶜ
                                                                                    let W := fun i => chartSet i ∩ regularSet
                                                                                    let H := KnotHolonomy.Analysis.SU2AngularConnection.H
                                                                                    let twist := fun θ : ℝ =>
                                                                                      KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge ell (Circle.exp θ)
                                                                                    let dAngle := fun (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                                      (mvfderiv I4 normal p v / normal p).im
                                                                                    let argRow := fun (p : Sphere4) (θ : ℝ) =>
                                                                                      normal p / (‖normal p‖ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I)
                                                                                    (∀ i p, p ∈ chartSet i ↔ qCoarse p ∈ chartSet i) ∧
                                                                                    (∀ θ, (twist θ : Matrix2) =
                                                                                      !![Complex.exp (-(ell : ℂ) * (θ : ℂ) * Complex.I), 0;
                                                                                        0, Complex.exp ((ell : ℂ) * (θ : ℂ) * Complex.I)]) ∧
                                                                                    (∀ θ d, twist (θ + deckAngle d) = τdeck d * twist θ) ∧
                                                                                    (∀ p ∈ regularSet, ∃ θ, argRow p θ) ∧
                                                                                    (∀ p ∈ regularSet, ∀ θ, argRow p θ → argRow (qCoarse p) ((ν : ℝ) * θ)) ∧
                                                                                    (∀ p ∈ regularSet, ∀ v : TangentSpace I4 p,
                                                                                      dAngle (qCoarse p) (mfderiv I4 I4 qCoarse p v) = (ν : ℝ) * dAngle p v) ∧
                                                                                    ∃ (gDown : Bool → Bool → Sphere4 → SU2)
                                                                                      (aDown : Bool → Fin 2 → Fin 2 → (p : Sphere4) → TangentSpace I4 p →L[ℝ] ℂ),
                                                                                      let down := fun i (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                                        Matrix.of (fun a b => aDown i a b p v)
                                                                                      (∀ i j p θ, p ∈ W i → p ∈ W j → argRow p θ →
                                                                                        gDown i j (qCoarse p) = (twist θ)⁻¹ * changeGauge i j p * twist θ) ∧
                                                                                      (∀ i j a b, ContMDiffOn I4 𝓘(ℝ, ℂ) ∞
                                                                                        (fun p => (gDown i j p : Matrix2) a b) (W i ∩ W j)) ∧
                                                                                      (∀ i a b, ContMDiffOn I4 (I4.prod 𝓘(ℝ,Echart →L[ℝ] ℂ)) ∞
                                                                                        (fun p : Sphere4 => (⟨p, aDown i a b p⟩ :
                                                                                          Bundle.TotalSpace (Echart →L[ℝ] ℂ)
                                                                                            (fun p : Sphere4 => TangentSpace I4 p →L[ℝ] ℂ))) (W i)) ∧
                                                                                      (∀ i p θ (v : TangentSpace I4 p), p ∈ W i → argRow p θ →
                                                                                        down i (qCoarse p) (mfderiv I4 I4 qCoarse p v) =
                                                                                          ((twist θ)⁻¹ : SU2) * form i p v * (twist θ : Matrix2) -
                                                                                            (((ell : ℝ) / (ν : ℝ)) * dAngle (qCoarse p) (mfderiv I4 I4 qCoarse p v)) • H) ∧
                                                                                      (∀ i j p (v : TangentSpace I4 p), p ∈ W i → p ∈ W j →
                                                                                        Matrix.of (fun a b =>
                                                                                          mvfderiv I4 (fun q => (gDown j i q : Matrix2) a b) p v) =
                                                                                          (gDown j i p : Matrix2) * down j p v - down i p v * (gDown j i p : Matrix2)) ∧
                                                                                  (0 < 2 * ell → 2 * ell < ν →
                                                                                    let axis := RoundS4CyclicGeometry.axis
                                                                                    let gen : DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)
                                                                                    let lambdaPlus := (τdeck gen : Matrix2) 0 0
                                                                                    let lambdaMinus := (τdeck gen : Matrix2) 1 1
                                                                                    let projCoord : Fphys →ₗ[ℂ] Fphys := Matrix.toEuclideanLin !![1, 0; 0, 0]
                                                                                    lambdaPlus ≠ lambdaMinus ∧ lambdaPlus * lambdaMinus = 1 ∧ ‖lambdaPlus‖ = 1 ∧ ‖lambdaMinus‖ = 1 ∧
                                                                                    (τdeck gen : Matrix2) 0 1 = 0 ∧ (τdeck gen : Matrix2) 1 0 = 0 ∧
                                                                                    ∃ (projPlus : ∀ p : Sphere4, p ∈ axis → N.Fiber p →L[ℂ] N.Fiber p)
                                                                                      (linePlus : ∀ p : Sphere4, p ∈ axis → Submodule ℂ (N.Fiber p)),
                                                                                      (∀ p hp, linePlus p hp = LinearMap.range (projPlus p hp).toLinearMap ∧
                                                                                        Module.finrank ℂ (linePlus p hp) = 1 ∧
                                                                                        ∀ z, projPlus p hp (projPlus p hp z) = projPlus p hp z) ∧
                                                                                      (∀ p (hp : p ∈ axis) (hfix : move gen p = p) (z : N.Fiber p),
                                                                                        z ∈ linePlus p hp ↔ cast (congrArg N.Fiber hfix) (lift gen p z) = lambdaPlus • z) ∧
                                                                                      (∀ i p (hp : p ∈ axis) (hi : p ∈ chartSet i) (z : N.Fiber p),
                                                                                        read i p hi (projPlus p hp z) = projCoord (read i p hi z) ∧
                                                                                        (z ∈ linePlus p hp ↔ (read i p hi z) 1 = 0)) ∧
                                                                                      (∀ i j p, p ∈ axis → p ∈ chartSet i → p ∈ chartSet j →
                                                                                        let g := (changeGauge i j p : Matrix2)
                                                                                        g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0‖ = 1) ∧
                                                                                      (∀ i p (v : TangentSpace I4 p), p ∈ axis → p ∈ chartSet i →
                                                                                        ASDGeometry.normalProjection (show E4 from mfderiv I4 𝓘(ℝ,Echart) (coord i) p v) = 0 →
                                                                                        form i p v 0 1 = 0 ∧ form i p v 1 0 = 0 ∧
                                                                                        star (aForm i 0 0 p v) = -(aForm i 0 0 p v)) ∧
                                                                                      let Eaxis := EuclideanSpace ℝ (Fin 3)
                                                                                      let Saxis := Metric.sphere (0 : Eaxis) 1
                                                                                      let Iaxis := 𝓡 2
                                                                                      ∃ axisEquiv : Saxis ≃ₜ {p : Sphere4 // p ∈ axis},
                                                                                        let emb := fun p : Saxis => (axisEquiv p).1
                                                                                        let axisSet := fun i => emb ⁻¹' chartSet i
                                                                                        let axisIndex := indexAt ∘ emb
                                                                                        let t := fun i j p => (changeGauge i j (emb p) : Matrix2) 0 0
                                                                                        let a := fun i (p : Saxis) =>
                                                                                          (aForm i 0 0 (emb p)).comp (mfderiv Iaxis I4 emb p)
                                                                                        (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) ∧
                                                                                        ContMDiff Iaxis I4 ∞ emb ∧
                                                                                        (∀ i (p : Saxis) (v : TangentSpace Iaxis p), p ∈ axisSet i →
                                                                                          ASDGeometry.normalProjection
                                                                                            (show E4 from mfderiv I4 𝓘(ℝ,Echart) (coord i) (emb p) (mfderiv Iaxis I4 emb p v)) = 0) ∧
                                                                                        (∀ i j p, p ∈ axisSet i → p ∈ axisSet j → ‖t i j p‖ = 1) ∧
                                                                                        (∀ i j, ContMDiffOn Iaxis 𝓘(ℝ, ℂ) ∞ (t i j) (axisSet i ∩ axisSet j)) ∧
                                                                                        (∀ (θ : S), ASDGeometry.normalProjection θ.1 = 0 →
                                                                                          ∃ p : Saxis, emb p = RoundS4CyclicGeometry.chartInfinity ((Rb * rcmp) • θ.1) ∧
                                                                                            p ∈ axisSet true ∧ p ∈ axisSet false ∧ t true false p = (cUp θ : Matrix2) 0 0) ∧
                                                                                        ∃ (Zlineℝ : VectorBundleCore ℝ Saxis ℂ Bool) (Zlineℂ : VectorBundleCore ℂ Saxis ℂ Bool),
                                                                                          Zlineℝ.toFiberBundleCore = Zlineℂ.toFiberBundleCore ∧
                                                                                          Zlineℝ.baseSet = axisSet ∧ Zlineℂ.baseSet = axisSet ∧
                                                                                          Zlineℝ.indexAt = axisIndex ∧ Zlineℂ.indexAt = axisIndex ∧
                                                                                          (∀ i j p (z : ℂ), Zlineℂ.coordChange i j p z = t i j p * z) ∧
                                                                                          (∀ i j p (z : ℂ), Zlineℝ.coordChange i j p z = Zlineℂ.coordChange i j p z) ∧
                                                                                          ∃ includeLine : ∀ p : Saxis,
                                                                                            Zlineℂ.Fiber p ≃L[ℂ] linePlus (emb p) (axisEquiv p).2,
                                                                                            (∀ i p (h : p ∈ axisSet i) (z : Zlineℂ.Fiber p),
                                                                                              (read i (emb p) h (includeLine p z).1) 0 =
                                                                                                ((Zlineℂ.localTriv i) (⟨p,z⟩ : Zlineℂ.TotalSpace)).2) ∧
                                                                                            ∃ smLine : Zlineℝ.IsContMDiff Iaxis ∞,
                                                                                              letI : Zlineℝ.IsContMDiff Iaxis ∞ := smLine
                                                                                              letI : ∀ p : Saxis, NormedAddCommGroup (Zlineℝ.Fiber p) :=
                                                                                                fun _ => inferInstanceAs (NormedAddCommGroup ℂ)
                                                                                              letI : ∀ p : Saxis, NormedSpace ℝ (Zlineℝ.Fiber p) :=
                                                                                                fun _ => inferInstanceAs (NormedSpace ℝ ℂ)
                                                                                              ∃ nablaAxis : CovariantDerivative Iaxis ℂ Zlineℝ.Fiber,
                                                                                                CovariantDerivative.ContMDiffCovariantDerivative nablaAxis ∞ ∧
                                                                                                (∀ i p (v : TangentSpace Iaxis p), p ∈ axisSet i → star (a i p v) = -(a i p v)) ∧
                                                                                                (∀ (i : Bool) (σ : (p : Saxis) → Zlineℝ.Fiber p) (p : Saxis), p ∈ axisSet i →
                                                                                                  MDifferentiableAt Iaxis (Iaxis.prod 𝓘(ℝ,ℂ))
                                                                                                    (fun q : Saxis => (⟨q,σ q⟩ : Zlineℝ.TotalSpace)) p →
                                                                                                  ∀ v : TangentSpace Iaxis p,
                                                                                                    ((Zlineℝ.localTriv i) (⟨p,nablaAxis σ p v⟩ : Zlineℝ.TotalSpace)).2 =
                                                                                                      (mvfderiv Iaxis (fun q : Saxis => ((Zlineℝ.localTriv i) (⟨q,σ q⟩ : Zlineℝ.TotalSpace)).2) p v) +
                                                                                                        a i p v * ((Zlineℝ.localTriv i) (⟨p,σ p⟩ : Zlineℝ.TotalSpace)).2) ∧
                                                                                                ∃ gCont : Bool → Bool → Sphere4 → SU2,
                                                                                                  (∀ i j p, p ∈ W i → p ∈ W j → gCont i j p = gDown i j p) ∧
                                                                                                  (∀ i j p, p ∈ fixedAxis → p ∈ chartSet i → p ∈ chartSet j →
                                                                                                    gCont i j p = changeGauge i j p) ∧
                                                                                                  (∀ i j, ContinuousOn (gCont i j) (chartSet i ∩ chartSet j)) ∧
                                                                                                  let refPoint := fun (θ : S) =>
                                                                                                    RoundS4CyclicGeometry.chartInfinity ((Rb * rcmp) • θ.1)
                                                                                                  ∃ (qLink : S → S) (cCont : S → SU2),
                                                                                                    Topology.IsQuotientMap qLink ∧ Continuous cCont ∧
                                                                                                    (∀ θ, refPoint (qLink θ) = qCoarse (refPoint θ)) ∧
                                                                                                    (∀ θ, refPoint θ ∈ chartSet true ∧ refPoint θ ∈ chartSet false) ∧
                                                                                                    (∀ θ, cCont θ = gCont true false (refPoint θ)) ∧
                                                                                                    (∀ θ t, refPoint θ ∈ regularSet → argRow (refPoint θ) t →
                                                                                                      cCont (qLink θ) = (twist t)⁻¹ * cUp θ * twist t) ∧
                                                                                                    ∀ θ, ASDGeometry.normalProjection θ.1 = 0 →
                                                                                                      qLink θ = θ ∧ cCont θ = cUp θ)
                                                                                  ))))))))))) ∨
      (Tendsto normRatio atTop atTop ∧
       (∀ R : ℝ, 0 ≤ R →
         (∀ᶠ n in atTop,
           Pairwise (fun h j => Disjoint (orbit R n h) (orbit R n j)) ∧
           (∀ h, (∫ x in orbit R n h, q n x) = (∫ x in Metric.closedBall (0 : E4) R, q n x)) ∧
           (∫ x in ⋃ h, orbit R n h, q n x) =
             (ν : ℝ) * (∫ x in Metric.closedBall (0 : E4) R, q n x)) ∧
         Tendsto (fun n => ∫ x in ⋃ h, orbit R n h, q n x) atTop
           (𝓝 ((ν : ℝ) * (∫ x in Metric.closedBall (0 : E4) R, fEnergy x)))) ∧
       Tendsto (fun n => ∫ x in ⋃ h, orbit 1 n h, q n x) atTop (𝓝 ((ν : ℝ) * α)) ∧
       (ν : ℝ) * (∫ x, fEnergy x ∂(volume : Measure E4)) ≤ E₀)))

private abbrev returnedOriginalSuffix {P Q : Prop} (_ : P → Q) : Prop := Q

set_option linter.unusedVariables false in
def ExpectedWholeB2635 : Prop :=
  ∀ (m : ℕ)
    (basisColor :
      OrthonormalBasis (Fin m) ℝ
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (selectedOrder selectedWeight : ℕ) [selectedNeZero : NeZero selectedOrder]
    (O U : Set E4)
    (K₀ : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (θ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
    (g₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
    (A :
      ℕ →
        Fin 4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (J :
      ℕ →
        Fin 4 →
          Fin 4 →
            KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
              KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (E₀ : ℝ),
    let e := fun n =>
      KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.nativeCutoffEnergyDensity
        K₀ θ g₀ (A n) (J n);
    ∀
      (witness32 :
        Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2))
      (input42 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness57 : ℕ → ℕ) (witness59 : ℕ) (witness61 : ℝ)
      (witness63 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness64 : ℕ → ℝ) (input67 : ℝ)
      (witness71 :
        ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness72 :
        ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder →
          ℕ)
      (witness75 :
        ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder →
          ℕ →
            KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
              witness32)
      (witness76 :
        ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder →
          ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (witness80 : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness81 : ℕ)
      (witness83 :
        ↑↑witness80 →
          ℕ →
            KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
              witness32)
      (witness84 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness85 : witness84 ∈ witness80) (witness86 witness87 : ℕ → ℕ)
      (witness90 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (witness95 : ℕ → ℕ)
      (witness97 :
        Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) →
          KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombLimit
            (Metric.closedBall 0 (3 / 16)) m)
      (witness103 : ℕ → ℕ)
      (witness106 :
        Option
              (ℕ ×
                KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                  selectedOrder) ×
            Option
              (ℕ ×
                KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                  selectedOrder) →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
      (witness110 :
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder))
      (witness115 :
        Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            ↥KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
      (witness116 :
        Fin 4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    IsCompact K₀ → U ⊆ O → O ⊆ K₀ → Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) →
    (∀ x ∈ U, θ x = 1) → (∀ i j, ContinuousOn (fun x => g₀ x i j) K₀) →
    (∀ x ∈ K₀, (g₀ x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, nativeObservedEnergyDensity g₀ (A n) (J n) x) ≤ E₀) →
    input42 ∈ U → IsOpen U → Tendsto witness63 atTop (𝓝 input42) →
    Tendsto witness64 atTop (𝓝 0) → (∀ n, 0 < witness64 n) →
    StrictMono witness57 →
    let g := (fun n => witness86 (witness87 n) + witness81) ∘ witness95
    StrictMono g → StrictMono witness103 →
    let centerAll := fun i : Option (ℕ × DeckGroup selectedOrder) => i.elim witness84 witness71
    let p := fun i (y : E4) => input67⁻¹ • (y - centerAll i)
    let C := fun i => nativeLimitValue basisColor (witness97 i)
    let Fv := fun i y k l => input67⁻¹ ^ 2 •
      curvatureRow (fun t => C i t (p i y))
        (fun d t => derivativeRow (C i t) d (p i y)) k l
    let fEnergy := fun y => coordinateTwoSquare (Fv (witness110 y) y)
    let q := fun n x =>
      let j := g (witness103 n)
      (witness64 j)^4 * e (witness57 (j + witness59)) (witness63 j + witness64 j • x)
    (∀ W : Set E4, IsCompact W →
      Tendsto (fun n => ∫ x in W, ‖q n x - fEnergy x‖) atTop (𝓝 0)) →
    Integrable fEnergy (volume : Measure E4) →
    0 < witness61 → witness61 ≤ (∫ x, fEnergy x ∂(volume : Measure E4)) →
    returnedOriginalSuffix (@OriginalObservedAtlasFglobalSuffixReadsItsActualPhysicalQuotientGap.the_same_actual_fglobal_suffix_reads_its_physical_quotient_gap.{v}
      m basisColor selectedOrder selectedWeight selectedNeZero K₀ θ g₀
      A J E₀ witness32 input42 witness57 witness59 witness61
      witness63 witness64 input67 witness71 witness72 witness75 witness76 witness80
      witness81 witness83 witness84 witness85 witness86 witness87 witness90 witness95
      witness97 witness103 witness106 witness110 witness115 witness116) →
    @fglobalSuffixWithActualPuncturedMass.{v}
      m basisColor selectedOrder selectedWeight selectedNeZero U K₀ θ g₀
      A J E₀ witness32 input42 witness57 witness59 witness61
      witness63 witness64 input67 witness71 witness72 witness75 witness76 witness80
      witness81 witness83 witness84 witness85 witness86 witness87 witness90 witness95
      witness97 witness103 witness106 witness110 witness115 witness116

set_option linter.unusedVariables false in
def strictExpectedSuffixB2635 :=
    (fun
  (m : ℕ)
  (basisColor :
    OrthonormalBasis (Fin m) ℝ
      KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
  (selectedOrder selectedWeight : ℕ) [selectedNeZero : NeZero selectedOrder]
  (U₀ : Set E4)
  (K₀ : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
  (θ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
  (g₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
  (A :
    ℕ →
      Fin 4 →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
  (J :
    ℕ →
      Fin 4 →
        Fin 4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
  (E₀ : ℝ)
      (witness32 :
      Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2))
    (input42 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness57 : ℕ → ℕ) (witness59 : ℕ) (witness61 : ℝ)
    (witness63 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness64 : ℕ → ℝ) (input67 : ℝ)
    (witness71 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness72 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        ℕ)
    (witness75 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        ℕ →
          KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
            witness32)
    (witness76 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
    (witness80 : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness81 : ℕ)
    (witness83 :
      ↑↑witness80 →
        ℕ →
          KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
            witness32)
    (witness84 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness85 : witness84 ∈ witness80) (witness86 witness87 : ℕ → ℕ)
    (witness90 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
    (witness95 : ℕ → ℕ)
    (witness97 :
      Option
          (ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder) →
        KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombLimit
          (Metric.closedBall 0 (3 / 16)) m)
    (witness103 : ℕ → ℕ)
    (witness106 :
      Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) ×
          Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
    (witness110 :
      KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
        Option
          (ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder))
    (witness115 :
      Option
          (ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder) →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          ↥KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
    (witness116 :
      Fin 4 →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) =>
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let e := fun n =>
    KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.nativeCutoffEnergyDensity
      K₀ θ g₀ (A n) (J n)
  let rawObservedField := fun n => nativeObservedEnergyDensity g₀ (A n) (J n)
  let ν := selectedOrder
  let ell := selectedWeight
  let XAtlas := witness32
  let x₀ := input42
  let s₀ := witness57
  let N := witness59
  let α := witness61
  let y := witness63
  let ρ := witness64
  let baseIndex := fun n => s₀ (n + N)
  let baseMap := fun n (x : E4) => y n + ρ n • x
  let baseEnergy := fun n x => (ρ n)^4 * e (baseIndex n) (baseMap n x)
  let r := input67
  let I := ℕ × DeckGroup ν
  let K := Metric.closedBall (0 : E4) (3 / 16)
  let P := Metric.closedBall (0 : E4) (1 / 8)
  let z := witness71
  let N := witness72
  let s := witness75
  let v := witness76
  let centers := witness80
  let offset := witness81
  let sAtlas := witness83
  let c₀ := witness84
  let hc₀ := witness85
  let t₀ := witness86
  let r₀ := witness87
  let v₀ := witness90
  let i₀ : (↑centers : Set E4) := ⟨c₀, hc₀⟩
  let startAll := fun i : Option I => i.elim offset N
  let stageAll := fun i : Option I => i.elim (sAtlas i₀) s
  let centerAll := fun i : Option I => i.elim c₀ z
  let t := fun n => t₀ (r₀ n) + offset
  let r₁ := witness95
  let L := witness97
  let g := t ∘ r₁
  let T := fun i j (x : E4) => r⁻¹ • (centerAll i - centerAll j) + x
  let Uloc := Metric.ball (0 : E4) (1 / 8)
  let W := fun ij : Option I × Option I => Uloc ∩ T ij.1 ij.2 ⁻¹' Uloc
  let stored := fun i n => stageAll i (g n - startAll i)
  let u := fun i n => (stored i n).aGauge
  let a := fun i n k (x : E4) => ((stored i n).a k).val.1 x
  let J := fun i n l k (x : E4) => ((stored i n).a k).val.2 l x
  let ψ := fun n i (x : E4) => baseMap n (centerAll i) + (ρ n * r) • x
  let r₂ := witness103
  let H := witness106
  let aLim := fun i => nativeLimitValue basisColor (L i)
  let ι := Option I
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
  let I := 𝓘(ℝ, E)
  let s := fun (_ : ι) => r
  let f := fun (i : ι) (x : E4) => centerAll i + s i • x
  let p := fun (i : ι) (y : E4) => (s i)⁻¹ • (y - centerAll i)
  let Uphys := fun i => f i '' Uloc
  let h := fun (i j : ι) x => H (i, j) (p i x)
  let C := aLim
  let B := fun i k y => (s i)⁻¹ • C i k (p i y)
  let indexAt := witness110
  let Jcl := fun i d k => derivativeRow (C i k) d
  let Fcl := fun i x => curvatureRow (fun k => C i k x) (fun d k => Jcl i d k x)
  let Fv := fun i y k l => (s i)⁻¹ ^ 2 • Fcl i (p i y) k l
  let Bp := fun i k y => matrixRead (B i k y)
  let Fp := fun i => nativeMatrixCurvature (Bp i)
    (fun d k => derivativeRow (Bp i k) d)
  let fEnergy := fun y => coordinateTwoSquare (Fv (indexAt y) y)
  let q := fun n => baseEnergy (g (r₂ n))
  let observedWindowIndex := fun n => baseIndex (g (r₂ n))
  let observedWindowMap := fun n => baseMap (g (r₂ n))
  let Gu := witness115
  let Av := witness116
   let Am := fun k x => matrixRead (Av k x)
   let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
   let Fglobal := fun y k l => actualAd ((Gu (indexAt y) y)⁻¹) (Fv (indexAt y) y k l)
   Gu (indexAt 0) 0 = 1 ∧
   (∀ i, ContDiffOn ℝ ∞ (fun x => (Gu i x : Matrix2)) (Uphys i)) ∧
   (∀ i j x, x ∈ Uphys i → x ∈ Uphys j →
     (Gu i x : Matrix2) = h i j x * (Gu j x : Matrix2)) ∧
   (∀ k, ContDiff ℝ ∞ (Av k)) ∧
   (∀ i y, y ∈ Uphys i → ∀ k,
     Am k y = (((Gu i y)⁻¹ : SU2) : Matrix2) *
       (Bp i k y * (Gu i y : Matrix2) +
         derivativeRow (fun z => (Gu i z : Matrix2)) k y)) ∧
   (∀ i y, y ∈ Uphys i → ∀ k l,
     Fglobal y k l = actualAd ((Gu i y)⁻¹) (Fv i y k l)) ∧
   (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧
     Fglobal y k l = -Fglobal y l k) ∧
     ∀ p : Fin 6, Fglobal y (pairFirst p) (pairSecond p) +
     Fglobal y (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0) ∧
   (∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y) ∧
   Integrable (fun y => coordinateTwoSquare (Fglobal y)) (volume : Measure E4) ∧
  (let seq := fun n => g (r₂ n)
   let yseq := y ∘ seq
   let rseq := ρ ∘ seq
   let ψdeck := fun n (x : E4) => yseq n + rseq n • x
   let zAxis := fun n => x₀ + ASDGeometry.tangentialProjection (yseq n - x₀)
   let off := fun n => (rseq n)⁻¹ • (yseq n - zAxis n)
   let normRatio := fun n => ‖ASDGeometry.normalProjection (yseq n - x₀)‖ / rseq n
   let τdeck := actualFiniteDeckLift ν ell
   ∃ Odeck : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4,
     let Ddeck := fun h (x : E4) => x₀ + Odeck h (x - x₀)
     let Tdeck := fun n h (x : E4) => Odeck h (x + off n) - off n
     let orbit := fun (R : ℝ) n (h : DeckGroup ν) =>
       Tdeck n h '' Metric.closedBall (0 : E4) R
     (∀ k : ℤ, ∀ x : E4, Odeck (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
     (∀ k : ℤ, τdeck (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) ∧
     τdeck 1 = 1 ∧ (∀ h j, τdeck (h * j) = τdeck h * τdeck j) ∧
     (∀ n h x, ψdeck n (Tdeck n h x) = Ddeck h (ψdeck n x)) ∧
     (∀ n x, Tdeck n 1 x = x) ∧
     (∀ n h j x, Tdeck n (h * j) x = Tdeck n h (Tdeck n j x)) ∧
     (∀ n h, Isometry (Tdeck n h) ∧ Function.Surjective (Tdeck n h) ∧
       MeasurePreserving (Tdeck n h) (volume : Measure E4) (volume : Measure E4)) ∧
     (∀ h (K : Set E4), IsCompact K → ∀ᶠ n in atTop,
       (fun x => q n (Tdeck n h x)) =ᵐ[(volume : Measure E4).restrict K] q n) ∧
     ((∃ (sub : ℕ → ℕ) (b : E4),
       let Tlim := fun (h : DeckGroup ν) (x : E4) => Odeck h (x + b) - b
       StrictMono sub ∧ Tendsto (off ∘ sub) atTop (𝓝 b) ∧
       (∀ x, Tlim 1 x = x) ∧
       (∀ h j x, Tlim (h * j) x = Tlim h (Tlim j x)) ∧
       (∀ h, TendstoUniformly (fun n => Tdeck (sub n) h) (Tlim h) atTop) ∧
       (∀ h, MeasurePreserving (Tlim h) (volume : Measure E4) (volume : Measure E4)) ∧
       (∀ h x, fEnergy (Tlim h x) = fEnergy x) ∧
       (∀ h (S : Set E4), MeasurableSet S →
         (∫ x in Tlim h '' S, fEnergy x) = (∫ x in S, fEnergy x)) ∧
       (let axisMap := fun n (x : E4) => zAxis (sub n) + rseq (sub n) • x
        let qAxis := fun n (x : E4) => q (sub n) (x - off (sub n))
        let fAxis := fun (x : E4) => fEnergy (x - b)
        (∀ n, ASDGeometry.normalProjection (zAxis n - x₀) = 0) ∧
        (∀ n, ASDGeometry.tangentialProjection (off n) = 0) ∧
        ASDGeometry.tangentialProjection b = 0 ∧
        (∀ n x, axisMap n x = ψdeck (sub n) (x - off (sub n))) ∧
        (∀ n h x, axisMap n (Odeck h x) = Ddeck h (axisMap n x)) ∧
        (∀ n x, qAxis n x = (rseq (sub n)) ^ 4 *
          e (baseIndex (seq (sub n))) (axisMap n x)) ∧
        (∀ n, Integrable (qAxis n) (volume : Measure E4) ∧
          (∫ x, qAxis n x ∂(volume : Measure E4)) =
            (∫ x, q (sub n) x ∂(volume : Measure E4))) ∧
        (∀ (S : Set E4), IsCompact S →
          Tendsto (fun n => ∫ x in S, ‖qAxis n x - fAxis x‖ ∂(volume : Measure E4))
            atTop (𝓝 0)) ∧
        (∀ h (S : Set E4), IsCompact S → ∀ᶠ n in atTop,
          (fun x => qAxis n (Odeck h x)) =ᵐ[(volume : Measure E4).restrict S] qAxis n) ∧
        Continuous fAxis ∧ (∀ x, 0 ≤ fAxis x) ∧
        Integrable fAxis (volume : Measure E4) ∧
        (∀ h x, fAxis (Odeck h x) = fAxis x) ∧
        (∀ h (S : Set E4), MeasurableSet S →
          (∫ x in Odeck h '' S, fAxis x) = (∫ x in S, fAxis x)) ∧
        (∀ n, (∫ x in Metric.closedBall (off (sub n)) 1, qAxis n x) = α) ∧
        (∫ x in Metric.closedBall b 1, fAxis x) = α ∧
        (∫ x, fAxis x ∂(volume : Measure E4)) =
          (∫ x, fEnergy x ∂(volume : Measure E4))) ∧
       (let idx := fun n => r₂ (sub n)
        let move := fun n (d : DeckGroup ν) (i j : ι) (x : E4) =>
          p j (Tdeck (sub n) d (f i x))
        let moveLim := fun (d : DeckGroup ν) (i j : ι) (x : E4) =>
          p j (Tlim d (f i x))
        let Wlim := fun (d : DeckGroup ν) (i j : ι) =>
          Uloc ∩ (moveLim d i j) ⁻¹' Uloc
        let liftStage := fun n (d : DeckGroup ν) (i j : ι) (x : E4) =>
          u j (idx n) (move n d i j x) * τdeck d * (u i (idx n) x)⁻¹
        (∀ n d i j x, f j (move n d i j x) = Tdeck (sub n) d (f i x)) ∧
        (∀ n d i j x, ψ (seq (sub n)) j (move n d i j x) =
          Ddeck d (ψ (seq (sub n)) i x)) ∧
        (∀ n i j x, move n 1 i j x = T i j x) ∧
        (∀ n d d' i j k x, move n d' j k (move n d i j x) =
          move n (d' * d) i k x) ∧
        (∀ d i j, TendstoUniformly (fun n => move n d i j) (moveLim d i j) atTop) ∧
        (∀ d i j, IsOpen (Wlim d i j)) ∧
        (∀ d i j (S : Set E4), IsCompact S → S ⊆ Wlim d i j →
          ∀ᶠ n in atTop, MapsTo (move n d i j) S Uloc) ∧
        (∀ i j : ι, ∀ᶠ n in atTop,
          startAll i ≤ seq (sub n) ∧ startAll j ≤ seq (sub n)) ∧
        (∀ n i j x, (liftStage n 1 i j x : Matrix2) =
          (overlapGaugeValue (u i (idx n)) (u j (idx n) ∘ T i j) x)ᴴ) ∧
        (∀ n d d' i j k x,
          liftStage n d' j k (move n d i j x) * liftStage n d i j x =
            liftStage n (d' * d) i k x) ∧
        (let vAll := fun (i : ι) => i.elim v₀ v
         let w := fun n (i : ι) => vAll i (seq (sub n) - startAll i)
         let rows := fun (d : DeckGroup ν) (l k : Fin 4) =>
           (Odeck d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
         let input := fun n (i : ι) (k : Fin 4) (x : E4) =>
           (rseq (sub n) * r) •
             A (baseIndex (seq (sub n))) k (ψ (seq (sub n)) i x)
         let pulledGauge := fun n d i j x =>
           u j (idx n) (move n d i j x) * τdeck d
         let pulledA := fun n d i j k (x : E4) =>
           ∑ l : Fin 4, rows d l k • a j (idx n) l (move n d i j x)
         let pulledD := fun n d i j k (x : E4) =>
           (∑ l : Fin 4, rows d l k • (w n j).2.1 l (move n d i j x)) *
             (τdeck d : Matrix2)
         (∀ n i, weakMatrixSecond (w n i)) ∧
         (∀ d i j (S : Set E4), IsCompact S → S ⊆ Wlim d i j →
           ∀ᶠ n in atTop, ∀ᵐ x ∂((volume : Measure E4).restrict S),
             (w n i).1 x = (u i (idx n) x : Matrix2) ∧
             (w n j).1 (move n d i j x) = (u j (idx n) (move n d i j x) : Matrix2) ∧
             (∀ k, input n i k x =
               ∑ l : Fin 4, rows d l k •
                 actualAd (τdeck d)⁻¹ (input n j l (move n d i j x))) ∧
             (∀ k, (w n i).2.1 k x =
               (u i (idx n) x : Matrix2) * matrixRead (input n i k x) -
               matrixRead (a i (idx n) k x) * (u i (idx n) x : Matrix2)) ∧
             (∀ k, pulledD n d i j k x =
               (pulledGauge n d i j x : Matrix2) * matrixRead (input n i k x) -
               matrixRead (pulledA n d i j k x) * (pulledGauge n d i j x : Matrix2))) ∧
         (let fibreStage := fun n d i j x => (liftStage n d i j x : Matrix2)
          let pulledJ := fun n d i j l k (x : E4) =>
            ∑ t : Fin 4, ∑ s : Fin 4, (rows d t l * rows d s k) •
              J j (idx n) t s (move n d i j x)
          let D := fun n d i j =>
            overlapRelativeRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
          let Q := fun n d i j =>
            overlapRelativeSecondRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
              (pulledJ n d i j) (J i (idx n))
          (∀ d i j, ∃ C : ℝ, 0 ≤ C ∧
            ∀ W₀ : Set E4, IsOpen W₀ → IsCompact (closure W₀) →
              closure W₀ ⊆ Wlim d i j → ∀ᶠ n in atTop,
              let μ₀ := (volume : Measure E4).restrict W₀
              MatrixOverlapJet W₀ (fibreStage n d i j) (D n d i j) (Q n d i j) ∧
              (eLpNorm (fibreStage n d i j) 6 μ₀).toReal ≤ C ∧
              (∀ k, (eLpNorm (D n d i j k) 6 μ₀).toReal ≤ C) ∧
              (∀ l k, (eLpNorm (Q n d i j l k) 6 μ₀).toReal ≤ C)) ∧
          ∃ (rDeck : ℕ → ℕ)
            (KDeck : DeckGroup ν → ι → ι → ℕ → Set E4)
            (startDeck : DeckGroup ν → ι → ι → ℕ → ℕ)
            (LDeck : ∀ d i j k, OverlapWindowLimit (KDeck d i j k))
            (liftLim : DeckGroup ν → ι → ι → E4 → Matrix2)
            (liftRows : DeckGroup ν → ι → ι → Fin 4 → E4 → Matrix2),
            StrictMono rDeck ∧
            (∀ d i j, IsActualOverlapCompactExhaustion (Wlim d i j) (KDeck d i j)) ∧
            (∀ d i j k,
              OverlapWindowLimitOf
                (fun n => fibreStage (rDeck (startDeck d i j k + n)) d i j)
                (fun n => D (rDeck (startDeck d i j k + n)) d i j) (LDeck d i j k)) ∧
            (∀ d i j, ContinuousOn (liftLim d i j) (Wlim d i j) ∧
              ∀ l, ContinuousOn (liftRows d i j l) (Wlim d i j)) ∧
            (∀ d i j k,
              EqOn (onAmbient (LDeck d i j k).value) (liftLim d i j)
                (interior (KDeck d i j k)) ∧
              ∀ l, EqOn (onAmbient ((LDeck d i j k).firstValue l)) (liftRows d i j l)
                (interior (KDeck d i j k))) ∧
            (∀ d i j x, x ∈ Wlim d i j →
              liftLim d i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ i j x, moveLim 1 i j x = T i j x) ∧
            (∀ d d' i j k x,
              moveLim d' j k (moveLim d i j x) = moveLim (d' * d) i k x) ∧
            (∀ i j x, x ∈ Wlim 1 i j → liftLim 1 i j x = (H (i,j) x)ᴴ) ∧
            (∀ i x, x ∈ Uloc → liftLim 1 i i x = 1) ∧
            (∀ d d' i j k x,
              x ∈ Wlim d i j → moveLim d i j x ∈ Wlim d' j k →
              liftLim d' j k (moveLim d i j x) * liftLim d i j x =
                liftLim (d' * d) i k x) ∧
            (let pulledLimit := fun d i j k x =>
               ∑ l : Fin 4, rows d l k • aLim j l (moveLim d i j x)
             ∀ d i j,
               ContDiffOn ℝ ∞ (liftLim d i j) (Wlim d i j) ∧
               (∀ k, ContDiffOn ℝ ∞ (liftRows d i j k) (Wlim d i j)) ∧
               ∀ k x, x ∈ Wlim d i j →
                 derivativeRow (liftLim d i j) k x = liftRows d i j k x ∧
                 liftRows d i j k x =
                   overlapRelativeRow (liftLim d i j) (pulledLimit d i j) (aLim i) k x) ∧
            ∃ Λ : DeckGroup ν → E4 → SU2,
              let globalMatrix := fun d x => (Λ d x : Matrix2)
              let transformedA := fun d (k : Fin 4) y =>
                ∑ l : Fin 4, rows d l k • Av l (Tlim d y)
              (∀ d (y : E4) i j, y ∈ Uphys i → Tlim d y ∈ Uphys j →
                globalMatrix d y =
                  ((Gu j (Tlim d y))⁻¹ : SU2).val *
                    liftLim d i j (p i y) * (Gu i y : Matrix2)) ∧
              (∀ d, ContDiff ℝ ∞ (globalMatrix d)) ∧
              (∀ y, Λ 1 y = 1) ∧
              (∀ d d' y, Λ d' (Tlim d y) * Λ d y = Λ (d' * d) y) ∧
              (∀ d k y,
                derivativeRow (globalMatrix d) k y =
                  overlapRelativeRow (globalMatrix d) (transformedA d) Av k y) ∧
              (let axisA := fun k x => Av k (x - b)
               let axisF := fun x k l => Fglobal (x - b) k l
               let axisLift := fun d x => Λ d (x - b)
               let axisMatrix := fun d x => (axisLift d x : Matrix2)
               let axisAread := fun k x => matrixRead (axisA k x)
               let axisPullA := fun d (k : Fin 4) x =>
                 ∑ l : Fin 4, rows d l k • axisA l (Odeck d x)
               let axisPullF := fun d x (k l : Fin 4) =>
                 ∑ i : Fin 4, ∑ j : Fin 4,
                   (rows d i k * rows d j l) • axisF (Odeck d x) i j
               (∀ k, ContDiff ℝ ∞ (axisA k)) ∧
               (∀ d, ContDiff ℝ ∞ (axisMatrix d)) ∧
               (∀ x, axisLift 1 x = 1) ∧
               (∀ d d' x, axisLift d' (Odeck d x) * axisLift d x = axisLift (d' * d) x) ∧
               (∀ d k x, derivativeRow (axisMatrix d) k x =
                 overlapRelativeRow (axisMatrix d) (axisPullA d) axisA k x) ∧
               (∀ x k l, matrixRead (axisF x k l) =
                 nativeMatrixCurvature axisAread (fun j k => derivativeRow (axisAread k) j) k l x) ∧
               (∀ x (q : Fin 6), axisF x (pairFirst q) (pairSecond q) +
                 axisF x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
               (∀ d x k l, axisPullF d x k l = actualAd (axisLift d x) (axisF x k l)) ∧
               (∀ x, coordinateTwoSquare (axisF x) = fEnergy (x - b)) ∧
               (∀ d x, ASDGeometry.normalProjection x = 0 →
                 Matrix.trace (axisMatrix d x) =
                   Matrix.trace (τdeck d : Matrix2)) ∧
               ∃ (Q : SU2) (P : E4 → ℝ → Matrix2) (Ru : E4 → SU2)
                 (Arad : Fin 4 → E4 → V),
                 let radRead := fun k x => matrixRead (Arad k x)
                 let Frad := fun x k l => actualAd (Ru x)⁻¹ (axisF x k l)
                 (∀ d, axisLift d 0 * Q = Q * τdeck d) ∧
                 (∀ x, P x 0 = (Q : Matrix2) ∧
                   ∀ t ∈ Icc (0 : ℝ) 1, P x t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                     HasDerivWithinAt (P x)
                       (-((∑ k : Fin 4, x k • matrixRead (axisA k (t • x))) * P x t))
                       (Icc (0 : ℝ) 1) t) ∧
                 (∀ x, (Ru x : Matrix2) = P x 1) ∧
                 Ru 0 = Q ∧
                 ContDiff ℝ ∞ (fun x => (Ru x : Matrix2)) ∧
                 (∀ d x, axisLift d x * Ru x = Ru (Odeck d x) * τdeck d) ∧
                 (∀ k, ContDiff ℝ ∞ (Arad k)) ∧
                 (∀ k x, radRead k x = (((Ru x)⁻¹ : SU2) : Matrix2) *
                   (matrixRead (axisA k x) * (Ru x : Matrix2) +
                     derivativeRow (fun z => (Ru z : Matrix2)) k x)) ∧
                 (∀ d k x, (∑ l : Fin 4, rows d l k • Arad l (Odeck d x)) =
                   actualAd (τdeck d) (Arad k x)) ∧
                 (∀ x, (∀ k l, matrixRead (Frad x k l) =
                     nativeMatrixCurvature radRead (fun j k => derivativeRow (radRead k) j) k l x ∧
                   Frad x k l = -Frad x l k) ∧
                   (∀ q : Fin 6, Frad x (pairFirst q) (pairSecond q) +
                     Frad x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                   coordinateTwoSquare (Frad x) = fEnergy (x - b)) ∧
                 (let Pstar := {x : E4 | x ≠ 0}
                  let Ainv := fun (k : Fin 4) x =>
                    ∑ l : Fin 4, jacobian x l k • Arad l (transition x)
                  let Finv := fun x (k l : Fin 4) =>
                    ∑ i : Fin 4, ∑ j : Fin 4,
                      (jacobian x i k * jacobian x j l) • Frad (transition x) i j
                  let AinvRead := fun k x => matrixRead (Ainv k x)
                  let fInv := fun x => ((‖x‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition x - b)
                  Function.Involutive transition ∧
                  (∀ d x, transition (Odeck d x) = Odeck d (transition x)) ∧
                  (∀ k, ContDiffOn ℝ ∞ (Ainv k) Pstar) ∧
                  (∀ x ∈ Pstar,
                    (∀ k l, matrixRead (Finv x k l) =
                      nativeMatrixCurvature AinvRead (fun j k => derivativeRow (AinvRead k) j) k l x ∧
                      Finv x k l = -Finv x l k) ∧
                    (∀ q : Fin 6, Finv x (pairFirst q) (pairSecond q) +
                      Finv x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                    coordinateTwoSquare (Finv x) = fInv x) ∧
                  (∀ d k x, x ∈ Pstar →
                    (∑ l : Fin 4, rows d l k • Ainv l (Odeck d x)) =
                      actualAd (τdeck d) (Ainv k x)) ∧
                  (∀ d x k l, x ∈ Pstar →
                    (∑ i : Fin 4, ∑ j : Fin 4, (rows d i k * rows d j l) • Finv (Odeck d x) i j) =
                      actualAd (τdeck d) (Finv x k l)) ∧
                  (∀ Q : Set E4, MeasurableSet Q → Q ⊆ Pstar →
                    IntegrableOn fInv Q (volume : Measure E4) ∧
                    (∫ x in Q, fInv x ∂(volume : Measure E4)) =
                      (∫ y in transition '' Q, fEnergy (y - b) ∂(volume : Measure E4))) ∧
                  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
                    ∀ Q : Set E4, MeasurableSet Q → Q ⊆ Pstar ∩ Metric.ball (0 : E4) δ →
                    0 ≤ (∫ x in Q, fInv x ∂(volume : Measure E4)) ∧
                    (∫ x in Q, fInv x ∂(volume : Measure E4)) < ε) ∧
                  (∃ (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (tr : KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.BoundaryTrace 2 X) (δg ε C : ℝ),
                    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.actualTraceGraph X tr ∧ IsClosed (X : Set (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) ∧ CompleteSpace X ∧
                    0 < δg ∧ 0 < ε ∧ 0 < C ∧
                    ∀ (ρ : ℝ), 0 < ρ →
                      let a : ℝ := 1/4
                      let a' : ℝ := 1/2
                      let b' : ℝ := 1
                      let b : ℝ := 2
                      let band := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a' ≤ ‖x‖ ∧ ‖x‖ ≤ b'}
                      let outer := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a < ‖x‖ ∧ ‖x‖ < b}
                      let B := Ainv
                      let Gv := fun i j x => Finv x i j
                      let Br := fun (r : ℝ) i x => r • B i (r • x)
                      let Gr := fun (r : ℝ) i j x => r ^ 2 • Gv i j (r • x)
                      let g : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField := fun _ => 1
                      let d : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ := fun _ => 1
                      ∃ (s δ : ℝ) (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), 0 < s ∧ s ≤ 1 ∧ 0 < δ ∧ δ * b ≤ ρ⁻¹ ∧
                        (centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ⊆ band ∧ band ⊆ ⋃ c ∈ centers, Metric.ball c (s / 8) ∧
                        (∀ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x) '' KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.ClosedBall ⊆ outer) ∧
                        ∃ R : ℝ, 0 < R ∧ R < δ ∧
                        (⋃ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n}) =
                          Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) R \ {0} ∧
                        (∀ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n} ⊆
                          ⋃ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (R / (2 : ℝ)^n) • (c + s • x)) ''
                            Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1/8)) ∧
                        (let rad := fun n : ℕ => R / (2 : ℝ)^n
                         let ann := fun n : ℕ => {x : E4 | rad n / 4 < ‖x‖ ∧ ‖x‖ < 2 * rad n}
                         let patch := fun n (c x : E4) => rad n • (c + s • x)
                         let invEnergy := fun (x : E4) => coordinateTwoSquare (fun i j => Gv i j x)
                         let patchEnergy := fun n (c x : E4) =>
                           coordinateTwoSquare (fun i j => (rad n * s)^2 • Gv i j (patch n c x))
                         (∀ x : E4, x ≠ 0 →
                           invEnergy x = fInv x) ∧
                         Measurable invEnergy ∧
                         IntegrableOn invEnergy (Metric.ball (0 : E4) (2 * R))
                           (volume : Measure E4) ∧
                         (∀ n, 0 < rad n ∧ rad n ≤ R ∧ rad (n+1) = rad n / 2) ∧
                         (∀ n, IsOpen (ann n)) ∧
                         (∀ n m, n + 3 ≤ m → Disjoint (ann n) (ann m)) ∧
                         (∀ n c, c ∈ centers → patch n c '' ClosedBall ⊆ ann n) ∧
                         (∀ n m c b, c ∈ centers → b ∈ centers →
                           let M := fun x : E4 => s⁻¹ • (((rad n / rad m) • (c + s • x)) - b)
                           (∀ x, patch m b (M x) = patch n c x) ∧
                           (∀ x, s⁻¹ • (((rad m / rad n) • (b + s • M x)) - c) = x)) ∧
                         (∀ n c, c ∈ centers → ∀ Q : Set E4, MeasurableSet Q → Q ⊆ ClosedBall →
                           IntegrableOn (patchEnergy n c) Q (volume : Measure E4) ∧
                           (∫ x in Q, patchEnergy n c x ∂(volume : Measure E4)) =
                             ∫ y in patch n c '' Q, invEnergy y ∂(volume : Measure E4)) ∧
                         (∑' n : ℕ, ∑ c ∈ centers, ∫⁻ x in ClosedBall,
                             ENNReal.ofReal (patchEnergy n c x) ∂(volume : Measure E4)) ≤
                           (3 : ℝ≥0∞) * (centers.card : ℝ≥0∞) *
                             (∫⁻ x in Metric.ball (0 : E4) (2 * R),
                               ENNReal.ofReal (invEnergy x) ∂(volume : Measure E4)) ∧
                         (∑' n : ℕ, ∑ c ∈ centers, ∫⁻ x in ClosedBall,
                             ENNReal.ofReal (patchEnergy n c x) ∂(volume : Measure E4)) < ⊤ ∧
                         Summable (fun n : ℕ => ∑ c ∈ centers, ∫ x in ClosedBall,
                           patchEnergy n c x ∂(volume : Measure E4))) ∧
                        ∃ (N₀ : ℕ) (Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec Csup : ℝ),
                          0 < Eboot ∧ 0 ≤ Zboot ∧ 0 ≤ Qboot ∧ 0 < Cboot₃ ∧ 0 < Cboot₆ ∧ 0 < CbootSec ∧ 0 < Csup ∧
                        ∃ (Asmall : ℕ → ↥(centers : Set E4) → Fin 4 → E4 → V)
                          (Usmall : ℕ → ↥(centers : Set E4) → E4 → SU2),
                          let Wpatch := Metric.ball (0 : E4) (1 / 8)
                          let patchMap := fun (c : (centers : Set E4)) (x : E4) => c.1 + s • x
                          let movePatch := fun (d : DeckGroup ν) (c c' : (centers : Set E4)) (x : E4) =>
                            s⁻¹ • (Odeck d (patchMap c x) - c'.1)
                          let patchOverlap := fun d c c' => Wpatch ∩ (movePatch d c c') ⁻¹' Wpatch
                          let patchLift := fun n (d : DeckGroup ν) c c' x =>
                            Usmall n c' (movePatch d c c' x) * τdeck d * (Usmall n c x)⁻¹
                          let patchLiftMatrix := fun n d c c' x => (patchLift n d c c' x : Matrix2)
                          let patchPull := fun n d c c' k x =>
                            ∑ l : Fin 4, rows d l k • Asmall n c' l (movePatch d c c' x)
                          let patchJet := fun n c j k => derivativeRow (Asmall n c k) j
                          let patchPullJet := fun n d c c' j k x =>
                            ∑ p : Fin 4, ∑ l : Fin 4, (rows d p j * rows d l k) • patchJet n c' p l (movePatch d c c' x)
                          let liftJet := fun n d c c' k => derivativeRow (patchLiftMatrix n d c c') k
                          let liftJet₂ := fun n d c c' j k => derivativeRow (liftJet n d c c' k) j
                          (∀ (n : ℕ), let r := R / (2 : ℝ)^n
                          ∀ c (hc : c ∈ centers),
                          let ψ := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x
                          let J := fun l k x =>
                            fderiv ℝ (Br r k) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis l)
                          let H := fun i j x => s ^ 2 • Gr r i j (ψ x)
                          let energy := fun x => KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (fun i j => H i j x)
                          ∃ (Ain a : Fin 4 → X) (Fchart : KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots.Curvature 2)
                            (v : KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet) (U : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (a₄ : Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ),
                            (∀ i, (fun x => (Ain i).val.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s • Br r i (ψ x)) ∧
                            (∀ j i, (fun x => (Ain i).val.2 j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s ^ 2 • J j i (ψ x)) ∧
                            (∀ i j, (fun x => Fchart i j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] H i j) ∧
                            Integrable energy KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ ∧
                            KnotHolonomy.ProofExecution20261113.OriginalWeakCurvatureKeepsItsActualWeightedEnergy.actualWeakBallCurvatureEnergy g d Fchart = ENNReal.ofReal (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
                            (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) < ε ^ 2 ∧
                            KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond v ∧ Measurable U ∧
                            ((fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => v.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
                            (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i, v.2.1 i x =
                              (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((Ain i).val.1 x) -
                                KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((a i).val.1 x) * (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
                            KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.traceNormal tr (KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows.normalFromGram g) a =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
                            KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.metricDelta d g (fun i => (a i).val) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
                            (∀ i, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => a₄ i x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (a i).val.1 x) ∧
                            ‖a₄‖ < δg ∧ ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
                            (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
                              KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun k => (a k).val.1 x) (fun l k => (a k).val.2 l x) i j =
                                KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (U x) (H i j x)) ∧
                              (N₀ ≤ n → SamePhysicalLocalW16 basisColor a a₄
                                (fun _ => 1) Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec 0 ∧
                                let Asmooth := Asmall n ⟨c, hc⟩
                                  let Osmall := Metric.ball (0 : E4) (3 / 16)
                                  let Wsmall := Metric.ball (0 : E4) (1 / 8)
                                  let μsmall := (volume : Measure E4).restrict Wsmall
                                  let Jsmooth := fun j k => derivativeRow (Asmooth k) j
                                  let Fsmooth := fun x =>
                                    curvatureRow (fun k => Asmooth k x) (fun j k => Jsmooth j k x)
                                  (∀ k, ContDiffOn ℝ ∞ (Asmooth k) Osmall) ∧
                                  (∀ k x, x ∈ Wsmall → ‖Asmooth k x‖ ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                  (∀ j k, MemLp (Jsmooth j k) 6 μsmall ∧
                                    (eLpNorm (Jsmooth j k) 6 μsmall).toReal ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                  (∀ᵐ x ∂μsmall, (∀ k, Asmooth k x = (a k).val.1 x) ∧
                                    (∀ j k, Jsmooth j k x = (a k).val.2 j x) ∧
                                    ∀ i j, Fsmooth x i j = actualAd (U x) (H i j x)) ∧
                                  (∀ x ∈ Wsmall, (∑ i : Fin 4, Jsmooth i i x) = 0 ∧
                                    ∀ p : Fin 6, Fsmooth x (pairFirst p) (pairSecond p) +
                                      Fsmooth x (pairFirst (complementaryPair p))
                                        (pairSecond (complementaryPair p)) = 0) ∧
                                  let Usharp := Usmall n ⟨c, hc⟩
                                    let mat := fun x => (Usharp x : Matrix2)
                                    let source := fun k x => s • Br r k (ψ x)
                                    ContDiffOn ℝ ∞ mat Wsmall ∧
                                    mat =ᵐ[μsmall] (fun x => (U x : Matrix2)) ∧
                                    (∀ x ∈ Wsmall, ∀ k,
                                      derivativeRow mat k x =
                                        mat x * matrixRead (source k x) -
                                        matrixRead (Asmooth k x) * mat x) ∧
                                    (∀ᵐ x ∂μsmall, ∀ k,
                                      derivativeRow mat k x = v.2.1 k x) ∧
                                    (∀ x ∈ Wsmall, ∀ i j,
                                      Fsmooth x i j = actualAd (Usharp x) (H i j x)))) ∧                                              
                          (∀ d c c' x, patchMap c' (movePatch d c c' x) = Odeck d (patchMap c x)) ∧
                          (∀ d d' c c' c'' x, movePatch d' c' c'' (movePatch d c c' x) = movePatch (d' * d) c c'' x) ∧
                          (∀ n c x, patchLift n 1 c c x = 1) ∧
                          (∀ n d d' c c' c'' x,
                            patchLift n d' c' c'' (movePatch d c c' x) * patchLift n d c c' x =
                              patchLift n (d' * d) c c'' x) ∧
                          (∀ n, N₀ ≤ n → ∀ d c c',
                            IsOpen (patchOverlap d c c') ∧ Convex ℝ (patchOverlap d c c') ∧
                            ContDiffOn ℝ ∞ (patchLiftMatrix n d c c') (patchOverlap d c c') ∧
                            (∀ k x, x ∈ patchOverlap d c c' →
                              liftJet n d c c' k x =
                                overlapRelativeRow (patchLiftMatrix n d c c') (patchPull n d c c') (Asmall n c) k x) ∧
                            ∀ j k x, x ∈ patchOverlap d c c' →
                              liftJet₂ n d c c' j k x =
                                overlapRelativeSecondRow (patchLiftMatrix n d c c') (patchPull n d c c') (Asmall n c)
                                  (patchPullJet n d c c') (patchJet n c) j k x) ∧
                          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, N₀ ≤ N ∧ ∀ n, N ≤ n → ∀ d c c',
                            let vol := (volume : Measure E4).restrict (patchOverlap d c c')
                            (∀ x y, x ∈ patchOverlap d c c' → y ∈ patchOverlap d c c' →
                              ‖patchLiftMatrix n d c c' x - patchLiftMatrix n d c c' y‖ ≤ ε * dist x y) ∧
                            (∀ k, MemLp (liftJet n d c c' k) 6 vol ∧
                              (eLpNorm (liftJet n d c c' k) 6 vol).toReal ≤ ε) ∧
                            (∀ j k, MemLp (liftJet₂ n d c c' j k) 6 vol ∧
                            (eLpNorm (liftJet₂ n d c c' j k) 6 vol).toReal ≤ ε)) ∧
                          ∃ (tShell : ℕ → ℕ)
                            (rowLim : DeckGroup ν → ↥(centers : Set E4) → ↥(centers : Set E4) → SU2),
                            StrictMono tShell ∧ (∀ n, N₀ ≤ tShell n) ∧
                            (∀ d c c', (patchOverlap d c c').Nonempty →
                              TendstoUniformlyOn (fun n => patchLiftMatrix (tShell n) d c c')
                                (fun _ => (rowLim d c c' : Matrix2)) atTop (patchOverlap d c c')) ∧
                            (∀ c, rowLim 1 c c = 1) ∧
                            (∀ d d' c c' c'' x, x ∈ patchOverlap d c c' →
                              movePatch d c c' x ∈ patchOverlap d' c' c'' →
                              rowLim d' c' c'' * rowLim d c c' = rowLim (d' * d) c c'') ∧
                            (∀ c x, x ∈ Wpatch → ASDGeometry.normalProjection (patchMap c x) = 0 →
                              ∃ J : SU2, ∀ d, rowLim d c c * J = J * τdeck d) ∧
                            ∃ (inner outer : ℝ) (frame : ↥(centers : Set E4) → E4 → SU2),
                              let annulus := {y : E4 | inner < ‖y‖ ∧ ‖y‖ < outer}
                              let chartDomain := fun c => annulus ∩ patchMap c '' Wpatch
                              0 < inner ∧ inner < 1 / 2 ∧ 1 < outer ∧ outer < 2 ∧
                              IsOpen annulus ∧ IsSimplyConnected annulus ∧
                              (∀ d, MapsTo (Odeck d) annulus annulus) ∧
                              (∀ y ∈ annulus, ∃ c, y ∈ chartDomain c) ∧
                              (∀ c y, y ∈ chartDomain c → ∀ᶠ z in 𝓝 y, frame c z = frame c y) ∧
                              (∀ c c' y, y ∈ chartDomain c → y ∈ chartDomain c' →
                                frame c' y = rowLim 1 c c' * frame c y) ∧
                              (∀ d c c' y, y ∈ chartDomain c → Odeck d y ∈ chartDomain c' →
                                rowLim d c c' * frame c y = frame c' (Odeck d y) * τdeck d) ∧
                              ∃ (Ntail : ℕ) (uAnn : ℕ → E4 → SU2) (aAnn : ℕ → Fin 4 → E4 → V),
                                let scale := fun n => R / (2 : ℝ) ^ (tShell n)
                                let rawAnn := fun n k x => scale n • Ainv k (scale n • x)
                                let rawAnnF := fun n x k l => (scale n)^2 • Finv (scale n • x) k l
                                let annRead := fun n k x => matrixRead (aAnn n k x)
                                let annCurv := fun n x k l => actualAd (uAnn n x) (rawAnnF n x k l)
                                let closedBand := {x : E4 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
                                let bandVolume := (volume : Measure E4).restrict closedBand
                                (∀ n, Ntail ≤ n →
                                  ContDiffOn ℝ ∞ (fun x => (uAnn n x : Matrix2)) annulus ∧
                                  (∀ k, ContDiffOn ℝ ∞ (aAnn n k) annulus) ∧
                                  (∀ d x, x ∈ annulus → uAnn n (Odeck d x) = τdeck d * uAnn n x * (τdeck d)⁻¹) ∧
                                  (∀ d k x, x ∈ annulus →
                                    (∑ l : Fin 4, rows d l k • aAnn n l (Odeck d x)) = actualAd (τdeck d) (aAnn n k x)) ∧
                                  (∀ k x, x ∈ annulus →
                                    derivativeRow (fun z => (uAnn n z : Matrix2)) k x =
                                      overlapRelativeRow (fun z => (uAnn n z : Matrix2)) (aAnn n) (rawAnn n) k x) ∧
                                  (∀ x ∈ annulus,
                                    (∀ k l, matrixRead (annCurv n x k l) =
                                      nativeMatrixCurvature (annRead n) (fun j k => derivativeRow (annRead n k) j) k l x ∧
                                      annCurv n x k l = -annCurv n x l k) ∧
                                    (∀ q : Fin 6, annCurv n x (pairFirst q) (pairSecond q) +
                                      annCurv n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                    coordinateTwoSquare (annCurv n x) = (scale n)^4 * fInv (scale n • x))) ∧
                                (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                  (∀ k x, x ∈ closedBand → ‖aAnn n k x‖ ≤ ε) ∧
                                  (∀ j k, MemLp (derivativeRow (aAnn n k) j) 6 bandVolume ∧
                                    (eLpNorm (derivativeRow (aAnn n k) j) 6 bandVolume).toReal ≤ ε)) ∧
                                  ∃ cutRadius : ℕ → Set.Ioi (0 : ℝ),
                                    let S := Metric.sphere (0 : E4) 1
                                    let surf : Measure S := (volume : Measure E4).toSphere
                                    let cAnn := fun n k (x : E4) => (3 / 4 : ℝ) • aAnn n k ((3 / 4 : ℝ) • x)
                                    let cJet := fun n j k => derivativeRow (cAnn n k) j
                                    let rcut := fun n => (cutRadius n : ℝ)
                                    let cutPoint := fun n (θ : S) => rcut n • θ.1
                                    let coeffTrace := fun n i (θ : S) => cAnn n i (cutPoint n θ)
                                    let dTrace := fun n j i (θ : S) => rcut n •
                                      (cJet n j i (cutPoint n θ) - θ.1 j • ∑ k : Fin 4, θ.1 k • cJet n k i (cutPoint n θ))
                                    let normalTrace := fun n (θ : S) => ∑ i : Fin 4, θ.1 i • coeffTrace n i θ
                                    let tangentialTrace := fun n i (θ : S) => coeffTrace n i θ - θ.1 i • normalTrace n θ
                                    let projection := fun (j i : Fin 4) (θ : S) => (if j = i then (1 : ℝ) else 0) - θ.1 j * θ.1 i
                                    let dNormal := fun n j (θ : S) => ∑ i : Fin 4,
                                      (projection j i θ • coeffTrace n i θ + θ.1 i • dTrace n j i θ)
                                    let dTangential := fun n j i (θ : S) =>
                                      dTrace n j i θ - projection j i θ • normalTrace n θ - θ.1 i • dNormal n j θ
                                    let clutchRead := fun n (θ : S) => uAnn n ((3 / 4 : ℝ) • cutPoint n θ)
                                    let size₆ := fun (f : S → V) (ε : ℝ) => MemLp f 6 surf ∧ (eLpNorm f 6 surf).toReal ≤ ε
                                    (∀ n, Ntail ≤ n → (3 / 4 : ℝ) < rcut n ∧ rcut n < (5 / 4 : ℝ) ∧
                                      Continuous (fun θ => (clutchRead n θ : Matrix2)) ∧
                                      (∀ i θ, coeffTrace n i θ = tangentialTrace n i θ + θ.1 i • normalTrace n θ) ∧
                                      ∀ d (θ θ' : S), θ'.1 = Odeck d θ.1 →
                                        clutchRead n θ' = τdeck d * clutchRead n θ * (τdeck d)⁻¹ ∧
                                        normalTrace n θ' = actualAd (τdeck d) (normalTrace n θ) ∧
                                        ∀ k, (∑ l : Fin 4, rows d l k • tangentialTrace n l θ') =
                                          actualAd (τdeck d) (tangentialTrace n k θ)) ∧
                                    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                      size₆ (normalTrace n) ε ∧ (∀ i, size₆ (tangentialTrace n i) ε) ∧
                                      (∀ j, size₆ (dNormal n j) ε) ∧ (∀ j i, size₆ (dTangential n j i) ε)) ∧
                                    ∃ (cutoff : ℝ → ℝ) (unitRead : E4 → S),
                                      let fill := fun n i (x : E4) =>
                                        cutoff (‖x‖ / rcut n) •
                                          ((rcut n / ‖x‖) • tangentialTrace n i (unitRead x) +
                                            (unitRead x).1 i • normalTrace n (unitRead x))
                                      let fillJet := fun n j i => derivativeRow (fill n i) j
                                      let fillCurvature := fun n x i j =>
                                        curvatureRow (fun k => fill n k x) (fun l k => fillJet n l k x) i j
                                      let innerVolume := fun n => (volume : Measure E4).restrict (Metric.closedBall (0 : E4) (rcut n))
                                      let sizeAt := fun n (f : E4 → V) (p : ℝ≥0∞) (ε : ℝ) =>
                                        MemLp f p (innerVolume n) ∧ (eLpNorm f p (innerVolume n)).toReal ≤ ε
                                      ContDiff ℝ ∞ cutoff ∧
                                      (∀ t, 0 ≤ cutoff t ∧ cutoff t ≤ 1) ∧
                                      (∀ t ≤ (1 / 2 : ℝ), cutoff t = 0) ∧ (∀ t ≥ (3 / 4 : ℝ), cutoff t = 1) ∧
                                      (∀ x : E4, x ≠ 0 → (unitRead x).1 = ‖x‖⁻¹ • x) ∧
                                      (∀ n, Ntail ≤ n →
                                        (∀ i, ContDiff ℝ ∞ (fill n i) ∧ ∀ x, ‖x‖ ≤ rcut n / 2 → fill n i x = 0) ∧
                                        (∀ i θ, fill n i (cutPoint n θ) = coeffTrace n i θ) ∧
                                        (∀ d k x, (∑ l : Fin 4, rows d l k • fill n l (Odeck d x)) =
                                          actualAd (τdeck d) (fill n k x))) ∧
                                      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                        (∀ k, sizeAt n (fill n k) 2 ε ∧ sizeAt n (fill n k) 4 ε) ∧
                                        (∀ j k, sizeAt n (fillJet n j k) 2 ε) ∧
                                        (∀ i j, sizeAt n (fun x => fillCurvature n x i j) 2 ε)) ∧
                                      ∃ (gap : ℕ → ℝ) (radiusExt : ℕ → ℝ → ℝ) (outerField : ℕ → Fin 4 → E4 → V),
                                        let Pout := {x : E4 | x ≠ 0}
                                        let physicalScale := fun n => (3 / 4 : ℝ) * (R / (2 : ℝ) ^ tShell n)
                                        let puncturedRaw := fun n i (x : E4) => physicalScale n • Ainv i (physicalScale n • x)
                                        let puncturedRawF := fun n x i j =>
                                          (physicalScale n) ^ 2 • Finv (physicalScale n • x) i j
                                        let outsideGauge := fun n (x : E4) =>
                                          uAnn n (((3 / 4 : ℝ) * radiusExt n ‖x‖) • (unitRead x).1)
                                        let outsideMatrix := fun n x => (outsideGauge n x : Matrix2)
                                        let outsideJet := fun n j k => derivativeRow (outerField n k) j
                                        let outsideF := fun n x i j =>
                                          curvatureRow (fun k => outerField n k x) (fun l k => outsideJet n l k x) i j
                                        (∀ n, Ntail ≤ n →
                                          0 < gap n ∧ (3 / 4 : ℝ) < rcut n - 2 * gap n ∧ rcut n + 2 * gap n < (5 / 4 : ℝ) ∧
                                          ContDiff ℝ ∞ (radiusExt n) ∧ (∀ t, (3 / 4 : ℝ) < radiusExt n t ∧ radiusExt n t < (5 / 4 : ℝ)) ∧
                                          (∀ t, |t - rcut n| < gap n → radiusExt n t = t) ∧
                                          (∀ t, rcut n + 2 * gap n ≤ t → radiusExt n t = rcut n) ∧
                                          ContDiffOn ℝ ∞ (outsideMatrix n) Pout ∧
                                          (∀ d x, x ∈ Pout → outsideGauge n (Odeck d x) =
                                            τdeck d * outsideGauge n x * (τdeck d)⁻¹) ∧
                                          (∀ x, x ∈ Pout → |‖x‖ - rcut n| < gap n →
                                            outsideGauge n x = uAnn n ((3 / 4 : ℝ) • x)) ∧
                                          (∀ (θ : S) t, rcut n + 2 * gap n ≤ t →
                                            outsideGauge n (t • θ.1) = clutchRead n θ) ∧
                                          (∀ k, ContDiffOn ℝ ∞ (outerField n k) Pout) ∧
                                          (∀ k x, x ∈ Pout → |‖x‖ - rcut n| < gap n → outerField n k x = cAnn n k x) ∧
                                          (∀ d k x, x ∈ Pout → (∑ l : Fin 4, rows d l k • outerField n l (Odeck d x)) =
                                            actualAd (τdeck d) (outerField n k x)) ∧
                                          (∀ k x, x ∈ Pout → derivativeRow (outsideMatrix n) k x =
                                            overlapRelativeRow (outsideMatrix n) (outerField n) (puncturedRaw n) k x) ∧
                                          (∀ x ∈ Pout,
                                            (∀ i j, outsideF n x i j = actualAd (outsideGauge n x) (puncturedRawF n x i j)) ∧
                                            (∀ q : Fin 6, outsideF n x (pairFirst q) (pairSecond q) +
                                              outsideF n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                            coordinateTwoSquare (outsideF n x) = (physicalScale n) ^ 4 * fInv (physicalScale n • x))) ∧
                                          (let physicalCut := fun n => physicalScale n * rcut n
                                           let coordinate := fun n (x : E4) => (physicalScale n)⁻¹ • x
                                           let joined := fun n k (x : E4) => (physicalScale n)⁻¹ •
                                             (if ‖x‖ ≤ physicalCut n then fill n k (coordinate n x) else outerField n k (coordinate n x))
                                           let joinedJet := fun n j k (x : E4) => ((physicalScale n)⁻¹) ^ 2 •
                                             (if ‖x‖ ≤ physicalCut n then fillJet n j k (coordinate n x) else outsideJet n j k (coordinate n x))
                                           let joinedF := fun n x i j =>
                                             curvatureRow (fun k => joined n k x) (fun l k => joinedJet n l k x) i j
                                           let joinedPlus := fun n (q : Fin 6) x =>
                                             joinedF n x (pairFirst q) (pairSecond q) +
                                               joinedF n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
                                           Tendsto physicalCut atTop (𝓝 0) ∧
                                           (∀ n, Ntail ≤ n → 0 < physicalCut n) ∧
                                           (∀ n, Ntail ≤ n → ∀ k x, ‖x‖ = physicalCut n →
                                             fill n k (coordinate n x) = outerField n k (coordinate n x)) ∧
                                           (∀ n, Ntail ≤ n → ∀ Rb : ℝ, 0 < Rb →
                                             let Kb := Metric.closedBall (0 : E4) Rb
                                             let Ob := Metric.ball (0 : E4) Rb
                                             let μb := (volume : Measure E4).restrict Kb
                                             OriginalNativeAffineWeakRows Kb Ob (joined n) (joinedJet n) ∧
                                             (∀ i, MemLp (joined n i) 4 μb) ∧ (∀ i j, MemLp (fun x => joinedF n x i j) 2 μb) ∧
                                             Integrable (fun x => coordinateTwoSquare (joinedF n x)) μb) ∧
                                           (∀ n, Ntail ≤ n → ∀ d k x,
                                             (∑ l : Fin 4, rows d l k • joined n l (Odeck d x)) = actualAd (τdeck d) (joined n k x)) ∧
                                           (∀ n, Ntail ≤ n → ∀ x, physicalCut n < ‖x‖ →
                                             (∀ i j, joinedF n x i j = actualAd (outsideGauge n (coordinate n x)) (Finv x i j)) ∧
                                             (∀ q, joinedPlus n q x = 0) ∧ coordinateTwoSquare (joinedF n x) = fInv x) ∧
                                           (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                             (∫ x in Metric.closedBall (0 : E4) (physicalCut n),
                                               coordinateTwoSquare (joinedF n x) ∂(volume : Measure E4)) ≤ ε ∧
                                             ∀ q, MemLp (joinedPlus n q) 2 (volume : Measure E4) ∧
                                               (eLpNorm (joinedPlus n q) 2 (volume : Measure E4)).toReal ≤ ε) ∧
                                             ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
                                               (X₃ : Submodule ℝ (Jet 3)) (tr₃ : BoundaryTrace 3 X₃) (P₃₂ : X₃ →L[ℝ] X₂)
                                               (εG δG CG δW EW ZW QW C₃W C₆W CsecW : ℝ),
                                               let flat : MetricField := fun _ => 1
                                               let density : E4 → ℝ := fun _ => 1
                                               let normal := normalFromGram flat
                                               actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X₃ tr₃ ∧
                                               IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X₃ : Set (Jet 3)) ∧
                                               CompleteSpace X₂ ∧ CompleteSpace X₃ ∧ sameTraceRead tr₂ tr₃ P₃₂ ∧
                                               0 < εG ∧ 0 < δG ∧ 0 < CG ∧
                                               0 < δW ∧ 0 < EW ∧ 0 ≤ ZW ∧ 0 ≤ QW ∧
                                               0 < C₃W ∧ 0 < C₆W ∧ 0 < CsecW ∧
                                               (∃ Rb : ℝ, Rb ∈ Ioo 0 1 ∧
                                                 let Kb := Metric.closedBall (0 : E4) Rb
                                                 IntegrableOn fInv Kb (volume : Measure E4) ∧
                                                 0 ≤ (∫ x in Kb, fInv x ∂(volume : Measure E4)) ∧
                                                 (∫ x in Kb, fInv x ∂(volume : Measure E4)) < εG ^ 2 / 2 ∧
                                                 CG * Real.sqrt (∫ x in Kb, fInv x ∂(volume : Measure E4)) < δW / 2) ∧
                                               ∀ Rb : ℝ, 0 < Rb →
                                                 let Kb := Metric.closedBall (0 : E4) Rb
                                                 let μb := (volume : Measure E4).restrict Kb
                                                 ∃ (Nsoft : ℕ) (soft : ℕ → Fin 4 → E4 → V),
                                                   let softJet := fun n j k => derivativeRow (soft n k) j
                                                   let softF := fun n x i j =>
                                                     curvatureRow (fun k => soft n k x) (fun l k => softJet n l k x) i j
                                                   let softPlus := fun n (q : Fin 6) x => softF n x (pairFirst q) (pairSecond q) +
                                                     softF n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
                                                   let small := fun (f : E4 → V) (p : ℝ≥0∞) (ε : ℝ) =>
                                                     MemLp f p μb ∧ (eLpNorm f p μb).toReal ≤ ε
                                                   let err := fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n
                                                   Ntail ≤ Nsoft ∧
                                                   (∀ n, Nsoft ≤ n → 4 * physicalCut n < Rb ∧
                                                     (∀ i, ContDiff ℝ ∞ (soft n i)) ∧
                                                     (∀ i x, 3 * physicalCut n ≤ ‖x‖ → soft n i x = joined n i x) ∧
                                                     (∀ i j x, 3 * physicalCut n < ‖x‖ → softF n x i j = joinedF n x i j) ∧
                                                     (∀ d k x, (∑ l : Fin 4, rows d l k • soft n l (Odeck d x)) =
                                                       actualAd (τdeck d) (soft n k x)) ∧
                                                     (∀ i, small (fun x => soft n i x - joined n i x) 2 (err n) ∧
                                                       small (fun x => soft n i x - joined n i x) 4 (err n)) ∧
                                                     (∀ j i, small (fun x => softJet n j i x - joinedJet n j i x) 2 (err n)) ∧
                                                     (∀ i j, small (fun x => softF n x i j - joinedF n x i j) 2 (err n))) ∧
                                                   (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Nsoft ≤ N ∧ ∀ n, N ≤ n → ∀ q,
                                                     small (softPlus n q) 2 ε) ∧
                                                   Tendsto (fun n => ∫ x, coordinateTwoSquare (softF n x) ∂μb) atTop
                                                     (𝓝 (∫ x, fInv x ∂μb))
                                                   ∧ (Rb ≤ 1 → (∫ x, fInv x ∂μb) < εG ^ 2 / 2 →
                                                     let normalized := fun n => dilatedConnection Rb (soft n)
                                                     let normalizedF := fun n x i j => originalCurvature (normalized n) i j x
                                                     ∃ (Ncg : ℕ) (v : ℕ → GaugeJet) (U : ℕ → E4 → SU2)
                                                       (a : ℕ → Fin 4 → X₃) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
                                                       (a₁₂ : ℕ → Fin 4 → Lp V 12 μ),
                                                       Nsoft ≤ Ncg ∧
                                                       (∀ n, Ncg ≤ n →
                                                         originalBallCurvatureEnergy flat density (normalized n) 1 =
                                                           ENNReal.ofReal (∫ x, coordinateTwoSquare (softF n x) ∂μb) ∧
                                                         originalBallCurvatureEnergy flat density (normalized n) 1 < ENNReal.ofReal (εG ^ 2) ∧
                                                         (∀ x i j, normalizedF n x i j = Rb ^ 2 • softF n (Rb • x) i j) ∧
                                                         weakJet (v n) ∧ Measurable (U n) ∧ ContinuousOn (U n) ClosedBall ∧
                                                         ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (U n x : Matrix2)) ∧
                                                         (∀ d x, x ∈ ClosedBall → U n (Odeck d x) = τdeck d * U n x * (τdeck d)⁻¹) ∧
                                                         (∀ᵐ x ∂μ, actualGaugeRows (U n x) (fun i => normalized n i x)
                                                           (fun k i => direction (normalized n i) k x) (fun i => (v n).2.1 i x)
                                                           (fun k i => (v n).2.2 i k x) (fun i => (a n i).val.1 x)
                                                           (fun k i => (a n i).val.2 k x)) ∧
                                                         traceNormal tr₃ normal (a n) =ᵐ[σ] (0 : Sphere → V) ∧
                                                         traceNormal tr₂ normal (fun i => P₃₂ (a n i)) =ᵐ[σ] (0 : Sphere → V) ∧
                                                         metricDelta density flat (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
                                                         (∀ i, ((fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
                                                           ((fun x : E4 => a₁₂ n i x) =ᵐ[μ] fun x => (a n i).val.1 x)) ∧
                                                         ‖a₄ n‖ < δG ∧
                                                         ‖(fun i => (P₃₂ (a n i)).val)‖ + ‖a₄ n‖ ≤
                                                           CG * Real.sqrt (originalBallCurvatureEnergy flat density (normalized n) 1).toReal ∧
                                                         (∀ᵐ x ∂μ, ∀ i j,
                                                           curvatureRow (fun k => (a n k).val.1 x) (fun l k => (a n k).val.2 l x) i j =
                                                             actualAd (U n x) (normalizedF n x i j))) ∧
                                                       (∀ q : Fin 6,
                                                         Tendsto (fun n => eLpNorm (fun x =>
                                                           curvatureRow (fun k => (a n k).val.1 x) (fun l k => (a n k).val.2 l x)
                                                             (pairFirst q) (pairSecond q) +
                                                           curvatureRow (fun k => (a n k).val.1 x) (fun l k => (a n k).val.2 l x)
                                                             (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))) 2 μ)
                                                           atTop (𝓝 0)) ∧
                                                       ∃ (sC : ℕ → ℕ) (w : Fin 4 → X₂) (w₄ : Fin 4 → Lp V 4 μ),
                                                         let wValue := fun i x => (w i).val.1 x
                                                         let wJet := fun j i x => (w i).val.2 j x
                                                         let wF := fun x i j => curvatureRow (fun k => wValue k x) (fun l k => wJet l k x) i j
                                                         StrictMono sC ∧ (∀ n, Ncg ≤ sC n) ∧
                                                         (∀ i, Tendsto (fun n => (P₃₂ (a (sC n) i)).val.1) atTop (𝓝 ((w i).val.1))) ∧
                                                         (∀ i, Tendsto (fun n => eLpNorm (fun x => (a (sC n) i).val.1 x - wValue i x) 3 μ) atTop (𝓝 0)) ∧
                                                         (∀ j i (L : Lp V 2 μ →L[ℝ] ℝ),
                                                           Tendsto (fun n => L ((P₃₂ (a (sC n) i)).val.2 j)) atTop (𝓝 (L ((w i).val.2 j)))) ∧
                                                         (∀ i, (fun x : E4 => w₄ i x) =ᵐ[μ] wValue i) ∧ ‖w₄‖ ≤ δG ∧
                                                         traceNormal tr₂ normal w =ᵐ[σ] (0 : Sphere → V) ∧
                                                         metricDelta density flat (fun i => (w i).val) =ᵐ[μ] (0 : E4 → V) ∧
                                                         (∀ q : Fin 6, (fun x => wF x (pairFirst q) (pairSecond q) +
                                                           wF x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))) =ᵐ[μ] (0 : E4 → V)) ∧
                                                         (∀ d i, (fun x => ∑ j : Fin 4, rows d j i • wValue j (Odeck d x)) =ᵐ[μ]
                                                           fun x => actualAd (τdeck d) (wValue i x)) ∧
                                                         (∀ Rinner : ℝ, 0 < Rinner →
                                                           ∀ᶠ n in atTop, 3 * physicalCut (sC n) < Rb * Rinner) ∧
                                                         (CG * Real.sqrt (∫ x, fInv x ∂μb) < δW / 2 →
                                                           ‖w₄‖ ≤ δW ∧ SamePhysicalLocalW16 basisColor w w₄ density EW ZW QW C₃W C₆W CsecW 0 ∧
                                                           ∃ Breg : Fin 4 → E4 → V,
                                                             let Oreg := Metric.ball (0 : E4) (3 / 16)
                                                             let Wreg := Metric.ball (0 : E4) (1 / 8)
                                                             let μreg := (volume : Measure E4).restrict Wreg
                                                             let Jreg := fun j i => derivativeRow (Breg i) j
                                                             let Freg := fun x i j => curvatureRow (fun k => Breg k x) (fun k l => Jreg k l x) i j
                                                             (∀ i, ContDiffOn ℝ ∞ (Breg i) Oreg) ∧
                                                             (∀ᵐ x ∂μreg, (∀ i, Breg i x = wValue i x) ∧
                                                               (∀ j i, Jreg j i x = wJet j i x) ∧ (∀ i j, Freg x i j = wF x i j)) ∧
                                                             (∀ x ∈ Wreg, (∑ i : Fin 4, Jreg i i x) = 0 ∧
                                                               ∀ q : Fin 6, Freg x (pairFirst q) (pairSecond q) +
                                                                 Freg x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                                             (∀ d i x, x ∈ Wreg →
                                                               (∑ j : Fin 4, rows d j i • Breg j (Odeck d x)) = actualAd (τdeck d) (Breg i x)) ∧
                                                             ∃ (Ncmp : ℕ) (Ccmp : ℝ) (Bseq : ℕ → Fin 4 → E4 → V),
                                                               let Ocmp : Set E4 := {x : E4 | (1 / 48 : ℝ) < ‖x‖ ∧ ‖x‖ < 7 / 64}
                                                               let μcmp := (volume : Measure E4).restrict Ocmp
                                                               let rcmp : ℝ := 1 / 16
                                                               let Jseq := fun n j i => derivativeRow (Bseq n i) j
                                                               let Fseq := fun n x i j => curvatureRow (fun k => Bseq n k x) (fun l k => Jseq n l k x) i j
                                                               let baseRead := fun i x => Rb • Ainv i (Rb • x)
                                                               let baseCurv := fun x i j => Rb ^ 2 • Finv (Rb • x) i j
                                                               let compare := fun n (x : E4) =>
                                                                 U (sC n) x * outsideGauge (sC n) (coordinate (sC n) (Rb • x))
                                                               let compareMat := fun n x => (compare n x : Matrix2)
                                                               0 < Ccmp ∧
                                                               (∀ n, Ncmp ≤ n →
                                                                 (∀ i, ContDiffOn ℝ ∞ (Bseq n i) Ocmp) ∧
                                                                 (∀ x ∈ Ocmp, ∀ i, ‖Bseq n i x‖ ≤ Ccmp) ∧
                                                                 (∀ j i, MemLp (Jseq n j i) 6 μcmp ∧ (eLpNorm (Jseq n j i) 6 μcmp).toReal ≤ Ccmp) ∧
                                                                 (∀ᵐ x ∂μcmp, (∀ i, Bseq n i x = (a (sC n) i).val.1 x) ∧
                                                                   ∀ j i, Jseq n j i x = (a (sC n) i).val.2 j x) ∧
                                                                 ContDiffOn ℝ ∞ (compareMat n) Ocmp ∧
                                                                 (∀ d x, x ∈ Ocmp → compare n (Odeck d x) =
                                                                   τdeck d * compare n x * (τdeck d)⁻¹) ∧
                                                                 (∀ k x, x ∈ Ocmp → derivativeRow (compareMat n) k x =
                                                                   compareMat n x * matrixRead (baseRead k x) - matrixRead (Bseq n k x) * compareMat n x) ∧
                                                                 (∀ j i, MemLp (derivativeRow (derivativeRow (compareMat n) i) j) 6 μcmp ∧
                                                                   (eLpNorm (derivativeRow (derivativeRow (compareMat n) i) j) 6 μcmp).toReal ≤ Ccmp) ∧
                                                                 (∀ x ∈ Ocmp, (∀ k, ‖derivativeRow (compareMat n) k x‖ ≤ Ccmp) ∧
                                                                   (∑ k : Fin 4, Jseq n k k x) = 0 ∧
                                                                   (∀ i j, Fseq n x i j = actualAd (compare n x) (baseCurv x i j))) ∧
                                                                 ∀ θ : S, compare n (rcmp • θ.1) =
                                                                   U (sC n) (rcmp • θ.1) * clutchRead (sC n) θ) ∧
                                                               (∀ i, Tendsto (fun n => eLpNorm (fun x => Bseq n i x - Breg i x) 3 μcmp) atTop (𝓝 0)) ∧
                                                               ∃ (sT : ℕ → ℕ) (Glim : E4 → SU2),
                                                                 let Kcmp : Set E4 := {x : E4 | (1 / 32 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 32}
                                                                 let Ocore : Set E4 := {x : E4 | (1 / 32 : ℝ) < ‖x‖ ∧ ‖x‖ < 3 / 32}
                                                                 let μcore := (volume : Measure E4).restrict Ocore
                                                                 let GlimMat := fun x => (Glim x : Matrix2)
                                                                 StrictMono sT ∧ (∀ k, Ncmp ≤ sT k) ∧
                                                                 ContinuousOn GlimMat Kcmp ∧
                                                                 TendstoUniformlyOn (fun k => compareMat (sT k)) GlimMat atTop Kcmp ∧
                                                                 ContDiffOn ℝ ∞ GlimMat Ocore ∧
                                                                 (∀ d x, x ∈ Kcmp → Glim (Odeck d x) = τdeck d * Glim x * (τdeck d)⁻¹) ∧
                                                                 (∀ i, Tendsto (fun k => eLpNorm
                                                                   (fun x => derivativeRow (compareMat (sT k)) i x - derivativeRow GlimMat i x) 3 μcore) atTop (𝓝 0)) ∧
                                                                 (∀ k x, x ∈ Ocore →
                                                                   derivativeRow GlimMat k x = GlimMat x * matrixRead (baseRead k x) -
                                                                     matrixRead (Breg k x) * GlimMat x) ∧
                                                                 (∀ x ∈ Ocore, ∀ i j, Freg x i j = actualAd (Glim x) (baseCurv x i j)) ∧
                                                                 TendstoUniformly
                                                                   (fun k (θ : S) =>
                                                                     ((U (sC (sT k)) (rcmp • θ.1) * clutchRead (sC (sT k)) θ : SU2) : Matrix2))
                                                                   (fun θ : S => GlimMat (rcmp • θ.1)) atTop ∧
                                                                 let Iseg := Set.Icc (0 : ℝ) 1
                                                                 let tzero : Iseg := ⟨0, by norm_num [Iseg]⟩
                                                                 let tone : Iseg := ⟨1, by norm_num [Iseg]⟩
                                                                 let hAux := fun k (t : Iseg) (θ : S) =>
                                                                   U (sC (sT k)) (((t : ℝ) * rcmp) • θ.1)
                                                                 let cUp : S → SU2 := fun θ => (Glim (rcmp • θ.1))⁻¹
                                                                 (∀ k, Continuous (fun p : Iseg × S => hAux k p.1 p.2) ∧
                                                                   (∀ θ : S, hAux k tzero θ = U (sC (sT k)) 0 ∧
                                                                     hAux k tone θ = U (sC (sT k)) (rcmp • θ.1)) ∧
                                                                   ∀ t d (θ θ' : S), θ'.1 = Odeck d θ.1 →
                                                                     hAux k t θ' = τdeck d * hAux k t θ * (τdeck d)⁻¹) ∧
                                                                 (∀ θ : S, cUp θ * Glim (rcmp • θ.1) = 1) ∧
                                                                 (∀ᶠ k in atTop, ∃ C : Iseg → S → SU2,
                                                                   Continuous (fun p : Iseg × S => C p.1 p.2) ∧
                                                                   (∀ θ : S, C tzero θ = (clutchRead (sC (sT k)) θ)⁻¹ ∧ C tone θ = cUp θ) ∧
                                                                   (∀ t d (θ θ' : S), θ'.1 = Odeck d θ.1 →
                                                                     C t θ' = τdeck d * C t θ * (τdeck d)⁻¹) ∧
                                                                   (0 < 2 * ell → 2 * ell < ν →
                                                                     ∀ t (θ : S), ASDGeometry.normalProjection θ.1 = 0 →
                                                                       let g := (C t θ : Matrix2)
                                                                       g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0‖ = 1)) ∧
                                                                 let Vinner := Metric.ball (0 : E4) (Rb * (3 / 32))
                                                                 let Vouter := Metric.ball (0 : E4) (32 / Rb)
                                                                 let Out : Set RoundS4CyclicGeometry.S4 := RoundS4CyclicGeometry.chartZero '' Vouter
                                                                 let Inn : Set RoundS4CyclicGeometry.S4 := RoundS4CyclicGeometry.chartInfinity '' Vinner
                                                                 let Vcut : Set E4 := {y : E4 | Rb / 32 < ‖y‖ ∧ ‖y‖ < Rb * (3 / 32)}
                                                                 let Ainner := fun i (y : E4) => Rb⁻¹ • Breg i (Rb⁻¹ • y)
                                                                 let Jinner := fun j i => derivativeRow (Ainner i) j
                                                                 let Finner := fun y i j => curvatureRow (fun k => Ainner k y) (fun k l => Jinner k l y) i j
                                                                 let innerGauge := fun (y : E4) => Glim (Rb⁻¹ • y)
                                                                 let innerGaugeMat := fun y => (innerGauge y : Matrix2)
                                                                 let chartClutch := fun (y : E4) => (innerGauge y)⁻¹
                                                                 IsOpen Out ∧ IsOpen Inn ∧ Out ∪ Inn = (Set.univ : Set RoundS4CyclicGeometry.S4) ∧
                                                                 Out ∩ Inn = RoundS4CyclicGeometry.chartInfinity '' Vcut ∧
                                                                 (∀ y ∈ Vcut, RoundS4CyclicGeometry.chartZeroOPH (RoundS4CyclicGeometry.chartInfinity y) =
                                                                   transition y) ∧
                                                                 (∀ i, ContDiffOn ℝ ∞ (Ainner i) Vinner) ∧
                                                                 (∀ y ∈ Vinner, (∑ i : Fin 4, Jinner i i y) = 0 ∧
                                                                   ∀ q : Fin 6, Finner y (pairFirst q) (pairSecond q) +
                                                                     Finner y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                                                 ContDiffOn ℝ ∞ innerGaugeMat Vcut ∧
                                                                 (∀ i y, y ∈ Vcut →
                                                                   derivativeRow innerGaugeMat i y =
                                                                     innerGaugeMat y * matrixRead (Ainv i y) - matrixRead (Ainner i y) * innerGaugeMat y) ∧
                                                                 (∀ y ∈ Vcut, ∀ i j, Finner y i j = actualAd (innerGauge y) (Finv y i j)) ∧
                                                                 (∀ d y, y ∈ Vcut → chartClutch (Odeck d y) = τdeck d * chartClutch y * (τdeck d)⁻¹) ∧
                                                                 (∀ θ : S, chartClutch ((Rb * rcmp) • θ.1) = cUp θ) ∧
                                                                 let chartSet := fun i : Bool => if i then Inn else Out
                                                                 let indexAt : RoundS4CyclicGeometry.S4 → Bool := by
                                                                   classical
                                                                   exact fun p => if p ∈ Out then false else true
                                                                 let changeGauge := fun (i j : Bool) (p : RoundS4CyclicGeometry.S4) =>
                                                                   if i = j then (1 : SU2)
                                                                   else if i then chartClutch (RoundS4CyclicGeometry.chartInfinityOPH p)
                                                                   else innerGauge (RoundS4CyclicGeometry.chartInfinityOPH p)
                                                                 let clutchMatrix := fun y : E4 => (chartClutch y : Matrix2)
                                                                 ContDiffOn ℝ ∞ clutchMatrix Vcut ∧
                                                                 (∀ k y, y ∈ Vcut →
                                                                   derivativeRow clutchMatrix k y =
                                                                     clutchMatrix y * matrixRead (Ainner k y) - matrixRead (Ainv k y) * clutchMatrix y) ∧
                                                                 ∃ (Zℝ : VectorBundleCore ℝ RoundS4CyclicGeometry.S4 ASDSectors.SU2Model Bool)
                                                                   (Zℂ : VectorBundleCore ℂ RoundS4CyclicGeometry.S4 ASDSectors.SU2Model Bool),
                                                                   Zℂ.baseSet = chartSet ∧ Zℝ.baseSet = chartSet ∧
                                                                   Zℂ.indexAt = indexAt ∧ Zℝ.indexAt = indexAt ∧
                                                                   (∀ i j p v, Zℂ.coordChange i j p v = Matrix.toEuclideanLin (changeGauge i j p : Matrix2) v) ∧
                                                                   (∀ i j p v, Zℝ.coordChange i j p v = Zℂ.coordChange i j p v) ∧
                                                                   (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
                                                                     (fun p => (changeGauge i j p : Matrix2) a b) (chartSet i ∩ chartSet j)) ∧
                                                                   (∀ i j p, Matrix.det (changeGauge i j p : Matrix2) = 1) ∧
                                                                   ∃ (hPhysicalUnitary : ∀ i j p v w, Inner.inner ℂ (Zℂ.coordChange i j p v) (Zℂ.coordChange i j p w) = Inner.inner ℂ v w),
                                                                   let Sphere4 := RoundS4CyclicGeometry.S4
                                                                   let Echart := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
                                                                   let Fphys := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
                                                                   let I4 := 𝓘(ℝ, Echart)
                                                                   let coord := fun (i : Bool) (p : Sphere4) =>
                                                                     if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p
                                                                   let actualFields := fun (i : Bool) k => if i then Ainner k else Arad k
                                                                   let coeff := fun (i : Bool) (a b : Fin 2) (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                     ∑ k : Fin 4, (show E4 from mfderiv I4 𝓘(ℝ, Echart) (coord i) p v) k •
                                                                       (matrixRead (actualFields i k (coord i p))) a b
                                                                   ∃ aForm : Bool → Fin 2 → Fin 2 → (p : Sphere4) → TangentSpace I4 p →L[ℝ] ℂ,
                                                                     let form := fun (i : Bool) (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                       Matrix.of (fun a b => aForm i a b p v)
                                                                     (∀ i a b p v, p ∈ chartSet i → aForm i a b p v = coeff i a b p v) ∧
                                                                     (∀ i a b, ContMDiffOn I4 (I4.prod 𝓘(ℝ, Echart →L[ℝ] ℂ)) ∞
                                                                       (fun p : Sphere4 => (⟨p, aForm i a b p⟩ :
                                                                         Bundle.TotalSpace (Echart →L[ℝ] ℂ) (fun p : Sphere4 => TangentSpace I4 p →L[ℝ] ℂ))) (chartSet i)) ∧
                                                                     (∀ i j p v, p ∈ chartSet i → p ∈ chartSet j →
                                                                       Matrix.of (fun l r : Fin 2 =>
                                                                         (show ℂ from mfderiv I4 𝓘(ℝ, ℂ) (fun p' => (changeGauge j i p' : Matrix2) l r) p v)) =
                                                                         (changeGauge j i p : Matrix2) * form j p v - form i p v * (changeGauge j i p : Matrix2)) ∧
                                                                     ∃ (hPhysicalCore : Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore),
                                                                     ∃ sm : Zℝ.IsContMDiff 𝓘(ℝ, Echart) ∞, ∃ Δ : Fphys [⋀^Fin 2]→L[ℂ] ℂ,
                                                                           (∀ v w : Fphys, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
                                                                           Δ ≠ 0 ∧
                                                                           (∀ v w : Fphys, ‖Δ ![v,w]‖ ^ 2 =
                                                                             ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖Inner.inner ℂ v w‖ ^ 2) ∧
                                                                           (∀ i j x, x ∈ chartSet i → x ∈ chartSet j → ∀ v w : Fphys,
                                                                             Inner.inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = Inner.inner ℂ v w ∧
                                                                             Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w])
                                                                           ∧ ∃ N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} Sphere4,
                                                                             ∃ (hPhysicalBundle : (
                                                                               N.Fiber = Zℝ.Fiber ∧
                                                                               HEq N.totalTopology Zℝ.toTopologicalSpace ∧
                                                                               HEq N.fiberBundle Zℝ.fiberBundle ∧
                                                                               HEq N.realVectorBundle Zℝ.vectorBundle ∧
                                                                               HEq N.complexVectorBundle Zℂ.vectorBundle ∧
                                                                               (∀ x : Sphere4, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup Fphys)) ∧
                                                                               (∀ x : Sphere4, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ Fphys)) ∧
                                                                               (∀ x : Sphere4, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ Fphys)) ∧
                                                                               (∀ x : Sphere4, HEq (N.determinant x) Δ)
                                                                             )),
                                                                             ∃ A : CovariantDerivative I4 Fphys N.Fiber,
                                                                               ∃ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
                                                                                 (hC : ∀ (f : Sphere4 → ℂ) (σ : (x : Sphere4) → N.Fiber x),
                                                                                 ContMDiff I4 𝓘(ℝ, ℂ) ∞ f →
                                                                                 ContMDiff I4 (I4.prod 𝓘(ℝ, Fphys)) ∞
                                                                                   (fun x => Bundle.TotalSpace.mk' Fphys x (σ x)) →
                                                                                 ∀ (x : Sphere4) (v : TangentSpace I4 x),
                                                                                   A (fun y => f y • σ y) x v =
                                                                                     f x • A σ x v + (mvfderiv I4 f x v) • σ x),
                                                                               ∃ (hPhysicalConnection : (
                                                                                 (∀ (s t : (p : Sphere4) → N.Fiber p),
                                                                                   ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (s p)) →
                                                                                   ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (t p)) →
                                                                                   ∀ (p : Sphere4) (v : TangentSpace I4 p),
                                                                                     mvfderiv I4 (fun q => Inner.inner ℂ (s q) (t q)) p v =
                                                                                       Inner.inner ℂ (A s p v) (t p) + Inner.inner ℂ (s p) (A t p v)) ∧
                                                                                 (∀ (s t : (p : Sphere4) → N.Fiber p),
                                                                                   ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (s p)) →
                                                                                   ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (t p)) →
                                                                                   ∀ (p : Sphere4) (v : TangentSpace I4 p),
                                                                                     mvfderiv I4 (fun q => N.determinant q ![s q,t q]) p v =
                                                                                       N.determinant p ![A s p v,t p] + N.determinant p ![s p,A t p v]) ∧
                                                                                 (∀ (a p : Sphere4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet),
                                                                                   S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt N A hA hC a p hp = 0)
                                                                               )),
                                                                               (letI : Zℝ.IsContMDiff I4 ∞ := sm;
                                                                                letI : ∀ x : Sphere4, NormedAddCommGroup (Zℝ.Fiber x) :=
                                                                                  fun _ => inferInstanceAs (NormedAddCommGroup Fphys);
                                                                                letI : ∀ x : Sphere4, NormedSpace ℝ (Zℝ.Fiber x) :=
                                                                                  fun _ => inferInstanceAs (NormedSpace ℝ Fphys);
                                                                                ∃ AZ : CovariantDerivative I4 Fphys Zℝ.Fiber,
                                                                                  HEq A AZ ∧
                                                                                  CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
                                                                                  (∀ (i : Bool) (σ : (x : Sphere4) → Zℝ.Fiber x) (x : Sphere4), x ∈ chartSet i →
                                                                                    MDifferentiableAt I4 (I4.prod 𝓘(ℝ, Fphys))
                                                                                      (fun y : Sphere4 => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
                                                                                    ∀ v : TangentSpace I4 x,
                                                                                      ((Zℝ.localTriv i) (⟨x, AZ σ x v⟩ : Zℝ.TotalSpace)).2 =
                                                                                        (show Fphys from mvfderiv I4
                                                                                          (fun y : Sphere4 => ((Zℝ.localTriv i) (⟨y, σ y⟩ : Zℝ.TotalSpace)).2) x v) +
                                                                                        Matrix.toEuclideanLin (form i x v)
                                                                                          (((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2)) ∧
                                                                                  protectedObservedWindow U₀
                                                                                    rawObservedField e q fEnergy
                                                                                    observedWindowIndex observedWindowMap) ∧
                                                                                let deckAngle := fun d : DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
                                                                                let move := fun d (p : Sphere4) => RoundS4CyclicGeometry.sphereRotate (deckAngle d) p
                                                                                (∀ p, move 1 p = p) ∧ (∀ d d' p, move (d' * d) p = move d' (move d p)) ∧
                                                                                (∀ d, ContMDiff I4 I4 ∞ (move d)) ∧
                                                                                (∀ p ∈ RoundS4CyclicGeometry.axis, ∀ d, move d p = p) ∧
                                                                                (∀ d i p, p ∈ chartSet i ↔ move d p ∈ chartSet i) ∧
                                                                                (∀ d i p, p ∈ chartSet i → coord i (move d p) = Odeck d (coord i p)) ∧
                                                                                (∀ d p, indexAt (move d p) = indexAt p) ∧
                                                                                (∀ d i j p, p ∈ chartSet i → p ∈ chartSet j →
                                                                                  changeGauge i j (move d p) = τdeck d * changeGauge i j p * (τdeck d)⁻¹) ∧
                                                                                ∃ (read : ∀ i p, p ∈ chartSet i → N.Fiber p ≃L[ℂ] Fphys)
                                                                                  (lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move d p)),
                                                                                  let totalLift := fun d (q : Bundle.TotalSpace Fphys N.Fiber) =>
                                                                                    (⟨move d q.1, lift d q.1 q.2⟩ : Bundle.TotalSpace Fphys N.Fiber)
                                                                                  (∀ i p (hp : p ∈ chartSet i),
                                                                                    HEq (fun z : N.Fiber p => read i p hp z)
                                                                                      (fun z : Zℂ.Fiber p => ((Zℂ.localTriv i) (⟨p,z⟩ : Zℂ.TotalSpace)).2)) ∧
                                                                                  (∀ d i p (hp : p ∈ chartSet i) (hm : move d p ∈ chartSet i) v,
                                                                                    read i (move d p) hm (lift d p v) =
                                                                                      Matrix.toEuclideanLin (τdeck d : Matrix2) (read i p hp v)) ∧
                                                                                  (∀ q, totalLift 1 q = q) ∧ (∀ d d' q, totalLift (d' * d) q = totalLift d' (totalLift d q)) ∧
                                                                                  (∀ d, ContMDiff (I4.prod 𝓘(ℝ,Fphys)) (I4.prod 𝓘(ℝ,Fphys)) ∞ (totalLift d)) ∧
                                                                                  (∀ d p v w, N.determinant (move d p) ![lift d p v, lift d p w] = N.determinant p ![v,w]) ∧
                                                                                  let actualGenerator := Multiplicative.ofAdd (1 : ZMod ν)
                                                                                  (0 < ν → move actualGenerator = RoundS4CyclicGeometry.sphereRotate (2 * Real.pi / (ν : ℝ))) ∧
                                                                                  ((totalLift actualGenerator)^[ν] = id) ∧
                                                                                  (∀ (d : DeckGroup ν) (σ : (p : Sphere4) → N.Fiber p),
                                                                                    ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞
                                                                                      (fun p => Bundle.TotalSpace.mk' Fphys p (σ p)) →
                                                                                    ∃ t : (p : Sphere4) → N.Fiber p,
                                                                                      ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞
                                                                                        (fun p => Bundle.TotalSpace.mk' Fphys p (t p)) ∧
                                                                                      (∀ p, t (move d p) = lift d p (σ p)) ∧
                                                                                      ∀ (p : Sphere4) (v : TangentSpace I4 p),
                                                                                        A t (move d p) (mfderiv I4 I4 (move d) p v) = lift d p (A σ p v)) ∧
                                                                                  (0 < ν → SameSelectedTwistedSpinGeneratorResults N ν move lift) ∧
                                                                                  And
                                                                                      (∀ (_hPos : 0 < 2 * ell) (_hLt : 2 * ell < ν),
                                                                                        let θselected : ℝ := 2 * Real.pi / (ν : ℝ)
                                                                                        let Rselected := RoundS4CyclicGeometry.sphereRotate θselected
                                                                                        let SmoothFund := fun s : (p : Sphere4) → N.Fiber p =>
                                                                                          ContMDiff I4 (I4.prod 𝓘(ℝ,Fphys)) ∞ (fun p => Bundle.TotalSpace.mk' Fphys p (s p))
                                                                                        let determinantLeibniz :=
                                                                                          ∀ (σ τ : (p : Sphere4) → N.Fiber p), SmoothFund σ → SmoothFund τ →
                                                                                            ∀ (p : Sphere4) (v : TangentSpace I4 p),
                                                                                              mvfderiv I4 (fun q => N.determinant q ![σ q, τ q]) p v =
                                                                                                N.determinant p ![A σ p v, τ p] + N.determinant p ![σ p, A τ p v]
                                                                                        ∃ hGen : move actualGenerator = Rselected,
                                                                                          ∃ (d : (p : Sphere4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (Rselected p))
                                                                                                (P : (p : Sphere4) → TwistedPlus N p ≃ₗᵢ[ℂ] TwistedPlus N (Rselected p))
                                                                                                (M : (p : Sphere4) → TwistedMinus N p ≃ₗᵢ[ℂ] TwistedMinus N (Rselected p)),
                                                                                                let D := fun q : Bundle.TotalSpace Fphys N.Fiber =>
                                                                                                  Bundle.TotalSpace.mk' Fphys (Rselected q.proj) (d q.proj q.snd)
                                                                                                let TP := fun z : Bundle.TotalSpace TensorModel (TwistedPlus N) =>
                                                                                                  Bundle.TotalSpace.mk' TensorModel (Rselected z.proj) (P z.proj z.snd)
                                                                                                let TM := fun z : Bundle.TotalSpace TensorModel (TwistedMinus N) =>
                                                                                                  Bundle.TotalSpace.mk' TensorModel (Rselected z.proj) (M z.proj z.snd)
                                                                                                ∃ hOriginalAxis : (
                                                                                                  (∀ (p : Sphere4) (x : N.Fiber p), d p x =
                                                                                                    cast (congrArg N.Fiber (congrFun hGen p)) (lift actualGenerator p x)) ∧
                                                                                                  ContMDiff ((𝓡 4).prod 𝓘(ℝ,Fphys)) ((𝓡 4).prod 𝓘(ℝ,Fphys)) ∞ D ∧
                                                                                                  D^[ν] = id ∧
                                                                                                  (∀ (σ : (p : Sphere4) → N.Fiber p), SmoothFund σ →
                                                                                                    ∃ tR : (p : Sphere4) → N.Fiber p, SmoothFund tR ∧
                                                                                                      (∀ p, tR (Rselected p) = d p (σ p)) ∧
                                                                                                      ∀ (p : Sphere4) (v : TangentSpace (𝓡 4) p),
                                                                                                        A tR (Rselected p) (mfderiv (𝓡 4) (𝓡 4) Rselected p v) = d p (A σ p v)) ∧
                                                                                                  (∀ (p : Sphere4) (z : NativePlus p) (x : N.Fiber p),
                                                                                                    P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θselected p z ⊗ₜ[ℂ] d p x) ∧
                                                                                                  (∀ (p : Sphere4) (z : NativeMinus p) (x : N.Fiber p),
                                                                                                    M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θselected p z ⊗ₜ[ℂ] d p x) ∧
                                                                                                  (∀ z, TP^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
                                                                                                  (∀ z, TM^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
                                                                                                  TP^[2 * ν] = id ∧ TM^[2 * ν] = id ∧
                                                                                                  (∀ p, HEq (d p) (lift actualGenerator p)) ∧
                                                                                                  determinantLeibniz ∧
                                                                                              (∀ p : Sphere4, Nonempty (S4StereographicMetric.E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : S4StereographicMetric.E5))ᗮ)) ∧
                                                                                              (∀ a : Sphere4,
                                                                                                let chart := S4LocalTwistedCharts.fundamentalChart N a
                                                                                                ∀ p ∈ chart.baseSet, ∀ v w : ASDSectors.SU2Model,
                                                                                                  N.determinant p ![chart.symmL ℂ p v, chart.symmL ℂ p w] =
                                                                                                    v 0 * w 1 - v 1 * w 0) ∧
                                                                                              let AxisGeom := ↥RoundS4CyclicGeometry.axis
                                                                                              let fixedDeck : (p : AxisGeom) → N.Fiber (p : Sphere4) ≃ₗᵢ[ℂ] N.Fiber (p : Sphere4) :=
                                                                                                fun p => Eq.mp
                                                                                                  (congrArg (fun y : Sphere4 => N.Fiber (p : Sphere4) ≃ₗᵢ[ℂ] N.Fiber y)
                                                                                                    (RoundS4CyclicGeometry.axis_fixed θselected (p : Sphere4) p.property))
                                                                                                  (d (p : Sphere4))
                                                                                              let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θselected : ℂ))
                                                                                              let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θselected : ℂ))
                                                                                              ∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (N.Fiber (p : Sphere4)),
                                                                                                fixedDeck p (e 0) = eigFirst • e 0 ∧ fixedDeck p (e 1) = eigOther • e 1
                                                                                                ),
                                                                                                let θ := θselected
                                                                                                let rotate := Rselected
                                                                                                let gen := actualGenerator
                                                                                                let AxisGeom := ↥RoundS4CyclicGeometry.axis
                                                                                                let hAxisTotal := hOriginalAxis.2.1
                                                                                                let hAxisCovariance := hOriginalAxis.2.2.2.1
                                                                                                let hAxisPurePlus := hOriginalAxis.2.2.2.2.1
                                                                                                let hAxisPureMinus := hOriginalAxis.2.2.2.2.2.1
                                                                                                let hAxisHalfPlus := hOriginalAxis.2.2.2.2.2.2.1
                                                                                                let hAxisHalfMinus := hOriginalAxis.2.2.2.2.2.2.2.1
                                                                                                let hAxisFullPlus := hOriginalAxis.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisFullMinus := hOriginalAxis.2.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisLeibniz := hOriginalAxis.2.2.2.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisTangent := hOriginalAxis.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisDet := hOriginalAxis.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                                                                let hAxisEigen := hOriginalAxis.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                                                                                let Sector := fun j : Fin ν => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ)
                                                                                                let one : Fin ν := ⟨1, by omega⟩
                                                                                                let next := fun j : Fin ν => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν)
                                                                                                ∃ (L : (j : Fin ν) → (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (Sector j p))
                                                                                                  (hLTarget : ∀ j p, move (Multiplicative.ofAdd (j.val : ZMod ν)) p = Sector j p)
                                                                                                  (hLActual : ∀ j p, HEq (L j p) (lift (Multiplicative.ofAdd (j.val : ZMod ν)) p))
                                                                                                  (hLDet : ∀ j p (v w : N.Fiber p), N.determinant (Sector j p) ![L j p v, L j p w] =
                                                                                                    N.determinant p ![v,w])
                                                                                                  (hLSmooth : ∀ j (s : (p : S4) → N.Fiber p), SmoothFund s →
                                                                                                    ∃ t : (p : S4) → N.Fiber p, SmoothFund t ∧
                                                                                                      ∀ p, t (Sector j p) = L j p (s p))
                                                                                                  (hLOne : ∀ p (v : N.Fiber p), HEq (L one p v) (d p v))
                                                                                                  (hLStep : ∀ j p (v : N.Fiber p), HEq (L one (Sector j p) (L j p v)) (L (next j) p v))
                                                                                                  (hLiftDet : ∀ p (v w : N.Fiber p),
                                                                                                    N.determinant (rotate p) ![d p v, d p w] = N.determinant p ![v,w])
                                                                                                  (hUnique : ∀ (d' : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (rotate p)),
                                                                                                    (∀ p, HEq (d' p) (lift gen p)) → d' = d)
                                                                                                  (hAdapted : ∀ p : AxisGeom, ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (p : S4)),
                                                                                                    b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
                                                                                                    (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
                                                                                                    S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
                                                                                                    S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5)),
                                                                                                type_of% (@OriginalNativeSphereUsesItsSameActualKernelInTheOriginalPhysicalQuotientGap.the_same_native_sphere_uses_its_actual_kernel_in_the_original_physical_quotient_gap.{v}
                                                                                                  N A hA hC hPhysicalConnection.1 hPhysicalConnection.2.2 ν (lt_trans _hPos _hLt) d P M
                                                                                                  hAxisTotal hAxisCovariance hAxisPurePlus hAxisPureMinus hAxisHalfPlus hAxisHalfMinus
                                                                                                  hAxisFullPlus hAxisFullMinus ell _hPos _hLt hAxisEigen hAxisDet hAxisLeibniz hAxisTangent
                                                                                                  hLiftDet hAdapted L hLDet hLSmooth hLOne hLStep Zℝ Zℂ hPhysicalCore
                                                                                                  hPhysicalBundle.1 hPhysicalBundle.2.1 hPhysicalBundle.2.2.1 hPhysicalBundle.2.2.2.2.1 hPhysicalBundle.2.2.2.2.2.1 hPhysicalBundle.2.2.2.2.2.2.1 hPhysicalUnitary))
                                                                                    (
                                                                                  let fixedAxis := RoundS4CyclicGeometry.axis
                                                                                  let normal := fun p : Sphere4 => Complex.mk (p.1 3) (p.1 4)
                                                                                  let qNormal := fun z : ℂ =>
                                                                                    if z = 0 then 0 else z ^ ν / (((‖z‖ ^ (ν - 1) : ℝ)) : ℂ)
                                                                                  (∀ z, ‖qNormal z‖ = ‖z‖) ∧
                                                                                  (∀ (r θ : ℝ), 0 < r →
                                                                                    qNormal ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
                                                                                      (r : ℂ) * Complex.exp ((ν : ℂ) * (θ : ℂ) * Complex.I)) ∧
                                                                                  ∃ qCoarse : Sphere4 → Sphere4,
                                                                                    (∀ p (j : Fin 3), (qCoarse p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
                                                                                      p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) ∧
                                                                                    (∀ p, normal (qCoarse p) = qNormal (normal p)) ∧
                                                                                    Topology.IsQuotientMap qCoarse ∧
                                                                                    (∀ p ∈ fixedAxis, qCoarse p = p) ∧
                                                                                    (∀ p, qCoarse p ∈ fixedAxis ↔ p ∈ fixedAxis) ∧
                                                                                    (∀ p p', qCoarse p = qCoarse p' ↔ ∃ d, p' = move d p) ∧
                                                                                    (∀ p ∉ fixedAxis, ∀ d, move d p = p → d = 1) ∧
                                                                                    ContMDiffOn I4 I4 ∞ qCoarse fixedAxisᶜ ∧
                                                                                    (∃ R : Setoid Sphere4, ∃ eCoarse : Quotient R ≃ₜ Sphere4,
                                                                                      (∀ p p', R.r p p' ↔ ∃ d, p' = move d p) ∧
                                                                                      ∀ p, eCoarse (Quotient.mk R p) = qCoarse p) ∧
                                                                                    let regularSet := fixedAxisᶜ
                                                                                    let W := fun i => chartSet i ∩ regularSet
                                                                                    let H := KnotHolonomy.Analysis.SU2AngularConnection.H
                                                                                    let twist := fun θ : ℝ =>
                                                                                      KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge ell (Circle.exp θ)
                                                                                    let dAngle := fun (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                                      (mvfderiv I4 normal p v / normal p).im
                                                                                    let argRow := fun (p : Sphere4) (θ : ℝ) =>
                                                                                      normal p / (‖normal p‖ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I)
                                                                                    (∀ i p, p ∈ chartSet i ↔ qCoarse p ∈ chartSet i) ∧
                                                                                    (∀ θ, (twist θ : Matrix2) =
                                                                                      !![Complex.exp (-(ell : ℂ) * (θ : ℂ) * Complex.I), 0;
                                                                                        0, Complex.exp ((ell : ℂ) * (θ : ℂ) * Complex.I)]) ∧
                                                                                    (∀ θ d, twist (θ + deckAngle d) = τdeck d * twist θ) ∧
                                                                                    (∀ p ∈ regularSet, ∃ θ, argRow p θ) ∧
                                                                                    (∀ p ∈ regularSet, ∀ θ, argRow p θ → argRow (qCoarse p) ((ν : ℝ) * θ)) ∧
                                                                                    (∀ p ∈ regularSet, ∀ v : TangentSpace I4 p,
                                                                                      dAngle (qCoarse p) (mfderiv I4 I4 qCoarse p v) = (ν : ℝ) * dAngle p v) ∧
                                                                                    ∃ (gDown : Bool → Bool → Sphere4 → SU2)
                                                                                      (aDown : Bool → Fin 2 → Fin 2 → (p : Sphere4) → TangentSpace I4 p →L[ℝ] ℂ),
                                                                                      let down := fun i (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                                        Matrix.of (fun a b => aDown i a b p v)
                                                                                      (∀ i j p θ, p ∈ W i → p ∈ W j → argRow p θ →
                                                                                        gDown i j (qCoarse p) = (twist θ)⁻¹ * changeGauge i j p * twist θ) ∧
                                                                                      (∀ i j a b, ContMDiffOn I4 𝓘(ℝ, ℂ) ∞
                                                                                        (fun p => (gDown i j p : Matrix2) a b) (W i ∩ W j)) ∧
                                                                                      (∀ i a b, ContMDiffOn I4 (I4.prod 𝓘(ℝ,Echart →L[ℝ] ℂ)) ∞
                                                                                        (fun p : Sphere4 => (⟨p, aDown i a b p⟩ :
                                                                                          Bundle.TotalSpace (Echart →L[ℝ] ℂ)
                                                                                            (fun p : Sphere4 => TangentSpace I4 p →L[ℝ] ℂ))) (W i)) ∧
                                                                                      (∀ i p θ (v : TangentSpace I4 p), p ∈ W i → argRow p θ →
                                                                                        down i (qCoarse p) (mfderiv I4 I4 qCoarse p v) =
                                                                                          ((twist θ)⁻¹ : SU2) * form i p v * (twist θ : Matrix2) -
                                                                                            (((ell : ℝ) / (ν : ℝ)) * dAngle (qCoarse p) (mfderiv I4 I4 qCoarse p v)) • H) ∧
                                                                                      (∀ i j p (v : TangentSpace I4 p), p ∈ W i → p ∈ W j →
                                                                                        Matrix.of (fun a b =>
                                                                                          mvfderiv I4 (fun q => (gDown j i q : Matrix2) a b) p v) =
                                                                                          (gDown j i p : Matrix2) * down j p v - down i p v * (gDown j i p : Matrix2)) ∧
                                                                                  (0 < 2 * ell → 2 * ell < ν →
                                                                                    let axis := RoundS4CyclicGeometry.axis
                                                                                    let gen : DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)
                                                                                    let lambdaPlus := (τdeck gen : Matrix2) 0 0
                                                                                    let lambdaMinus := (τdeck gen : Matrix2) 1 1
                                                                                    let projCoord : Fphys →ₗ[ℂ] Fphys := Matrix.toEuclideanLin !![1, 0; 0, 0]
                                                                                    lambdaPlus ≠ lambdaMinus ∧ lambdaPlus * lambdaMinus = 1 ∧ ‖lambdaPlus‖ = 1 ∧ ‖lambdaMinus‖ = 1 ∧
                                                                                    (τdeck gen : Matrix2) 0 1 = 0 ∧ (τdeck gen : Matrix2) 1 0 = 0 ∧
                                                                                    ∃ (projPlus : ∀ p : Sphere4, p ∈ axis → N.Fiber p →L[ℂ] N.Fiber p)
                                                                                      (linePlus : ∀ p : Sphere4, p ∈ axis → Submodule ℂ (N.Fiber p)),
                                                                                      (∀ p hp, linePlus p hp = LinearMap.range (projPlus p hp).toLinearMap ∧
                                                                                        Module.finrank ℂ (linePlus p hp) = 1 ∧
                                                                                        ∀ z, projPlus p hp (projPlus p hp z) = projPlus p hp z) ∧
                                                                                      (∀ p (hp : p ∈ axis) (hfix : move gen p = p) (z : N.Fiber p),
                                                                                        z ∈ linePlus p hp ↔ cast (congrArg N.Fiber hfix) (lift gen p z) = lambdaPlus • z) ∧
                                                                                      (∀ i p (hp : p ∈ axis) (hi : p ∈ chartSet i) (z : N.Fiber p),
                                                                                        read i p hi (projPlus p hp z) = projCoord (read i p hi z) ∧
                                                                                        (z ∈ linePlus p hp ↔ (read i p hi z) 1 = 0)) ∧
                                                                                      (∀ i j p, p ∈ axis → p ∈ chartSet i → p ∈ chartSet j →
                                                                                        let g := (changeGauge i j p : Matrix2)
                                                                                        g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0‖ = 1) ∧
                                                                                      (∀ i p (v : TangentSpace I4 p), p ∈ axis → p ∈ chartSet i →
                                                                                        ASDGeometry.normalProjection (show E4 from mfderiv I4 𝓘(ℝ,Echart) (coord i) p v) = 0 →
                                                                                        form i p v 0 1 = 0 ∧ form i p v 1 0 = 0 ∧
                                                                                        star (aForm i 0 0 p v) = -(aForm i 0 0 p v)) ∧
                                                                                      let Eaxis := EuclideanSpace ℝ (Fin 3)
                                                                                      let Saxis := Metric.sphere (0 : Eaxis) 1
                                                                                      let Iaxis := 𝓡 2
                                                                                      ∃ axisEquiv : Saxis ≃ₜ {p : Sphere4 // p ∈ axis},
                                                                                        let emb := fun p : Saxis => (axisEquiv p).1
                                                                                        let axisSet := fun i => emb ⁻¹' chartSet i
                                                                                        let axisIndex := indexAt ∘ emb
                                                                                        let t := fun i j p => (changeGauge i j (emb p) : Matrix2) 0 0
                                                                                        let a := fun i (p : Saxis) =>
                                                                                          (aForm i 0 0 (emb p)).comp (mfderiv Iaxis I4 emb p)
                                                                                        (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) ∧
                                                                                        ContMDiff Iaxis I4 ∞ emb ∧
                                                                                        (∀ i (p : Saxis) (v : TangentSpace Iaxis p), p ∈ axisSet i →
                                                                                          ASDGeometry.normalProjection
                                                                                            (show E4 from mfderiv I4 𝓘(ℝ,Echart) (coord i) (emb p) (mfderiv Iaxis I4 emb p v)) = 0) ∧
                                                                                        (∀ i j p, p ∈ axisSet i → p ∈ axisSet j → ‖t i j p‖ = 1) ∧
                                                                                        (∀ i j, ContMDiffOn Iaxis 𝓘(ℝ, ℂ) ∞ (t i j) (axisSet i ∩ axisSet j)) ∧
                                                                                        (∀ (θ : S), ASDGeometry.normalProjection θ.1 = 0 →
                                                                                          ∃ p : Saxis, emb p = RoundS4CyclicGeometry.chartInfinity ((Rb * rcmp) • θ.1) ∧
                                                                                            p ∈ axisSet true ∧ p ∈ axisSet false ∧ t true false p = (cUp θ : Matrix2) 0 0) ∧
                                                                                        ∃ (Zlineℝ : VectorBundleCore ℝ Saxis ℂ Bool) (Zlineℂ : VectorBundleCore ℂ Saxis ℂ Bool),
                                                                                          Zlineℝ.toFiberBundleCore = Zlineℂ.toFiberBundleCore ∧
                                                                                          Zlineℝ.baseSet = axisSet ∧ Zlineℂ.baseSet = axisSet ∧
                                                                                          Zlineℝ.indexAt = axisIndex ∧ Zlineℂ.indexAt = axisIndex ∧
                                                                                          (∀ i j p (z : ℂ), Zlineℂ.coordChange i j p z = t i j p * z) ∧
                                                                                          (∀ i j p (z : ℂ), Zlineℝ.coordChange i j p z = Zlineℂ.coordChange i j p z) ∧
                                                                                          ∃ includeLine : ∀ p : Saxis,
                                                                                            Zlineℂ.Fiber p ≃L[ℂ] linePlus (emb p) (axisEquiv p).2,
                                                                                            (∀ i p (h : p ∈ axisSet i) (z : Zlineℂ.Fiber p),
                                                                                              (read i (emb p) h (includeLine p z).1) 0 =
                                                                                                ((Zlineℂ.localTriv i) (⟨p,z⟩ : Zlineℂ.TotalSpace)).2) ∧
                                                                                            ∃ smLine : Zlineℝ.IsContMDiff Iaxis ∞,
                                                                                              letI : Zlineℝ.IsContMDiff Iaxis ∞ := smLine
                                                                                              letI : ∀ p : Saxis, NormedAddCommGroup (Zlineℝ.Fiber p) :=
                                                                                                fun _ => inferInstanceAs (NormedAddCommGroup ℂ)
                                                                                              letI : ∀ p : Saxis, NormedSpace ℝ (Zlineℝ.Fiber p) :=
                                                                                                fun _ => inferInstanceAs (NormedSpace ℝ ℂ)
                                                                                              ∃ nablaAxis : CovariantDerivative Iaxis ℂ Zlineℝ.Fiber,
                                                                                                CovariantDerivative.ContMDiffCovariantDerivative nablaAxis ∞ ∧
                                                                                                (∀ i p (v : TangentSpace Iaxis p), p ∈ axisSet i → star (a i p v) = -(a i p v)) ∧
                                                                                                (∀ (i : Bool) (σ : (p : Saxis) → Zlineℝ.Fiber p) (p : Saxis), p ∈ axisSet i →
                                                                                                  MDifferentiableAt Iaxis (Iaxis.prod 𝓘(ℝ,ℂ))
                                                                                                    (fun q : Saxis => (⟨q,σ q⟩ : Zlineℝ.TotalSpace)) p →
                                                                                                  ∀ v : TangentSpace Iaxis p,
                                                                                                    ((Zlineℝ.localTriv i) (⟨p,nablaAxis σ p v⟩ : Zlineℝ.TotalSpace)).2 =
                                                                                                      (mvfderiv Iaxis (fun q : Saxis => ((Zlineℝ.localTriv i) (⟨q,σ q⟩ : Zlineℝ.TotalSpace)).2) p v) +
                                                                                                        a i p v * ((Zlineℝ.localTriv i) (⟨p,σ p⟩ : Zlineℝ.TotalSpace)).2) ∧
                                                                                                ∃ gCont : Bool → Bool → Sphere4 → SU2,
                                                                                                  (∀ i j p, p ∈ W i → p ∈ W j → gCont i j p = gDown i j p) ∧
                                                                                                  (∀ i j p, p ∈ fixedAxis → p ∈ chartSet i → p ∈ chartSet j →
                                                                                                    gCont i j p = changeGauge i j p) ∧
                                                                                                  (∀ i j, ContinuousOn (gCont i j) (chartSet i ∩ chartSet j)) ∧
                                                                                                  let refPoint := fun (θ : S) =>
                                                                                                    RoundS4CyclicGeometry.chartInfinity ((Rb * rcmp) • θ.1)
                                                                                                  ∃ (qLink : S → S) (cCont : S → SU2),
                                                                                                    Topology.IsQuotientMap qLink ∧ Continuous cCont ∧
                                                                                                    (∀ θ, refPoint (qLink θ) = qCoarse (refPoint θ)) ∧
                                                                                                    (∀ θ, refPoint θ ∈ chartSet true ∧ refPoint θ ∈ chartSet false) ∧
                                                                                                    (∀ θ, cCont θ = gCont true false (refPoint θ)) ∧
                                                                                                    (∀ θ t, refPoint θ ∈ regularSet → argRow (refPoint θ) t →
                                                                                                      cCont (qLink θ) = (twist t)⁻¹ * cUp θ * twist t) ∧
                                                                                                    ∀ θ, ASDGeometry.normalProjection θ.1 = 0 →
                                                                                                      qLink θ = θ ∧ cCont θ = cUp θ)
                                                                                  ))))))))))) ∨
      (Tendsto normRatio atTop atTop ∧
       (∀ R : ℝ, 0 ≤ R →
         (∀ᶠ n in atTop,
           Pairwise (fun h j => Disjoint (orbit R n h) (orbit R n j)) ∧
           (∀ h, (∫ x in orbit R n h, q n x) = (∫ x in Metric.closedBall (0 : E4) R, q n x)) ∧
           (∫ x in ⋃ h, orbit R n h, q n x) =
             (ν : ℝ) * (∫ x in Metric.closedBall (0 : E4) R, q n x)) ∧
         Tendsto (fun n => ∫ x in ⋃ h, orbit R n h, q n x) atTop
           (𝓝 ((ν : ℝ) * (∫ x in Metric.closedBall (0 : E4) R, fEnergy x)))) ∧
       Tendsto (fun n => ∫ x in ⋃ h, orbit 1 n h, q n x) atTop (𝓝 ((ν : ℝ) * α)) ∧
       (ν : ℝ) * (∫ x, fEnergy x ∂(volume : Measure E4)) ≤ E₀))))

set_option linter.unusedVariables false in
def strictExpectedWholeB2635 : Prop :=
    (show Prop from
  ∀ (m : ℕ)
    (basisColor :
      OrthonormalBasis (Fin m) ℝ
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (selectedOrder selectedWeight : ℕ) [selectedNeZero : NeZero selectedOrder]
    (O U : Set E4)
    (K₀ : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (θ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
    (g₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
    (A :
      ℕ →
        Fin 4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (J :
      ℕ →
        Fin 4 →
          Fin 4 →
            KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
              KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (E₀ : ℝ),
    let e := fun n =>
      KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.nativeCutoffEnergyDensity
        K₀ θ g₀ (A n) (J n);
    ∀
      (witness32 :
        Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2))
      (input42 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness57 : ℕ → ℕ) (witness59 : ℕ) (witness61 : ℝ)
      (witness63 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness64 : ℕ → ℝ) (input67 : ℝ)
      (witness71 :
        ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness72 :
        ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder →
          ℕ)
      (witness75 :
        ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder →
          ℕ →
            KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
              witness32)
      (witness76 :
        ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder →
          ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (witness80 : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness81 : ℕ)
      (witness83 :
        ↑↑witness80 →
          ℕ →
            KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
              witness32)
      (witness84 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (witness85 : witness84 ∈ witness80) (witness86 witness87 : ℕ → ℕ)
      (witness90 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (witness95 : ℕ → ℕ)
      (witness97 :
        Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) →
          KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombLimit
            (Metric.closedBall 0 (3 / 16)) m)
      (witness103 : ℕ → ℕ)
      (witness106 :
        Option
              (ℕ ×
                KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                  selectedOrder) ×
            Option
              (ℕ ×
                KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                  selectedOrder) →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
      (witness110 :
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder))
      (witness115 :
        Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            ↥KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
      (witness116 :
        Fin 4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    IsCompact K₀ → U ⊆ O → O ⊆ K₀ → Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) →
    (∀ x ∈ U, θ x = 1) → (∀ i j, ContinuousOn (fun x => g₀ x i j) K₀) →
    (∀ x ∈ K₀, (g₀ x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, nativeObservedEnergyDensity g₀ (A n) (J n) x) ≤ E₀) →
    input42 ∈ U → IsOpen U → Tendsto witness63 atTop (𝓝 input42) →
    Tendsto witness64 atTop (𝓝 0) → (∀ n, 0 < witness64 n) →
    StrictMono witness57 →
    let g := (fun n => witness86 (witness87 n) + witness81) ∘ witness95
    StrictMono g → StrictMono witness103 →
    let centerAll := fun i : Option (ℕ × DeckGroup selectedOrder) => i.elim witness84 witness71
    let p := fun i (y : E4) => input67⁻¹ • (y - centerAll i)
    let C := fun i => nativeLimitValue basisColor (witness97 i)
    let Fv := fun i y k l => input67⁻¹ ^ 2 •
      curvatureRow (fun t => C i t (p i y))
        (fun d t => derivativeRow (C i t) d (p i y)) k l
    let fEnergy := fun y => coordinateTwoSquare (Fv (witness110 y) y)
    let q := fun n x =>
      let j := g (witness103 n)
      (witness64 j)^4 * e (witness57 (j + witness59)) (witness63 j + witness64 j • x)
    (∀ W : Set E4, IsCompact W →
      Tendsto (fun n => ∫ x in W, ‖q n x - fEnergy x‖) atTop (𝓝 0)) →
    Integrable fEnergy (volume : Measure E4) →
    0 < witness61 → witness61 ≤ (∫ x, fEnergy x ∂(volume : Measure E4)) →
    returnedOriginalSuffix (@OriginalObservedAtlasFglobalSuffixReadsItsActualPhysicalQuotientGap.the_same_actual_fglobal_suffix_reads_its_physical_quotient_gap.{v}
      m basisColor selectedOrder selectedWeight selectedNeZero K₀ θ g₀
      A J E₀ witness32 input42 witness57 witness59 witness61
      witness63 witness64 input67 witness71 witness72 witness75 witness76 witness80
      witness81 witness83 witness84 witness85 witness86 witness87 witness90 witness95
      witness97 witness103 witness106 witness110 witness115 witness116) →
    @fglobalSuffixWithActualPuncturedMass.{v}
      m basisColor selectedOrder selectedWeight selectedNeZero U K₀ θ g₀
      A J E₀ witness32 input42 witness57 witness59 witness61
      witness63 witness64 input67 witness71 witness72 witness75 witness76 witness80
      witness81 witness83 witness84 witness85 witness86 witness87 witness90 witness95
      witness97 witness103 witness106 witness110 witness115 witness116)

theorem fglobalSuffixWithActualPuncturedMass_exact :
    @KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType.fglobalSuffixWithActualPuncturedMass.{v} = @KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType.strictExpectedSuffixB2635.{v} := rfl

theorem expectedWholeB2635_exact :
    @KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType.ExpectedWholeB2635.{v} = @KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType.strictExpectedWholeB2635.{v} := rfl

end KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

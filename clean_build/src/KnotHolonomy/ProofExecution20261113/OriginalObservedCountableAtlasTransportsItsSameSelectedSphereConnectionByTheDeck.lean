import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSameSelectedSphereConnectionWholeType
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasPreservesItsSameCyclicSphereConnection
import KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereConnectionKeepsItsSameDeckCovariance
import KnotHolonomy.ProofExecution20261113.S4SameReconstructedRoundASD
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationReturnsItsCommonEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualCompactLimits
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsActualSmoothPositiveCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck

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



set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

private abbrev DeckSphere := RoundS4CyclicGeometry.S4
private abbrev DeckChartE := S4StereographicMetric.E4
private abbrev DeckSphereI := 𝓘(ℝ, DeckChartE)
private abbrev DeckSphereF := ASDSectors.SU2Model

private abbrev selectedChartSet (Rb : ℝ) (i : Bool) : Set DeckSphere :=
  if i then RoundS4CyclicGeometry.chartInfinity '' Metric.ball (0 : E4) (Rb * (3 / 32))
  else RoundS4CyclicGeometry.chartZero '' Metric.ball (0 : E4) (32 / Rb)

private abbrev selectedCoord (i : Bool) (p : DeckSphere) : E4 :=
  if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p

private abbrev selectedPhysicalRows (Rb : ℝ) (Breg Arad : Fin 4 → E4 → V)
    (i : Bool) (k : Fin 4) : E4 → V :=
  if i then (fun y => Rb⁻¹ • Breg k (Rb⁻¹ • y)) else Arad k

private abbrev selectedSphereMove (ν : ℕ) (d : DeckGroup ν) (p : DeckSphere) : DeckSphere :=
  RoundS4CyclicGeometry.sphereRotate (2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)) p

private theorem selectedGeneratorHasTheOriginalAngle (ν : ℕ) (hν : 0 < ν) :
    selectedSphereMove ν (Multiplicative.ofAdd (1 : ZMod ν)) =
      RoundS4CyclicGeometry.sphereRotate (2 * Real.pi / (ν : ℝ)) := by
  by_cases h : ν = 1
  · subst ν
    funext p
    change RoundS4CyclicGeometry.sphereRotate
        (2 * Real.pi * ((1 : ZMod 1).val : ℝ) / ((1 : ℕ) : ℝ)) p = _
    rw [ZMod.val_one_eq_one_mod, Nat.mod_one, Nat.cast_zero, mul_zero, zero_div]
    exact (RoundS4CyclicGeometry.sphereRotate_zero p).trans
      (RoundS4CyclicGeometry.gamma_one p).symm
  · let _ : Fact (1 < ν) := ⟨by omega⟩
    funext p
    change RoundS4CyclicGeometry.sphereRotate
        (2 * Real.pi * ((1 : ZMod ν).val : ℝ) / (ν : ℝ)) p = _
    rw [ZMod.val_one, Nat.cast_one, mul_one]

private theorem selectedPhysicalCovectorKeepsItsSameDeckRows
    (ν : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
    (Odeck : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (τdeck : DeckGroup ν → SU2)
    (Breg Arad : Fin 4 → E4 → V)
    (aForm : Bool → Fin 2 → Fin 2 → (p : DeckSphere) → TangentSpace DeckSphereI p →L[ℝ] ℂ)
    (hOut : IsOpen (selectedChartSet Rb false)) (hInn : IsOpen (selectedChartSet Rb true))
    (hRadial : ∀ d k y, (∑ l : Fin 4,
      (Odeck d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l • Arad l (Odeck d y)) =
        actualAd (τdeck d) (Arad k y))
    (hRegular : ∀ d k x, x ∈ Metric.ball (0 : E4) (1 / 8) →
      (∑ l : Fin 4, (Odeck d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l • Breg l (Odeck d x)) =
        actualAd (τdeck d) (Breg k x))
    (hMove : ∀ d, ContMDiff DeckSphereI DeckSphereI ∞ (selectedSphereMove ν d))
    (hMovesChart : ∀ d i p, p ∈ selectedChartSet Rb i ↔ selectedSphereMove ν d p ∈ selectedChartSet Rb i)
    (hCoord : ∀ d i p, p ∈ selectedChartSet Rb i →
      selectedCoord i (selectedSphereMove ν d p) = Odeck d (selectedCoord i p))
    (hCoeff : ∀ i j k p v, p ∈ selectedChartSet Rb i →
      aForm i j k p v = ∑ l : Fin 4,
        (show E4 from mfderiv DeckSphereI 𝓘(ℝ, E4) (selectedCoord i) p v) l •
          matrixRead (selectedPhysicalRows Rb Breg Arad i l (selectedCoord i p)) j k) :
    ∀ d i p (v : TangentSpace DeckSphereI p), p ∈ selectedChartSet Rb i →
      Matrix.of (fun j k => aForm i j k (selectedSphereMove ν d p)
        (mfderiv DeckSphereI DeckSphereI (selectedSphereMove ν d) p v)) * (τdeck d : Matrix2) =
      (τdeck d : Matrix2) * Matrix.of (fun j k => aForm i j k p v) := by
  have hOpen : ∀ i, IsOpen (selectedChartSet Rb i) := by
    intro i
    cases i
    · exact hOut
    · exact hInn
  have hDiff : ∀ i, MDifferentiableOn DeckSphereI 𝓘(ℝ, E4) (selectedCoord i) (selectedChartSet Rb i) := by
    intro i
    cases i
    · have hSub : selectedChartSet Rb false ⊆ RoundS4CyclicGeometry.chartZeroOPH.source := by
        rintro p ⟨x, _, rfl⟩
        rw [← RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]
        apply RoundS4CyclicGeometry.chartZeroOPH.map_target
        rw [RoundS4CyclicGeometry.chartZero_target]
        exact Set.mem_univ x
      exact (RoundS4CyclicGeometry.chartZeroOPH_smooth.mdifferentiableOn (by simp)).mono hSub
    · have hSub : selectedChartSet Rb true ⊆ RoundS4CyclicGeometry.chartInfinityOPH.source := by
        rintro p ⟨x, _, rfl⟩
        rw [← RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal]
        apply RoundS4CyclicGeometry.chartInfinityOPH.map_target
        rw [RoundS4CyclicGeometry.chartInfinity_target]
        exact Set.mem_univ x
      exact (RoundS4CyclicGeometry.chartInfinityOPH_smooth.mdifferentiableOn (by simp)).mono hSub
  have hBasis (k : Fin 4) : S4StereographicMetric.basis k = EuclideanSpace.basisFun (Fin 4) ℝ k := by
    simp only [EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
  have hRows (d : DeckGroup ν) (i : Bool) (p : DeckSphere) (hp : p ∈ selectedChartSet Rb i)
      (k : Fin 4) :
      (∑ l : Fin 4, (Odeck d (S4StereographicMetric.basis k)) l •
        selectedPhysicalRows Rb Breg Arad i l (Odeck d (selectedCoord i p))) =
      actualAd (τdeck d) (selectedPhysicalRows Rb Breg Arad i k (selectedCoord i p)) := by
    rw [hBasis]
    cases i
    · exact hRadial d k (selectedCoord false p)
    · obtain ⟨y, hy, rfl⟩ := hp
      have hInnerCoord : selectedCoord true (RoundS4CyclicGeometry.chartInfinity y) = y :=
        RoundS4CyclicGeometry.chartInfinity_inverse y
      rw [hInnerCoord]
      change (∑ l : Fin 4, (Odeck d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l •
          (Rb⁻¹ • Breg l (Rb⁻¹ • Odeck d y))) = actualAd (τdeck d) (Rb⁻¹ • Breg k (Rb⁻¹ • y))
      have hSmall : Rb⁻¹ • y ∈ Metric.ball (0 : E4) (1 / 8) := by
        change y ∈ Metric.ball (0 : E4) (Rb * (3 / 32)) at hy
        rw [Metric.mem_ball, dist_zero_right] at hy ⊢
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRb)]
        have hInner : Rb⁻¹ * ‖y‖ < (3 / 32 : ℝ) := by
          calc
            Rb⁻¹ * ‖y‖ < Rb⁻¹ * (Rb * (3 / 32)) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hRb)
            _ = 3 / 32 := by rw [← mul_assoc, inv_mul_cancel₀ hRb.ne', one_mul]
        exact hInner.trans (by norm_num)
      simp_rw [← map_smul (Odeck d) (Rb⁻¹) y]
      rw [map_smul (actualAd (τdeck d)), ← hRegular d k _ hSmall, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro l _
      exact smul_comm _ _ _
  refine OriginalRemovedSphereConnectionKeepsItsSameDeckCovariance.the_same_physical_deck_rows_give_the_same_native_covector
    ν (selectedSphereMove ν) Odeck τdeck (selectedChartSet Rb) (selectedPhysicalRows Rb Breg Arad)
      aForm hOpen hDiff hMove (fun d i p hp => (hMovesChart d i p).mp hp) hCoord hRows ?_
  intro i p v hp
  apply Matrix.ext
  intro j k
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
  exact hCoeff i j k p v hp


private theorem selectedLiftHasItsSameOriginalConnectionTransport
    (ν : ℕ) (W : Bool → Set DeckSphere)
    (N : ASDSectors.NativeSU2Bundle.{0} DeckSphere)
    (Zℝ : VectorBundleCore ℝ DeckSphere DeckSphereF Bool)
    (Zℂ : VectorBundleCore ℂ DeckSphere DeckSphereF Bool)
    (sm : Zℝ.IsContMDiff DeckSphereI ∞)
    (τdeck : DeckGroup ν → SU2)
    (aForm : Bool → Fin 2 → Fin 2 → (p : DeckSphere) → TangentSpace DeckSphereI p →L[ℝ] ℂ)
    (A : CovariantDerivative DeckSphereI DeckSphereF N.Fiber)
    (hFiber : N.Fiber = Zℝ.Fiber) (hTopology : HEq N.totalTopology Zℝ.toTopologicalSpace)
    (hBundle : HEq N.fiberBundle Zℝ.fiberBundle) (hReal : HEq N.realVectorBundle Zℝ.vectorBundle)
    (hNorm : ∀ p : DeckSphere, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup DeckSphereF))
    (hRealNorm : ∀ p : DeckSphere, HEq (N.realNormedFiber p) (inferInstance : NormedSpace ℝ DeckSphereF))
    (hCore : Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore)
    (hBaseR : Zℝ.baseSet = W) (hBaseC : Zℂ.baseSet = W)
    (hOne : ∀ p, selectedSphereMove ν 1 p = p)
    (hMul : ∀ d d' p, selectedSphereMove ν (d' * d) p =
      selectedSphereMove ν d' (selectedSphereMove ν d p))
    (hMove : ∀ d, ContMDiff DeckSphereI DeckSphereI ∞ (selectedSphereMove ν d))
    (hMovesChart : ∀ d i p, p ∈ W i ↔ selectedSphereMove ν d p ∈ W i) :
    letI : Zℝ.IsContMDiff DeckSphereI ∞ := sm;
    letI : ∀ p : DeckSphere, NormedAddCommGroup (Zℝ.Fiber p) :=
      fun _ => inferInstanceAs (NormedAddCommGroup DeckSphereF);
    letI : ∀ p : DeckSphere, NormedSpace ℝ (Zℝ.Fiber p) :=
      fun _ => inferInstanceAs (NormedSpace ℝ DeckSphereF);
    ∀ (AZ : CovariantDerivative DeckSphereI DeckSphereF Zℝ.Fiber)
      (read : ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] DeckSphereF)
      (lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (selectedSphereMove ν d p)),
      HEq A AZ →
      (∀ i p (hp : p ∈ W i),
        HEq (fun z : N.Fiber p => read i p hp z)
          (fun z : Zℂ.Fiber p => ((Zℂ.localTriv i) (⟨p,z⟩ : Zℂ.TotalSpace)).2)) →
      (∀ d i p (hp : p ∈ W i) (hm : selectedSphereMove ν d p ∈ W i) v,
        read i (selectedSphereMove ν d p) hm (lift d p v) =
          Matrix.toEuclideanLin (τdeck d : Matrix2) (read i p hp v)) →
      let totalLift := fun d (q : Bundle.TotalSpace DeckSphereF N.Fiber) =>
        Bundle.TotalSpace.mk' DeckSphereF (selectedSphereMove ν d q.proj) (lift d q.proj q.snd);
      (∀ q, totalLift 1 q = q) →
      (∀ d d' q, totalLift (d' * d) q = totalLift d' (totalLift d q)) →
      (∀ d, ContMDiff (DeckSphereI.prod 𝓘(ℝ,DeckSphereF)) (DeckSphereI.prod 𝓘(ℝ,DeckSphereF)) ∞
        (totalLift d)) →
      let form := fun (i : Bool) (p : DeckSphere) (v : TangentSpace DeckSphereI p) =>
        Matrix.of (fun j k => aForm i j k p v);
      (∀ d i p (v : TangentSpace DeckSphereI p), p ∈ W i →
        form i (selectedSphereMove ν d p) (mfderiv DeckSphereI DeckSphereI (selectedSphereMove ν d) p v) *
          (τdeck d : Matrix2) = (τdeck d : Matrix2) * form i p v) →
      (∀ (i : Bool) (σ : (p : DeckSphere) → Zℝ.Fiber p) (p : DeckSphere), p ∈ W i →
        MDifferentiableAt DeckSphereI (DeckSphereI.prod 𝓘(ℝ,DeckSphereF))
          (fun q : DeckSphere => (⟨q,σ q⟩ : Zℝ.TotalSpace)) p →
        ∀ v : TangentSpace DeckSphereI p,
          ((Zℝ.localTriv i) (⟨p,AZ σ p v⟩ : Zℝ.TotalSpace)).2 =
            mvfderiv DeckSphereI (fun q => ((Zℝ.localTriv i) (⟨q,σ q⟩ : Zℝ.TotalSpace)).2) p v +
              Matrix.toEuclideanLin (form i p v) (((Zℝ.localTriv i) (⟨p,σ p⟩ : Zℝ.TotalSpace)).2)) →
      ((totalLift (Multiplicative.ofAdd (1 : ZMod ν)))^[ν] = id) ∧
      (∀ (d : DeckGroup ν) (s : (p : DeckSphere) → N.Fiber p),
        ContMDiff DeckSphereI (DeckSphereI.prod 𝓘(ℝ,DeckSphereF)) ∞
          (fun p => Bundle.TotalSpace.mk' DeckSphereF p (s p)) →
        ∃ t : (p : DeckSphere) → N.Fiber p,
          ContMDiff DeckSphereI (DeckSphereI.prod 𝓘(ℝ,DeckSphereF)) ∞
            (fun p => Bundle.TotalSpace.mk' DeckSphereF p (t p)) ∧
          (∀ p, t (selectedSphereMove ν d p) = lift d p (s p)) ∧
          ∀ (p : DeckSphere) (v : TangentSpace DeckSphereI p),
            A t (selectedSphereMove ν d p) (mfderiv DeckSphereI DeckSphereI (selectedSphereMove ν d) p v) =
              lift d p (A s p v)) := by
  let _ : Zℝ.IsContMDiff DeckSphereI ∞ := sm
  let _ : ∀ p : DeckSphere, NormedAddCommGroup (Zℝ.Fiber p) :=
    fun _ => inferInstanceAs (NormedAddCommGroup DeckSphereF)
  let _ : ∀ p : DeckSphere, NormedSpace ℝ (Zℝ.Fiber p) :=
    fun _ => inferInstanceAs (NormedSpace ℝ DeckSphereF)
  intro AZ read lift hSameA hRead hLift totalLift hTotalOne hTotalMul hTotalSmooth form hCovector hLocal
  have hComplexChart {i : Bool} {p : DeckSphere} (hp : p ∈ Zℂ.baseSet i) : p ∈ W i := by
    simpa only [hBaseC] using hp
  have hRealChart {i : Bool} {p : DeckSphere} (hp : p ∈ Zℝ.baseSet i) : p ∈ W i := by
    simpa only [hBaseR] using hp
  let readCore (i : Bool) (p : DeckSphere) (hp : p ∈ Zℂ.baseSet i) :
      N.Fiber p ≃L[ℂ] DeckSphereF := read i p (hComplexChart hp)
  have hCoreMove (d : DeckGroup ν) (i : Bool) (p : DeckSphere) (hp : p ∈ Zℂ.baseSet i) :
      selectedSphereMove ν d p ∈ Zℂ.baseSet i := by
    simpa only [hBaseC] using (hMovesChart d i p).mp (hComplexChart hp)
  have hTransport :=
    OriginalRemovedSphereConnectionKeepsItsSameDeckCovariance.the_same_removed_sphere_lift_intertwines_the_same_native_connection
      ν N Zℝ Zℂ sm (selectedSphereMove ν) τdeck aForm A hOne hMul hMove AZ readCore lift
      hFiber hTopology hBundle hReal hNorm hRealNorm hSameA hCore hCoreMove
      (fun i p hp => hRead i p (hComplexChart hp))
      (fun d i p hp hm v => hLift d i p (hComplexChart hp) (hComplexChart hm) v)
      hTotalOne hTotalMul hTotalSmooth
      (fun d i p v hp => hCovector d i p v (hRealChart hp))
      (fun i σ p hp hσ v => hLocal i σ p (hRealChart hp) hσ v)
  exact ⟨hTransport.2.2, hTransport.1⟩


theorem the_same_selected_sphere_connection_inherits_its_actual_deck_transport :
    KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasPreservesItsSameCyclicSphereConnection.ExpectedSameCyclicSphereConnectionHasItsNativeHermitianDeterminantAndASD → ExpectedSameSelectedSphereIsEquivariantWithItsActualCyclicConnection := by
  intro hBase
  classical
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ :=
    hBase m basisColor ν ell K₀ O U θ g₀ A J M E₀
      hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
      hM hSource
  refine ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, ?_⟩
  intro x₀ a₀ budget z₀ radius₀ centered hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hradius₀ hObserved
  obtain ⟨heRaw, s₀, mass, Nbase, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, hWindows, hCountable, hCore⟩ :=
    hObservation x₀ a₀ budget z₀ radius₀ hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hradius₀ hObserved
  refine ⟨heRaw, s₀, mass, Nbase, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, hWindows, ?_, hCore⟩
  intro r hr hrUpper I K P
  obtain ⟨Odeck, z, offsets, localOrder, hLocalOrder, s, v, Ain, f,
    hDeckInteger, hDeckOne, hDeckMul, hCentersDeck, hCountCover, hEach, hAnchor⟩ :=
    hCountable r hr hrUpper
  refine ⟨Odeck, z, offsets, localOrder, hLocalOrder, s, v, Ain, f,
    hDeckInteger, hDeckOne, hDeckMul, hCentersDeck, hCountCover, hEach, ?_⟩
  obtain ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀, β, L₀, v₀, Ain₀,
    localOrder₀, hLocalOrder₀, hCenters, ht₀, hr₀, hLowerPos, hβLower, hβUpper, hLimits₀, hEnergy₀,
    hBounds₀, hScale₀, hMetric₀, hFixed₀, hMoving₀, hEquiv₀, hGaugeDeck₀, hAin₀, hJin₀, hRaw₀,
    hWeakGauge₀, hGaugeSource₀, hChange₀, hCoverAll,
    r₁, start, L, hr₁, hStart, hSame, hDelay, hLimits, hNoneLimit, hMass, hNonflat, hPairs⟩ := hAnchor
  refine ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀, β, L₀, v₀, Ain₀,
    localOrder₀, hLocalOrder₀, hCenters, ht₀, hr₀, hLowerPos, hβLower, hβUpper, hLimits₀, hEnergy₀,
    hBounds₀, hScale₀, hMetric₀, hFixed₀, hMoving₀, hEquiv₀, hGaugeDeck₀, hAin₀, hJin₀, hRaw₀,
    hWeakGauge₀, hGaugeSource₀, hChange₀, hCoverAll,
    r₁, start, L, hr₁, hStart, hSame, hDelay, hLimits, hNoneLimit, hMass, hNonflat, ?_⟩
  intro g T Uloc W stored u a Jdel h b jb H₁ H₂ ψ
  obtain ⟨hOpenReverse, hCoordinates, hCompose, hSU, hSelf, hTriple, Kex, C, hExhaust, hJets,
    r₂, startH, Lh, H, DH, hr₂, hNative, hOverlap, hHUnitary, hHSelf, hHTriple, hSmoothA, hSmoothH,
    hMassRefined, hNonflatRefined, hConnectionData⟩ := hPairs
  refine ⟨hOpenReverse, hCoordinates, hCompose, hSU, hSelf, hTriple, Kex, C, hExhaust, hJets,
    r₂, startH, Lh, H, DH, hr₂, hNative, hOverlap, hHUnitary, hHSelf, hHTriple, hSmoothA, hSmoothH,
    hMassRefined, hNonflatRefined, ?_⟩


  obtain ⟨hScale, hClassical, indexAt, hAt, hDensity, hConnection⟩ := hConnectionData
  refine ⟨hScale, hClassical, indexAt, hAt, ?_, hConnection⟩
  obtain ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, hGlobalFrame⟩ := hDensity
  refine ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, ?_⟩
  let centerAll : Option I → E4 := fun i => i.elim c₀ z
  let fChart (i : Option I) (x : E4) := centerAll i + r • x
  let p (i : Option I) (x : E4) := r⁻¹ • (x - centerAll i)
  let Uphys (i : Option I) := fChart i '' Uloc
  let C (i : Option I) : Fin 4 → E4 → V := nativeLimitValue basisColor (L i)
  let Bp (i : Option I) (k : Fin 4) (x : E4) := matrixRead (r⁻¹ • C i k (p i x))
  let h (i j : Option I) (x : E4) := H (i, j) (p i x)
  let Fcl (i : Option I) (x : E4) : Fin 4 → Fin 4 → V :=
    curvatureRow (fun k => C i k x) (fun d k => derivativeRow (C i k) d x)
  let Fv (i : Option I) (x : E4) (k l : Fin 4) : V := r⁻¹ ^ 2 • Fcl i (p i x) k l
  let fEnergy (x : E4) : ℝ := coordinateTwoSquare (Fv (indexAt x) x)
  obtain ⟨Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal, hFrows, hFenergy, hFintegrable,
    hDeckEnergy⟩ := hGlobalFrame
  refine ⟨Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal, hFrows, hFenergy, hFintegrable, ?_⟩
  let Fglobal (y : E4) (k l : Fin 4) := actualAd ((Gu (indexAt y) y)⁻¹) (Fv (indexAt y) y k l)
  obtain ⟨Oaxis, hSpatial, hLift, hLiftOne, hLiftMul, hConj, hOne, hMul,
    hTransport, hStageInv, hCases⟩ := hDeckEnergy
  refine ⟨Oaxis, hSpatial, hLift, hLiftOne, hLiftMul, hConj, hOne, hMul, hTransport, hStageInv, ?_⟩
  rcases hCases with hBounded | hFar
  · obtain ⟨sub, b, hSub, hOffTendsto, hLimOne, hLimMul, hLimUniform, hLimPres,
      hLimInv, hLimIntegral, hAxis, hMoving⟩ := hBounded
    refine Or.inl ⟨sub, b, hSub, hOffTendsto, hLimOne, hLimMul, hLimUniform, hLimPres,
      hLimInv, hLimIntegral, hAxis, ?_⟩
    obtain ⟨hPhysical, hSourcePoint, hIdentity, hComposition, hUniformMove, hOpen, hMoves,
      hStarts, hGaugeIdentity, hGaugeProduct, hGaugeRows⟩ := hMoving
    refine ⟨hPhysical, hSourcePoint, hIdentity, hComposition, hUniformMove, hOpen, hMoves,
      hStarts, hGaugeIdentity, hGaugeProduct, ?_⟩
    obtain ⟨hWeakGauge, hCommonRows, hWindow, rDeck, KDeck, startDeck, LDeck, liftLim, liftRows,
      hrDeck, hKDeck, hLDeck, hContDeck, hEqDeck, hSUDeck, hMoveId, hMoveProd,
      hLimId, hLimDiag, hLimProduct, hSmoothRows, hGlobalLift⟩ := hGaugeRows
    refine ⟨hWeakGauge, hCommonRows, hWindow, rDeck, KDeck, startDeck, LDeck, liftLim, liftRows,
      hrDeck, hKDeck, hLDeck, hContDeck, hEqDeck, hSUDeck, hMoveId, hMoveProd,
      hLimId, hLimDiag, hLimProduct, hSmoothRows, ?_⟩
    obtain ⟨Λ, hLiftPhysical, hΛSmooth, hΛOne, hΛMul, hΛRows, hOnAxis⟩ := hGlobalLift
    refine ⟨Λ, hLiftPhysical, hΛSmooth, hΛOne, hΛMul, hΛRows, ?_⟩
    obtain ⟨hAxisA, hAxisMatrix, hAxisOne, hAxisMul, hAxisRows, hAxisCurvature, hAxisASD,
      hAxisCovariance, hAxisEnergy, hCharacter, hRadial⟩ := hOnAxis
    refine ⟨hAxisA, hAxisMatrix, hAxisOne, hAxisMul, hAxisRows, hAxisCurvature, hAxisASD,
      hAxisCovariance, hAxisEnergy, hCharacter, ?_⟩
    obtain ⟨Q, P, Ru, Arad, hConjugator, hODE, hEndValue, hAtZero, hSmoothRu, hEquivariantRu,
      hSmoothRadial, hRadialRead, hRadialRows, hRadialCurvature, hInversion⟩ := hRadial
    refine ⟨Q, P, Ru, Arad, hConjugator, hODE, hEndValue, hAtZero, hSmoothRu, hEquivariantRu,
      hSmoothRadial, hRadialRead, hRadialRows, hRadialCurvature, ?_⟩
    obtain ⟨hInvolutive, hCommute, hInvSmooth, hInvCount, hInvRows, hInvCurv, hInvEnergy, hInvSmall,
      hAnnular⟩ := hInversion
    refine ⟨hInvolutive, hCommute, hInvSmooth, hInvCount, hInvRows, hInvCurv, hInvEnergy, hInvSmall, ?_⟩
    obtain ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, hFamily⟩ := hAnnular
    refine ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, ?_⟩
    intro shellScale hShellScale
    obtain ⟨sPatch, δPatch, centersShell, hsPatch, hsPatchUpper, hδPatch, hδScale,
      hCentersShell, hBand, hBallOuter, RPatch, hRPatch, hRPatchSmall, hDyadicCover,
      hDyadicPatches, hEnergyShell, N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec,
      Csup, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hFixedPatches, hMovePatch, hMovePatchComp, hPatchLiftOne,
      hPatchLiftComp, hPatchJets, hPatchDecay, hOverlapLimits⟩ := hFamily shellScale hShellScale
    refine ⟨sPatch, δPatch, centersShell, hsPatch, hsPatchUpper, hδPatch, hδScale,
      hCentersShell, hBand, hBallOuter, RPatch, hRPatch, hRPatchSmall, hDyadicCover,
      hDyadicPatches, hEnergyShell, N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec,
      Csup, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hFixedPatches, hMovePatch, hMovePatchComp, hPatchLiftOne,
      hPatchLiftComp, hPatchJets, hPatchDecay, ?_⟩
    obtain ⟨tShell, rowLim, htShell, htShellStart, hRowLimit, hRowOne, hRowComp, hRowAxis,
      hFrames⟩ := hOverlapLimits
    refine ⟨tShell, rowLim, htShell, htShellStart, hRowLimit, hRowOne, hRowComp, hRowAxis, ?_⟩
    obtain ⟨inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hOpenAnn,
      hSimply, hAnnDeck, hAnnCover, hFrameLocal, hFrameGlue, hFrameDeck, hAnnularRows⟩ := hFrames
    refine ⟨inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hOpenAnn,
      hSimply, hAnnDeck, hAnnCover, hFrameLocal, hFrameGlue, hFrameDeck, ?_⟩
    obtain ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnDecay, hCut⟩ := hAnnularRows
    refine ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnDecay, ?_⟩
    obtain ⟨cutRadius, hSphericalTrace, hTraceDecay, hFill⟩ := hCut
    refine ⟨cutRadius, hSphericalTrace, hTraceDecay, ?_⟩
    obtain ⟨cutoff, unitRead, hCutoffSmooth, hCutoffBounds, hCutoffZero, hCutoffOne,
      hUnitRead, hFillRows, hFillDecay, hExtension⟩ := hFill
    refine ⟨cutoff, unitRead, hCutoffSmooth, hCutoffBounds, hCutoffZero, hCutoffOne,
      hUnitRead, hFillRows, hFillDecay, ?_⟩
    obtain ⟨gap, radiusExt, outerField, hOutsideRows, hJoined⟩ := hExtension
    refine ⟨gap, radiusExt, outerField, hOutsideRows, ?_⟩
    obtain ⟨hPhysicalCut, hPhysicalPos, hMatch, hJoinedWeak, hJoinedDeck, hJoinedCurvature,
      hJoinedDecay, hSobolev⟩ := hJoined
    refine ⟨hPhysicalCut, hPhysicalPos, hMatch, hJoinedWeak, hJoinedDeck, hJoinedCurvature,
      hJoinedDecay, ?_⟩
    obtain ⟨X₂, tr₂, X₃, tr₃, P₃₂, εG, δG, CG, δW, EW, ZW, QW, C₃W, C₆W, CsecW,
      hTrace₂, hTrace₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hSameTrace,
      hεG, hδG, hCG, hδW, hEW, hZW, hQW, hC₃W, hC₆W, hCsecW,
      hSmallRadius, hSoftening⟩ := hSobolev
    refine ⟨X₂, tr₂, X₃, tr₃, P₃₂, εG, δG, CG, δW, EW, ZW, QW, C₃W, C₆W, CsecW,
      hTrace₂, hTrace₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hSameTrace,
      hεG, hδG, hCG, hδW, hEW, hZW, hQW, hC₃W, hC₆W, hCsecW,
      hSmallRadius, ?_⟩
    intro Rb hRb
    obtain ⟨Nsoft, soft, hSoftStart, hSoftRows, hSoftDecay, hSoftEnergy, hSmallCoulomb⟩ :=
      hSoftening Rb hRb
    refine ⟨Nsoft, soft, hSoftStart, hSoftRows, hSoftDecay, hSoftEnergy, ?_⟩
    intro hRbLe hEnergySmall
    obtain ⟨Ncg, v, U, a, a₄, a₁₂, hCoulombStart, hCoulombRows, hSelfDualDecay, hLimit⟩ :=
      hSmallCoulomb hRbLe hEnergySmall
    refine ⟨Ncg, v, U, a, a₄, a₁₂, hCoulombStart, hCoulombRows, hSelfDualDecay, ?_⟩
    obtain ⟨sC, w, w₄, hsC, hLimitStart, hValueWeak, hValueStrong, hJetWeak, hRead₄,
      hNorm₄, hLimitNormal, hLimitDelta, hLimitASD, hLimitDeck, hLimitCut, hRegular⟩ := hLimit
    refine ⟨sC, w, w₄, hsC, hLimitStart, hValueWeak, hValueStrong, hJetWeak, hRead₄,
      hNorm₄, hLimitNormal, hLimitDelta, hLimitASD, hLimitDeck, hLimitCut, ?_⟩
    intro hSmallW16
    obtain ⟨hNormSmall, hW16, Breg, hRegSmooth, hRegRows, hRegASD, hRegDeck, hCompare⟩ :=
      hRegular hSmallW16
    refine ⟨hNormSmall, hW16, Breg, hRegSmooth, hRegRows, hRegASD, hRegDeck, ?_⟩
    obtain ⟨Ncmp, Ccmp, Bseq, hCcmp, hComparisonJets, hSequenceLimit, hClutchLimit⟩ := hCompare
    refine ⟨Ncmp, Ccmp, Bseq, hCcmp, hComparisonJets, hSequenceLimit, ?_⟩
    obtain ⟨sT, Glim, hsT, hClutchStart, hGContinuous, hGUniform, hGSmooth, hGDeck,
      hGDerivative, hGRow, hGCurvature, hSphereLimit, hHomotopy, hClutchInverse,
      hClutchClass, hSphereData⟩ := hClutchLimit
    refine ⟨sT, Glim, hsT, hClutchStart, hGContinuous, hGUniform, hGSmooth, hGDeck,
      hGDerivative, hGRow, hGCurvature, hSphereLimit, hHomotopy, hClutchInverse,
      hClutchClass, ?_⟩
    obtain ⟨hOut, hInn, hCoverSphere, hOverlapSphere, hTransitionSphere, hInnerSmooth,
      hInnerASD, hGPhysical, hGPhysicalRow, hInnerCurvature, hClutchDeck, hClutchSphere, hSelectedSphere⟩ :=
      hSphereData
    refine ⟨hOut, hInn, hCoverSphere, hOverlapSphere, hTransitionSphere, hInnerSmooth,
      hInnerASD, hGPhysical, hGPhysicalRow, hInnerCurvature, hClutchDeck, hClutchSphere, ?_⟩
    obtain ⟨hClutchSmooth, hClutchRows, Zℝ, Zℂ, hZℂBase, hZℝBase, hZℂIndex, hZℝIndex,
      hComplexChange, hRealChange, hChangeSmooth, hChangeDet, hChangeInner, aForm,
      hCoeff, hCoeffSmooth, hCoeffChange, hCore, sm, Δ, hDelta, hDeltaNonzero,
      hDeltaNorm, hPreserveDelta, N, hFiber, hTopology, hBundle, hRealBundle, hComplexBundle,
      hNorm, hHermitian, hRealNorm, hDet, nativeA, hNativeA, hComplexLeibniz,
      hHermitianPres, hDetPres, hASD, hNative, hRemaining⟩ := hSelectedSphere
    refine ⟨hClutchSmooth, hClutchRows, Zℝ, Zℂ, hZℂBase, hZℝBase, hZℂIndex, hZℝIndex,
      hComplexChange, hRealChange, hChangeSmooth, hChangeDet, hChangeInner, aForm,
      hCoeff, hCoeffSmooth, hCoeffChange, hCore, sm, Δ, hDelta, hDeltaNonzero,
      hDeltaNorm, hPreserveDelta, N, hFiber, hTopology, hBundle, hRealBundle, hComplexBundle,
      hNorm, hHermitian, hRealNorm, hDet, nativeA, hNativeA, hComplexLeibniz,
      hHermitianPres, hDetPres, hASD, ?_⟩
    let _ : Zℝ.IsContMDiff DeckSphereI ∞ := sm
    let _ : ∀ p : DeckSphere, NormedAddCommGroup (Zℝ.Fiber p) :=
      fun _ => inferInstanceAs (NormedAddCommGroup DeckSphereF)
    let _ : ∀ p : DeckSphere, NormedSpace ℝ (Zℝ.Fiber p) :=
      fun _ => inferInstanceAs (NormedSpace ℝ DeckSphereF)
    obtain ⟨AZ, hSameA, hSmoothAZ, hLocal⟩ := hNative
    obtain ⟨hMoveOne, hMoveMul, hMoveSmooth, hMoveAxis, hMovesChart, hMoveCoord, hMoveIndex,
      hMoveGauge, read, lift, hRead, hReadLift, hTotalOne, hTotalMul, hTotalSmooth, hDetLift,
      hQuotientAndClutch⟩ := hRemaining
    refine ⟨⟨AZ, hSameA, hSmoothAZ, hLocal⟩, hMoveOne, hMoveMul, hMoveSmooth, hMoveAxis,
      hMovesChart, hMoveCoord, hMoveIndex, hMoveGauge, read, lift, hRead, hReadLift,
      hTotalOne, hTotalMul, hTotalSmooth, hDetLift, ?_⟩
    let τdeck := actualFiniteDeckLift ν ell
    have hCovector := selectedPhysicalCovectorKeepsItsSameDeckRows ν Rb hRb Oaxis τdeck
      Breg Arad aForm hOut hInn hRadialRows hRegDeck hMoveSmooth hMovesChart hMoveCoord hCoeff
    have hSameLift := selectedLiftHasItsSameOriginalConnectionTransport ν (selectedChartSet Rb)
      N Zℝ Zℂ sm τdeck aForm nativeA hFiber hTopology hBundle hRealBundle hNorm hRealNorm
      hCore hZℝBase hZℂBase hMoveOne hMoveMul hMoveSmooth hMovesChart
      AZ read lift hSameA hRead hReadLift hTotalOne hTotalMul hTotalSmooth hCovector hLocal
    exact ⟨selectedGeneratorHasTheOriginalAngle ν, hSameLift.1, hSameLift.2, hQuotientAndClutch⟩
  · exact Or.inr hFar


theorem the_actual_observed_countable_atlas_transports_its_same_selected_sphere_connection_by_the_deck :
    ExpectedSameSelectedSphereIsEquivariantWithItsActualCyclicConnection :=
  the_same_selected_sphere_connection_inherits_its_actual_deck_transport
    KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasPreservesItsSameCyclicSphereConnection.the_actual_observed_countable_atlas_preserves_its_same_cyclic_sphere_connection

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck

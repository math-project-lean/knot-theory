import KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineStageHasItsActualSmallEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalSmallPhysicalDeckChartsHaveTheirActualCoulombStages
import KnotHolonomy.ProofExecution20261113.OriginalGoodAffineWindowsHaveTheirActualCoulombGauges
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoverHasItsCommonPhysicalChartTail
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
import KnotHolonomy.ProofExecution20261113.OriginalSeparatorGoodCoverHasItsActualSynchronizedCoulombStages
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombStagesYieldTheirNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalSynchronizedSeparatorGaugesKeepTheirMeasuredOverlaps
import KnotHolonomy.ProofExecution20261113.OriginalExhaustedStageTransitionsKeepTheirActualPhysicalFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge

/-
One native module, same D190 row and one buffered pair. The inlined adapters read
physical D197 rows. No separate CP006 object, replacement child, or global gauge.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

section CP007Zero

/- CP007 SOURCE DRAFT. Existing originals stay immutable. The only new evidence carried
   across the original physical early/finite/strong stages is the exact same native energy
   inequality and scale-square forcing cap in W16. In the actual lower call use empty P,
   coreMass=0; reconstruct the old protected integral from identical native density.
   No kernel result is asserted. -/




open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Zero

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

def ActualOriginalAffineStageAtZeroCoreKeepsScaledW16 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (η ηNear δ δW ε C E Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < η ∧ 0 < ηNear ∧ 0 < δ ∧ 0 < δW ∧ 0 < ε ∧ 0 < C ∧ 0 < E ∧
      0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
      ∀ (ν ell : ℕ) [NeZero ν],
      ∀ (K O P : Set E4) (x₀ y : E4) (r α M : ℝ)
        (d : E4 → ℝ) (g₀ g G : MetricField) (normal : Sphere → Fin 4 → ℝ)
        (A₀ : Fin 4 → E4 → V) (J₀ : Fin 4 → Fin 4 → E4 → V)
        (e : E4 → ℝ) (ξ₀ : E4 → PairValues),
        let ψ := fun x : E4 => y + r • x
        let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
        let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
        let F₀ := fun x i j => curvatureRow (fun k => A₀ k x) (fun k l => J₀ k l x) i j
        let eStage := fun x : E4 => r ^ 4 * e (ψ x)
        let ξ := fun (x : E4) (p : Fin 6) => r ^ 2 • ξ₀ (ψ x) p
        IsCompact K → IsOpen O → O ⊆ K → ψ '' Ball ⊆ O → P ⊆ Ball →
        0 < r → r ≤ 1 → 0 ≤ M →
        (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
        (∀ x ∈ ClosedBall, (g x).PosDef) →
        physicalCoefficientRows g d G normal →
        Measurable d₀ →
        (∀ x ∈ ClosedBall, g x = g₀ (ψ x) ∧ (1 / 2 : ℝ) ≤ d x ∧ d x ≤ 2) →
        (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
        (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η) →
        (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
          |fderiv ℝ (fun z => G z i j) x (S4StereographicMetric.basis k)| ≤ η) →
        (∀ x ∈ ClosedBall, ‖g x - 1‖ < ηNear) →
        (∀ x ∈ Ball, ∀ i j k : Fin 4,
          ‖fderiv ℝ (fun z => G z i j) x (S4StereographicMetric.basis k)‖ ≤ 1) →
        (∀ k x, ψ (integerDeck ν k x) = centered k (ψ x)) →
        (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
          G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
            integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) →
        OriginalNativeAffineWeakRows K O A₀ J₀ →
        (∀ (k : ℤ) i, A₀ i =ᵐ[(volume : Measure E4).restrict (ψ '' Ball)] fun z : E4 =>
          ∑ j : Fin 4, integerRotationEntry ν k j i • actualAd (integerLift ν ell k)⁻¹ (A₀ j (centered k z))) →
        (∀ᵐ z ∂(volume : Measure E4).restrict (ψ '' Ball),
          e z = protectedCurvatureDensity (d₀ z) g₀ z (F₀ z)) →
        Integrable eStage (volume : Measure E4) →
        (∫ x in P, eStage x) = α →
        (∫ x in Ball, eStage x) < ε ^ 2 →
        (∀ᵐ z ∂physicalVolume (ψ '' Ball) d₀, ∀ p,
          positiveProjectedPair (g₀ z) (nativePairRead (F₀ z)) p = ξ₀ z p) →
        (∀ p, MemLp (fun z => ξ₀ z p) ⊤ (physicalVolume (ψ '' Ball) d₀) ∧
          eLpNorm (fun z => ξ₀ z p) ⊤ (physicalVolume (ψ '' Ball) d₀) ≤ ENNReal.ofReal M) →
        ∃ (A : Fin 4 → X) (F : Curvature 2) (v : GaugeSecondJet)
          (U : E4 → SU2) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
          (∀ i, (fun x : E4 => (A i).val.1 x) =ᵐ[μ] fun x => r • A₀ i (ψ x)) ∧
          (∀ j i, (fun x : E4 => (A i).val.2 j x) =ᵐ[μ] fun x => r ^ 2 • J₀ j i (ψ x)) ∧
          (∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] fun x => r ^ 2 • F₀ (ψ x) i j) ∧
          actualWeakBallCurvatureEnergy g d F = ENNReal.ofReal (∫ x in Ball, eStage x) ∧
          weakMatrixSecond v ∧ Measurable U ∧
          ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
          (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
            fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
          (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
            (U x : Matrix2) * matrixRead ((A i).val.1 x) -
              matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
          traceNormal tr normal a =ᵐ[σ] (0 : Sphere → V) ∧
          metricDelta d G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
          (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
          ‖a₄‖ < δ ∧ ‖a₄‖ ≤ δW ∧
          ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (actualWeakBallCurvatureEnergy g d F).toReal ∧
          (∀ᵐ x ∂μ, ∀ i j,
            curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j =
              actualAd (U x) (F i j x)) ∧
          (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball d) ∧
            eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (r ^ 2 * M)) ∧
          (∀ᵐ x ∂physicalVolume Ball d, ∀ p,
            ‖ξ x p‖ ≤ r ^ 2 * M ∧
              positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) ∧
          (fun x => protectedCurvatureDensity (d x) g x
            (curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x))) =ᵐ[μ] eStage ∧
          (∫ x in P, protectedCurvatureDensity (d x) g x
            (curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x))) = α ∧
          SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec M ∧
           SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec (r ^ 2 * M)

open OriginalAffineWeakConnectionEntersItsActualCoulombGraph
  (the_same_actual_affine_connection_enters_its_trace_graph_and_curvature
    the_same_actual_affine_connection_keeps_its_integer_deck_rows)
open OriginalAffineStageReadsItsActualPhysicalForcing
  (the_same_actual_affine_stage_reads_its_positive_projected_forcing)
open OriginalDeckCoulombKeepsItsCommonEnergyAndW16
  (the_same_actual_original_deck_coulomb_keeps_its_common_energy_and_w16)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy
  (the_actual_quartic_rescaling_keeps_its_metric_curvature_density
    the_actual_adjoint_gauge_keeps_the_same_metric_density)

open private affine_pull_actual_ae weak_energy_eq_integral_of_actual_density from
  KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option Elab.async false
set_option maxRecDepth 8192

theorem the_same_actual_affine_stage_at_zero_core_keeps_scaled_w16 :
    ActualOriginalAffineStageAtZeroCoreKeepsScaledW16 := by
  intro m basisColor
  obtain ⟨X, tr, η, ηNear, δ, δW, ε, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
      hη, hηNear, hδ, hδW, hε, hC, hE, hQ, hC₃, hC₆, hC_sec, hCoulomb⟩ :=
    the_same_actual_original_deck_coulomb_keeps_its_common_energy_and_w16
      m basisColor (1 / 2) 1 (by norm_num) (by norm_num)
  refine ⟨X, tr, η, ηNear, δ, δW, ε, C, E, Q, C₃, C₆, C_sec,
    hGraph, hClosed, hComplete, hη, hηNear, hδ, hδW, hε, hC, hE, hQ, hC₃, hC₆, hC_sec, ?_⟩
  intro ν ell hν K O P x₀ y r α M d g₀ g G normal A₀ J₀ e ξ₀ ψ centered d₀ F₀ eStage ξ
    hCompact hOpen hOK hBall hPB hr hrOne hM hSmooth hPos hPhysical hD₀ hMetricBounds
    hInverse hMetric hMetricDerivative hNear hDerivativeBound hIntertwining hDeckMetric hNative
    hOriginalDeck hOriginalDensity hIntegrable hPlateau hSmallStage hProjected₀ hForcing₀
  have hDensityLower : ∀ x ∈ ClosedBall, (1 / 2 : ℝ) ≤ d x :=
    fun x hx => (hMetricBounds x hx).2.1
  have hMetricOnBall : ∀ x ∈ Ball, g x = g₀ (ψ x) ∧ d x = d₀ (ψ x) := by
    intro x hx
    have hxClosed := Metric.ball_subset_closedBall hx
    have hGram := (hMetricBounds x hxClosed).1
    refine ⟨hGram, ?_⟩
    change d x = Real.sqrt ((g₀ (ψ x)).det)
    rw [(hPhysical.2.2.1 x hxClosed).2.1, hGram]
  obtain ⟨A, hA, hJ, hAffineCurvature⟩ :=
    the_same_actual_affine_connection_enters_its_trace_graph_and_curvature
      K O A₀ J₀ y r X tr hCompact hOpen hOK hr hBall hNative hGraph
  have hDeck :=
    the_same_actual_affine_connection_keeps_its_integer_deck_rows
      ν ell x₀ y r A₀ X A hr hIntertwining hA hOriginalDeck
  obtain ⟨F, hF, _hFinite, hGaugeForEnergy⟩ :=
    hCoulomb g G d normal hSmooth hPos hPhysical hInverse hMetric hMetricDerivative
      hNear hDensityLower hDerivativeBound ν ell hDeckMetric A hDeck
  have hScale (i j : Fin 4) :
      (fun x : E4 => F i j x) =ᵐ[μ] fun x => r ^ 2 • F₀ (ψ x) i j :=
    (hF i j).trans (hAffineCurvature.mono fun _ hx => hx i j)
  have hScaleAll : ∀ᵐ x ∂μ, ∀ i j, F i j x = r ^ 2 • F₀ (ψ x) i j :=
    ae_all_iff.2 (fun i => ae_all_iff.2 (hScale i))
  have hOnBall : ∀ᵐ x ∂μ, x ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hPull : ∀ᵐ x ∂μ,
      e (ψ x) = protectedCurvatureDensity (d₀ (ψ x)) g₀ (ψ x) (F₀ (ψ x)) :=
    affine_pull_actual_ae y r hr Ball
      (fun z => e z = protectedCurvatureDensity (d₀ z) g₀ z (F₀ z)) hOriginalDensity
  have hDensity :
      (fun x => protectedCurvatureDensity (d x) g x (fun i j => F i j x)) =ᵐ[μ] eStage := by
    filter_upwards [hOnBall, hPull, hScaleAll] with x hx hz hFx
    have hCurvature : (fun i j => F i j x) = fun i j => r ^ 2 • F₀ (ψ x) i j :=
      funext fun i => funext (hFx i)
    obtain ⟨hGram, hDet⟩ := hMetricOnBall x hx
    change protectedCurvatureDensity (d x) g x (fun i j => F i j x) = r ^ 4 * e (ψ x)
    rw [hCurvature, the_actual_quartic_rescaling_keeps_its_metric_curvature_density
      g₀ g x (ψ x) (d x) r (F₀ (ψ x)) hGram, hDet, hz]
  have hEnergy : actualWeakBallCurvatureEnergy g d F =
      ENNReal.ofReal (∫ x in Ball, eStage x) :=
    weak_energy_eq_integral_of_actual_density g G d normal F eStage hPhysical hIntegrable hDensity
  have hSmall : actualWeakBallCurvatureEnergy g d F < ENNReal.ofReal (ε ^ 2) := by
    rw [hEnergy]
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hε 2)).2 hSmallStage
  obtain ⟨v, U, a, a₄, hWeak, hMeas, hValue, hGaugeDeck, hDifferential, hNormal, hDelta, hRead₄,
      hNorm₄, hNorm₄W, hBound, hGaugeCurvature, hRegularity⟩ := hGaugeForEnergy hSmall
  obtain ⟨hForcing, hForcingBound, hProjected⟩ :=
    the_same_actual_affine_stage_reads_its_positive_projected_forcing
      y r M g₀ g d₀ d F₀ (fun x i j => F i j x) ξ₀ hr hM hD₀
      hPhysical.1.continuous.measurable hMetricOnBall hScaleAll hProjected₀ hForcing₀
  have hForcingUniform : ∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball d) ∧
      eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal M := by
    have hrSquare : r ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hr.le hrOne 2
    have hSize : r ^ 2 * M ≤ M := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hrSquare hM
    intro p
    exact ⟨(hForcing p).1, (hForcing p).2.trans (ENNReal.ofReal_le_ofReal hSize)⟩
  have hW16 : SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec M := by
    simpa only [mul_one] using hRegularity ξ M hM hForcingUniform hProjected
  have hW16Scaled : SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec (r ^ 2 * M) := by
    simpa only [mul_one] using hRegularity ξ (r ^ 2 * M)
      (mul_nonneg (sq_nonneg r) hM) hForcing hProjected
  have hBothForcing : ∀ᵐ x ∂physicalVolume Ball d, ∀ p,
      ‖ξ x p‖ ≤ r ^ 2 * M ∧
        positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p := by
    filter_upwards [hForcingBound, hProjected] with x hxBound hxProjection
    exact fun p => ⟨hxBound p, hxProjection p⟩
  let Fa : E4 → Fin 4 → Fin 4 → V :=
    fun x => curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x)
  have hGaugedDensity : (fun x => protectedCurvatureDensity (d x) g x (Fa x)) =ᵐ[μ] eStage := by
    filter_upwards [hGaugeCurvature, hDensity] with x hxGauge hxDensity
    have hCurvature : Fa x = fun i j => actualAd (U x) (F i j x) :=
      funext fun i => funext (hxGauge i)
    change protectedCurvatureDensity (d x) g x (Fa x) = eStage x
    rw [hCurvature, the_actual_adjoint_gauge_keeps_the_same_metric_density]
    exact hxDensity
  have hRestrict : (volume : Measure E4).restrict P ≤ μ := Measure.restrict_mono_set volume hPB
  have hGaugedPlateau : (∫ x in P, protectedCurvatureDensity (d x) g x (Fa x)) = α :=
    (integral_congr_ae (hGaugedDensity.filter_mono (ae_mono hRestrict))).trans hPlateau
  exact ⟨A, F, v, U, a, a₄, hA, hJ, hScale, hEnergy, hWeak, hMeas, hValue, hGaugeDeck,
    hDifferential, hNormal, hDelta, hRead₄, hNorm₄, hNorm₄W, hBound, hGaugeCurvature,
    hForcing, hBothForcing, hGaugedDensity, hGaugedPlateau, hW16, hW16Scaled⟩

end KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Zero

end CP007Zero

section CP007Moving

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Moving

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

def ActualPhysicalWindowsKeepTheirTrueShiftAndScaledW16 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec CH₁ : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧ 0 < CH₁ ∧
    ∀ (ν ell : ℕ) [NeZero ν]
      (K₀ O U : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M : ℝ),
      let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ (k : ℤ) x, x ∈ U → centered k x ∈ U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (centered k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
    ∀ (y : ℕ → E4) (r : ℕ → ℝ),
      let ψ := fun n (x : E4) => y n + r n • x
      let eLoc := fun n x => (r n)^4 * e n (ψ n x)
      let ξ := fun n x p => (r n)^2 • ξ₀ n (ψ n x) p
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      Tendsto y atTop (𝓝 x₀) → Tendsto r atTop (𝓝 0) → (∀ n, 0 < r n) →
      (∀ n (k : ℤ), integerDeck ν k (y n - x₀) = y n - x₀) →
      (∀ᶠ n in atTop, (∫ x in Ball, eLoc n x) < ε^2) →
    ∃ (N : ℕ) (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
      (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
      let s := fun n : ℕ => n + N
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      StrictMono s ∧ (∀ n, 0 < r (s n) ∧ r (s n) ≤ 1 ∧ ψ (s n) '' ClosedBall ⊆ U) ∧
      (∀ n (k : ℤ) x, ψ (s n) (integerDeck ν k x) = centered k (ψ (s n) x)) ∧
      (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
      (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (s n) x) ∧
        q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
      (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
      (∀ n, Measurable (gm n)) ∧
      (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
      (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
      (∀ n x j i k, x ∈ K → Γ n x j i k = nativeChristoffel (q n) x j i k) ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ‖gm n x - 1‖ ≤ ε') ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ i j,
        ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖Γ n x j i k‖ ≤ ε') ∧
      (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x => r (s n) • A (s n) i (ψ (s n) x)) ∧
      (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ]
        fun x => (r (s n))^2 • J (s n) j i (ψ (s n) x)) ∧
      (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x => (r (s n))^2 • F₀ (s n) (ψ (s n) x) i j) ∧
      (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
        ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
      (∀ n (k : ℤ), (fun x : E4 => aGauge n (integerDeck ν k x)) =ᵐ[μ]
        fun x => integerLift ν ell k * aGauge n x * (integerLift ν ell k)⁻¹) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
        (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
          matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
      (∀ n, ‖a₄ n‖ ≤ δ ∧ traceNormal tr (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
        metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
        SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M ∧
        SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec ((r (s n))^2 * M) ∧
        ‖(fun i => (a n i).val)‖ + ‖a₄ n‖ ≤
          CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, eLoc (s n) x)).toReal) ∧
      (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
      (∀ n p, MemLp (fun x => ξ (s n) x p) ⊤ (physicalVolume Ball (d n)) ∧
        eLpNorm (fun x => ξ (s n) x p) ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((r (s n))^2 * M)) ∧
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        ‖ξ (s n) x p‖ ≤ (r (s n))^2 * M ∧
        positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ (s n) x p) ∧
      (∀ n, Integrable (eLoc (s n)) (volume : Measure E4) ∧ (∫ x in Ball, eLoc (s n) x) < ε^2) ∧
      (∀ n, f n =ᵐ[μ] eLoc (s n)) ∧
      (∀ n, (∫ x in P, f n x) = (∫ x in P, eLoc (s n) x))

open KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Zero (the_same_actual_affine_stage_at_zero_core_keeps_scaled_w16)

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalMovedRescalingHasItsActualPhysicalStageMargins
  (the_same_actual_moving_rescaling_has_its_physical_stage_margins)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalMovedRescalingHasItsActualSmoothMetric (actualAffineScale actualCentredRotation)
open OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation (pullGram)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)

open private actual_source_color_on_volume from
  KnotHolonomy.ProofExecution20261113.OriginalObservedOrdinaryPlateauHasItsActualCoulombStages
open private deck_intCast_surjective from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

/-- The index tail is shared by the stage margins, scale bound, and energy bound. -/
theorem the_same_actual_physical_windows_keep_their_true_shift_and_scaled_w16 :
    ActualPhysicalWindowsKeepTheirTrueShiftAndScaledW16 := by
  intro m basisColor
  obtain ⟨X, tr, η, ηNear, δ, _, ε, CH₁, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hη, hηNear, hδ, _, hε, hCH, hE, hQ, hC₃, hC₆, hCsec, hStageGauge⟩ :=
    the_same_actual_affine_stage_at_zero_core_keeps_scaled_w16 m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, CH₁, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hCH, ?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M centered d₀ F₀ ξ₀
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPositive hgDeck hWeak hOriginalADeck
    he hM hSource y r ψ eLoc ξ K P hy hr hrPos hFixed hSmallEnergy
  obtain ⟨rot, hSpatial, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  let rep (k : ℤ) : DeckGroup ν := Multiplicative.ofAdd (k : ZMod ν)
  have hDeckCoord (k : ℤ) (x : E4) : rot (rep k) x = integerDeck ν k x := hSpatial k x
  have hEntry (k : ℤ) (i j : Fin 4) :
      rotationEntry (rot (rep k)) i j = integerRotationEntry ν k i j := by
    unfold rotationEntry integerRotationEntry
    rw [hDeckCoord]
  have hRotFixed (n : ℕ) (γ : DeckGroup ν) : rot γ (y n - x₀) = y n - x₀ := by
    obtain ⟨k, rfl⟩ := deck_intCast_surjective ν γ
    exact (hDeckCoord k _).trans (hFixed n k)
  have hOriginalMetricDeck (γ : DeckGroup ν) (x : E4) (hx : x ∈ U)
      (hγx : actualCentredRotation x₀ (rot γ) x ∈ U) :
      g₀ (actualCentredRotation x₀ (rot γ) x) = pullGram (rot γ) (g₀ x) := by
    obtain ⟨k, rfl⟩ := deck_intCast_surjective ν γ
    have hCenter : actualCentredRotation x₀ (rot (rep k)) x = centered k x := by
      unfold actualCentredRotation
      exact congrArg (x₀ + ·) (hDeckCoord k (x - x₀))
    ext i j
    rw [hCenter] at hγx ⊢
    rw [hgDeck k x hx hγx i j]
    let R : Matrix (Fin 4) (Fin 4) ℝ := rotationEntry (rot (rep k))
    change _ = ((R * g₀ x) * Rᵀ) i j
    rw [Matrix.mul_apply, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.transpose_apply]
    dsimp only [R]
    rw [hEntry, hEntry]
  have hIntertwining (n : ℕ) (k : ℤ) (x : E4) :
      ψ n (integerDeck ν k x) = centered k (ψ n x) := by
    change y n + r n • integerDeck ν k x = x₀ + integerDeck ν k (y n + r n • x - x₀)
    rw [← hDeckCoord k x, ← hDeckCoord k (y n + r n • x - x₀)]
    rw [show y n + r n • x - x₀ = (y n - x₀) + r n • x by abel,
      map_add, map_smul, hRotFixed n (rep k)]
    abel
  have hd₀ : Measurable d₀ :=
    Real.continuous_sqrt.measurable.comp (continuous_id.matrix_det.measurable.comp hgMeas)
  have hd₀Pos (x : E4) (hx : x ∈ U) : 0 < d₀ x :=
    Real.sqrt_pos.2 (hgPositive x hx).det_pos
  let ζ (n : ℕ) (c : Fin m) (p : Fin 6) (x : E4) := colorRead basisColor c (ξ₀ n x p)
  have hColor (n : ℕ) (c : Fin m) (p : Fin 6) :=
    actual_source_color_on_volume m basisColor U d₀ (fun x => ξ₀ n x p) M
      hU.measurableSet hd₀ hd₀Pos hM (hSource n p).1 (hSource n p).2 c
  obtain ⟨W, gm₀, Γ₀, _, _, _, hWU, hgm₀, hInv₀, hΓ₀, hRead, hCompact, hStageMetric⟩ :=
    the_same_actual_moving_rescaling_has_its_physical_stage_margins
      (DeckGroup ν) rot U x₀ g₀ hU hx₀ hgSmooth hgPositive hgAt hOriginalMetricDeck
      y r hy hr hrPos hRotFixed m ζ M hM
      (fun n c p => (hColor n c p).1) (fun n c p => (hColor n c p).2)
  have hScaleOne : ∀ᶠ n in atTop, r n ≤ 1 :=
    (hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => le_of_lt h
  have hReady := (hStageMetric ηNear hηNear η hη (min η 1) (lt_min hη zero_lt_one)).and
    (hScaleOne.and hSmallEnergy)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hReady
  let s (n : ℕ) := n + N
  have hs : Tendsto s atTop atTop := tendsto_add_atTop_nat N
  have hTailReady (n : ℕ) := hN (s n) (Nat.le_add_left N n)
  let gm (n : ℕ) := gm₀ (s n)
  let Γ (n : ℕ) := Γ₀ (s n)
  choose q G d normal hSmooth hRows hSame _ hChristoffel hInvBound hGBound
    hGDeriv hDensity _ hMetricDeck using fun n => (hTailReady n).1
  have hClosedImage (n : ℕ) : ψ (s n) '' ClosedBall ⊆ U := by
    rintro z ⟨x, hx, rfl⟩
    exact hWU (hSame n x hx).1
  have hBallImage (n : ℕ) : ψ (s n) '' Ball ⊆ U :=
    (Set.image_mono Metric.ball_subset_closedBall).trans (hClosedImage n)
  have hPB : P ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hKClosed : K ⊆ ClosedBall := Metric.closedBall_subset_closedBall (by norm_num)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hOriginalMetric (n : ℕ) (x : E4) (hx : x ∈ ClosedBall) :
      q n x = g₀ (ψ (s n) x) := (hSame n x hx).2.2.1.trans (hRead (s n) x (hSame n x hx).1).1
  have hGDeck (n : ℕ) (k : ℤ) (x : E4) (hx : x ∈ ClosedBall) (i j : Fin 4) :
      G n (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q' : Fin 4,
        integerRotationEntry ν k i p * G n x p q' * integerRotationEntry ν k j q' := by
    simpa only [hDeckCoord, hEntry] using (hMetricDeck n (rep k) x hx).2.2 i j
  have hSourceRestricted (n : ℕ) (p : Fin 6) :
      MemLp (fun z => ξ₀ (s n) z p) ⊤ (physicalVolume (ψ (s n) '' Ball) d₀) ∧
      eLpNorm (fun z => ξ₀ (s n) z p) ⊤ (physicalVolume (ψ (s n) '' Ball) d₀) ≤
        ENNReal.ofReal M := by
    have hMeasure : physicalVolume (ψ (s n) '' Ball) d₀ ≤ physicalVolume U d₀ := by
      unfold physicalVolume
      rw [← restrict_withDensity' _ _, ← restrict_withDensity' _ _]
      exact Measure.restrict_mono (hBallImage n) le_rfl
    exact ⟨(hSource (s n) p).1.mono_measure hMeasure,
      (eLpNorm_mono_measure (fun z => ξ₀ (s n) z p) hMeasure).trans (hSource (s n) p).2⟩
  have hIntegrable (n : ℕ) : Integrable (eLoc (s n)) (volume : Measure E4) := by
    have hTranslated : Integrable (fun x => e (s n) (y (s n) + x)) (volume : Measure E4) :=
      (measurePreserving_add_left volume (y (s n))).integrable_comp_of_integrable (he (s n)).1
    exact (hTranslated.comp_smul (hrPos (s n)).ne').const_mul _
  have hGauged (n : ℕ) :=
    hStageGauge ν ell K₀ O (∅ : Set E4) x₀ (y (s n)) (r (s n)) 0 M (d n) g₀ (q n) (G n)
      (normal n) (A (s n)) (J (s n)) (e (s n)) (ξ₀ (s n)) hK₀ hO hOK ((hBallImage n).trans hUO)
      (Set.empty_subset Ball) (hrPos (s n)) (hTailReady n).2.1 hM (hSmooth n)
      (fun x hx => (hSame n x hx).2.1) (hRows n) hd₀
      (fun x hx => ⟨hOriginalMetric n x hx, hDensity n x hx⟩)
      (hInvBound n) (hGBound n)
      (fun x hx i j k => (hGDeriv n x hx i j k).trans (min_le_left _ _))
      (fun x hx => (hSame n x hx).2.2.2)
      (fun x hx i j k => by
        rw [Real.norm_eq_abs]
        exact (hGDeriv n x (Metric.ball_subset_closedBall hx) i j k).trans (min_le_right _ _))
      (hIntertwining (s n)) (hGDeck n) (hWeak (s n))
      (fun k i => (hOriginalADeck (s n) k i).filter_mono
        (ae_mono (Measure.restrict_mono (hBallImage n) le_rfl)))
      ((he (s n)).2.filter_mono (ae_mono (Measure.restrict_mono (hBallImage n) le_rfl)))
      (hIntegrable n) (by simp) (hTailReady n).2.2 (Filter.Eventually.of_forall fun _ _ => rfl)
      (hSourceRestricted n)
  choose Ain F v aGauge a a₄ hAin hJin hF hFullEnergy hWeakMatrix hGaugeMeas hGaugeValue
    hGaugeDeck hGaugeDifferential hNormal hCoulomb hA₄ hδ₄ _ hQuant hCovariance hForcing
    hForcingRead hDensityEq _ hW16 hW16Scaled using hGauged
  have hCoreMass (n : ℕ) :
      (∫ x in P, protectedCurvatureDensity (d n x) (q n) x
        (curvatureRow (fun k => (a n k).val.1 x) (fun k l => (a n l).val.2 k x))) =
        ∫ x in P, eLoc (s n) x :=
    integral_congr_ae ((hDensityEq n).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hPB)))
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hCost (n : ℕ) : ‖(fun i => (a n i).val)‖ + ‖a₄ n‖ ≤
      CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, eLoc (s n) x)).toReal := by
    simpa only [hFullEnergy n] using hQuant n
  obtain ⟨hMetricLimit, hInverseLimit, hChristoffelLimit, _, _, _⟩ := hCompact K hK
  refine ⟨N, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄,
    strictMono_id.add_const N, fun n => ⟨hrPos (s n), (hTailReady n).2.1, hClosedImage n⟩,
    fun n => hIntertwining (s n), hSmooth, ?_, hRows,
    fun n => hgm₀ (s n), fun n => hInv₀ (s n), fun n => hΓ₀ (s n), ?_,
    fun ε' hε' => hs.eventually (hMetricLimit ε' hε'),
    fun ε' hε' => hs.eventually (hInverseLimit ε' hε'),
    fun ε' hε' => hs.eventually (hChristoffelLimit ε' hε'),
    hAin, hJin, hF, fun n => ⟨hWeakMatrix n, hGaugeMeas n, hGaugeValue n⟩,
    hGaugeDeck, hGaugeDifferential, fun n => ⟨(hδ₄ n).le, hNormal n, hCoulomb n, hW16 n, hW16Scaled n, hCost n⟩,
    hA₄, hCovariance, hForcing, hForcingRead,
    fun n => ⟨hIntegrable n, (hTailReady n).2.2⟩, hDensityEq, hCoreMass⟩
  · intro n x hx
    exact ⟨(hSame n x hx).2.1, hOriginalMetric n x hx, (hSame n x hx).2.2.1,
      hDensity n x hx⟩
  · intro n x j i k hx
    exact (hChristoffel n x (hKClosed hx) j i k).symm

end KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Moving

end CP007Moving

section CP007Synchronized

open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Synchronized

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

open OriginalGoodCoverHasItsCommonPhysicalChartTail
  (the_actual_nested_affine_chart_keeps_its_own_energy)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Moving
  (the_same_actual_physical_windows_keep_their_true_shift_and_scaled_w16)
open OriginalMovingConcentrationUsesItsActualDeckOrbit
  (the_actual_order_one_deck_and_lift_are_trivial)
open private order_one_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalObservedOrdinaryPlateauHasItsActualCoulombStages
open private affine_image_closedBall from
  KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau
open private setIntegral_finset_biUnion_le_sum from
  KnotHolonomy.ProofExecution20261113.OriginalSmallAxisChartsDetectTheirActualPlateauMass

private theorem d194_same_selected_chart_quartic
    (Y c : E4) (s a α : ℝ) (e : E4 → ℝ)
    (hs : 0 < s) (ha : 0 < a) (he : Integrable e (volume : Measure E4))
    (hePos : ∀ x, 0 ≤ e x)
    (hBound : ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e x)))
      (Metric.closedBall (Y + s • c) (s * a)) < ENNReal.ofReal α) :
    let base := fun x : E4 => Y + s • x
    let physical := fun x : E4 => base c + (s * a) • x
    let baseEnergy := fun x => s^4 * e (base x)
    let chartEnergy := fun x => (s * a)^4 * e (physical x)
    Integrable chartEnergy (volume : Measure E4) ∧
      (∀ B : Set E4, MeasurableSet B →
        (∫ x in B, chartEnergy x) = (∫ x in physical '' B, e x)) ∧
      (∫ x in Ball, chartEnergy x) < α ∧
      (∫ x in Metric.closedBall c a, baseEnergy x) < α := by
  intro base physical baseEnergy chartEnergy
  obtain ⟨_, hInt, hImage, hIntegral⟩ :=
    the_actual_nested_affine_chart_keeps_its_own_energy Y c s a e hs ha he
  have hPhysicalImage :
      physical '' Metric.closedBall (0 : E4) 1 =
        Metric.closedBall (Y + s • c) (s * a) := by
    have h := affine_image_closedBall (Y + s • c) (0 : E4) (s * a) 1 (mul_pos hs ha)
    simpa only [physical, base, smul_zero, add_zero, mul_one] using h
  have hIntegralClosed : (∫ x in Metric.closedBall (Y + s • c) (s * a), e x) < α := by
    rw [withDensity_apply _ measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal he.integrableOn (Eventually.of_forall hePos)] at hBound
    exact lt_of_not_ge fun hGe => (not_lt_of_ge (ENNReal.ofReal_le_ofReal hGe)) hBound
  have hChartClosed : (∫ x in Metric.closedBall (0 : E4) 1, chartEnergy x) < α := by
    have h := (hIntegral (Metric.closedBall (0 : E4) 1) measurableSet_closedBall).2
    change (∫ x in Metric.closedBall (0 : E4) 1, chartEnergy x) =
      (∫ x in physical '' Metric.closedBall (0 : E4) 1, e x) at h
    rw [h, hPhysicalImage]
    exact hIntegralClosed
  have hBaseClosed : (∫ x in Metric.closedBall c a, baseEnergy x) < α := by
    have h := (hIntegral (Metric.closedBall (0 : E4) 1) measurableSet_closedBall).1
    rw [hImage 1, mul_one] at h
    exact lt_of_eq_of_lt h.symm hChartClosed
  have hStagePos (x : E4) : 0 ≤ chartEnergy x :=
    mul_nonneg (pow_nonneg (mul_pos hs ha).le 4) (hePos (physical x))
  have hChartOpen : (∫ x in Ball, chartEnergy x) < α :=
    (setIntegral_mono_set hInt.integrableOn (Eventually.of_forall hStagePos)
      (Eventually.of_forall Metric.ball_subset_closedBall)).trans_lt hChartClosed
  exact ⟨hInt, fun B hB => (hIntegral B hB).2, hChartOpen, hBaseClosed⟩

private theorem d194_actual_finite_cover_integral
    (Cpt : Set E4) (centers : Finset E4) (radius : E4 → ℝ) (f : E4 → ℝ) (α : ℝ)
    (hCover : Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8))
    (hf : Integrable f (volume : Measure E4)) (hn : ∀ x, 0 ≤ f x)
    (hRad : ∀ c ∈ centers, 0 < radius c)
    (hBound : ∀ c ∈ centers, (∫ x in Metric.closedBall c (radius c), f x) ≤ α) :
    (∫ x in Cpt, f x) ≤ (centers.card : ℝ) * α := by
  have hClosedCover : Cpt ⊆ ⋃ c ∈ centers, Metric.closedBall c (radius c) := by
    intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hCover hx)
    obtain ⟨hcMem, hxBall⟩ := Set.mem_iUnion.mp hc
    have hp := hRad c hcMem
    have hRadius : radius c / 8 ≤ radius c := by linarith
    have hSub : Metric.ball c (radius c / 8) ⊆ Metric.closedBall c (radius c) :=
      (Metric.ball_subset_ball hRadius).trans Metric.ball_subset_closedBall
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hcMem, hSub hxBall⟩⟩
  calc
    (∫ x in Cpt, f x) ≤ ∫ x in ⋃ c ∈ centers, Metric.closedBall c (radius c), f x :=
      setIntegral_mono_set hf.integrableOn (Eventually.of_forall hn) (Eventually.of_forall hClosedCover)
    _ ≤ ∑ c ∈ centers, ∫ x in Metric.closedBall c (radius c), f x :=
      setIntegral_finset_biUnion_le_sum f hf hn (fun c => Metric.closedBall c (radius c))
        (fun _ => measurableSet_closedBall) centers
    _ ≤ ∑ _c ∈ centers, α := Finset.sum_le_sum hBound
    _ = (centers.card : ℝ) * α := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem d194_advance_common_stage {cut N : ℕ} (hle : cut ≤ N) (n : ℕ) :
    (n + (N - cut)) + cut = n + N := by
  rw [Nat.add_assoc, Nat.sub_add_cancel hle]


theorem the_same_separator_good_cover_keeps_the_scaled_stage_budgets :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec CH₁ : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧ 0 < CH₁ ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U Cpt : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → E4) (s : ℕ → ℝ) (radius : E4 → ℝ) (centers : Finset E4),
      let D := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let base := fun n (x : E4) => Y n + s n • x
      let baseEnergy := fun n x => (s n)^4 * e (ι n) (base n x)
      let l := fun n c => s n * radius c
      let ψ := fun n c (x : E4) => base n c + l n c • x
      let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      IsCompact Cpt → (centers : Set E4) ⊆ Cpt →
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) →
      (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) →
      (∀ᶠ n in atTop, ∀ c ∈ centers,
        observed (ι n) (Metric.closedBall (base n c) (l n c)) < ENNReal.ofReal α) →
      ∃ N : ℕ,
        let tail := fun n : ℕ => n + N
        StrictMono tail ∧ (StrictMono ι → StrictMono (ι ∘ tail)) ∧
        (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
        (∀ n c, c ∈ centers →
          observed (ι (tail n)) (Metric.closedBall (base (tail n) c) (l (tail n) c)) < ENNReal.ofReal α) ∧
      ∀ c ∈ centers,
        ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
          (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
          (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
          (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
          let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
          let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
          let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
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
            SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M ∧
             SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec ((l (tail n) c)^2 * M) ∧
             ‖(fun i => (a n i).val)‖ + ‖a₄ n‖ ≤
               CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, eChart (tail n) c x)).toReal) ∧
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
              (∫ x in ψ (tail n) c '' B, e (ι (tail n)) x)) := by
  classical
  intro m basisColor
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, CH₁, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hCH, hMakeWindows⟩ :=
    the_same_actual_physical_windows_keep_their_true_shift_and_scaled_w16 m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, CH₁, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hCH, ?_⟩
  intro ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s radius centers
    D d₀ F₀ ξ₀ observed base baseEnergy l ψ eChart
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hOriginalMetricDeck hWeak
    hOriginalConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos
    hCompact hCenters hCover hRadius hSelectedMass
  obtain ⟨coverCut, hCoverTail⟩ := Filter.eventually_atTop.mp hSelectedMass
  have hChartAt (n : ℕ) (c : E4) (hc : c ∈ centers) (hn : coverCut ≤ n) :=
    d194_same_selected_chart_quartic (Y n) c (s n) (radius c) α (e (ι n))
      (hsPos n) (hRadius c hc).1 (he (ι n)).1 (heNonneg (ι n)) (hCoverTail n hn c hc)
  have hBaseIntegrable (n : ℕ) :
      Integrable (baseEnergy n) (volume : Measure E4) :=
    (the_actual_affine_quartic_mass_uses_its_own_image
      (e (ι n)) (Y n) (s n) (hsPos n) (he (ι n)).1).1
  have hBaseNonneg (n : ℕ) (x : E4) : 0 ≤ baseEnergy n x :=
    mul_nonneg (pow_nonneg (hsPos n).le 4) (heNonneg (ι n) (base n x))

  let fixed (c : E4) := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
  let localOrder (c : E4) : ℕ := if fixed c then ν else 1
  have hOrder (c : E4) : NeZero (localOrder c) := by
    by_cases h : fixed c
    · simpa only [localOrder, ite_eq_left h] using hν
    · simpa only [localOrder, ite_eq_right h] using (inferInstance : NeZero (1 : ℕ))
  have hLocalFixed (c : E4) (n : ℕ) (k : ℤ) :
      integerDeck (localOrder c) k (base n c - x₀) = base n c - x₀ := by
    by_cases h : fixed c
    · simpa only [localOrder, ite_eq_left h] using h n k
    · simpa only [localOrder, ite_eq_right h] using
        (the_actual_order_one_deck_and_lift_are_trivial ell k).1 (base n c - x₀)
  have hMetricDeck (c : E4) (k : ℤ) (x : E4) (hx : x ∈ U)
      (hDeckx : x₀ + integerDeck (localOrder c) k (x - x₀) ∈ U) (i j : Fin 4) :
      g₀ (x₀ + integerDeck (localOrder c) k (x - x₀)) i j =
        ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry (localOrder c) k i p * g₀ x p q *
            integerRotationEntry (localOrder c) k j q := by
    by_cases h : fixed c
    · have hDeckx' : D k x ∈ U := by
        simpa only [localOrder, ite_eq_left h] using hDeckx
      simpa only [localOrder, ite_eq_left h] using hOriginalMetricDeck k x hx hDeckx' i j
    · rw [show localOrder c = 1 by simp only [localOrder, ite_eq_right h]]
      obtain ⟨hDeck, _, hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial ell k
      simp [hDeck, hEntry, Matrix.one_apply]
  have hConnectionDeck (c : E4) (n : ℕ) (k : ℤ) (i : Fin 4) :
      A n i =ᵐ[(volume : Measure E4).restrict U] fun x =>
        ∑ j : Fin 4, integerRotationEntry (localOrder c) k j i •
          actualAd (integerLift (localOrder c) ell k)⁻¹
            (A n j (x₀ + integerDeck (localOrder c) k (x - x₀))) := by
    by_cases h : fixed c
    · simpa only [localOrder, ite_eq_left h] using hOriginalConnectionDeck n k i
    · rw [show localOrder c = 1 by simp only [localOrder, ite_eq_right h]]
      obtain ⟨hDeck, hLift, hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial ell k
      exact Eventually.of_forall fun x => by
        simp [hDeck, hLift, hEntry, Matrix.one_apply, order_one_adjoint]

  -- B1970 receives the original chart sequence and its eventual strict energy bound.
  have hCenterLimit (c : E4) : Tendsto (fun n => base n c) atTop (𝓝 x₀) := by
    simpa only [base, zero_smul, add_zero] using hY.add (hs.smul_const c)
  have hScaleLimit (c : E4) : Tendsto (fun n => l n c) atTop (𝓝 0) := by
    simpa only [l, zero_mul] using hs.mul_const (radius c)
  have hScalePos (c : E4) (hc : c ∈ centers) (n : ℕ) : 0 < l n c :=
    mul_pos (hsPos n) (hRadius c hc).1
  have hEnergyEventually (c : E4) (hc : c ∈ centers) :
      ∀ᶠ n in atTop, (∫ x in Ball, eChart n c x) < ε^2 := by
    refine Filter.eventually_atTop.2 ⟨coverCut, ?_⟩
    intro n hn
    exact (hChartAt n c hc hn).2.2.1.trans hαε
  have hLocalCharts (c : {c // c ∈ centers}) :=
    @hMakeWindows (localOrder c) ell (hOrder c) K₀ O U x₀ g₀
      (fun n => A (ι n)) (fun n => J (ι n)) (fun n => e (ι n)) M
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos (hMetricDeck c)
      (fun n => hWeak (ι n)) (fun n => hConnectionDeck c (ι n))
      (fun n => he (ι n)) hM (fun n => hSource (ι n))
      (fun n => base n c) (fun n => l n c) (hCenterLimit c) (hScaleLimit c)
      (hScalePos c c.property) (hLocalFixed c) (hEnergyEventually c c.property)

  -- Both the selected physical threshold and every actual local Coulomb entrance share one tail.
  let localCut (c : {c // c ∈ centers}) : ℕ := (hLocalCharts c).choose
  let N := max coverCut (centers.attach.sup localCut)
  have hCoverCut : coverCut ≤ N := le_max_left _ _
  have hLocalCut (c : {c // c ∈ centers}) : localCut c ≤ N :=
    (Finset.le_sup (s := centers.attach) (f := localCut) (Finset.mem_attach centers c)).trans
      (le_max_right _ _)
  have hTailStrict : StrictMono (fun n : ℕ => n + N) :=
    fun _ _ h => Nat.add_lt_add_right h N
  have hReady (n : ℕ) : coverCut ≤ n + N := by omega
  refine ⟨N, hTailStrict, fun hι => hι.comp hTailStrict, ?_, ?_, ?_⟩
  · intro n
    refine d194_actual_finite_cover_integral Cpt centers radius (baseEnergy (n + N))
      α hCover (hBaseIntegrable (n + N)) (hBaseNonneg (n + N))
      (fun c hc => (hRadius c hc).1) ?_
    intro c hc
    exact (hChartAt (n + N) c hc (hReady n)).2.2.2.le
  · intro n c hc
    exact hCoverTail (n + N) (hReady n) c hc
  · intro c hc
    let center : {c // c ∈ centers} := ⟨c, hc⟩
    obtain ⟨q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄,
      _, hWindow, hIntertwining, hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual,
      hGram, hInv, hΓ, hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb,
      hRead₄, hCovariance, hForcing, hForcingRead, hEnergy, hDensity, hPlateau⟩ :=
      (hLocalCharts center).choose_spec
    let shift (n : ℕ) := n + (N - localCut center)
    have hShift : Tendsto shift atTop atTop := tendsto_add_atTop_nat _
    have hStage (n : ℕ) : shift n + (hLocalCharts center).choose = n + N :=
      d194_advance_common_stage (hLocalCut center) n
    refine ⟨localOrder c, hOrder c,
      q ∘ shift, G ∘ shift, gm ∘ shift, d ∘ shift, normal ∘ shift, Γ ∘ shift,
      F ∘ shift, aGauge ∘ shift, v ∘ shift, Ain ∘ shift, a ∘ shift, a₄ ∘ shift,
      fun h => ite_eq_left h, fun h => ite_eq_right h, ?_, ?_,
      fun n => hSmooth (shift n), ?_, fun n => hRows (shift n),
      fun n => hgm (shift n), fun n => hInvMeas (shift n), fun n => hΓMeas (shift n),
      fun n => hΓActual (shift n),
      fun τ hτ => hShift.eventually (hGram τ hτ),
      fun τ hτ => hShift.eventually (hInv τ hτ), ?_, ?_, ?_, ?_,
      fun n => hGauge (shift n), fun n => hGaugeDeck (shift n),
      fun n => hGaugeDerivative (shift n), ?_,
      fun n => hRead₄ (shift n), fun n => hCovariance (shift n), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k x
      simpa only [hStage n] using hIntertwining (shift n) k x
    · intro n
      simpa only [hStage n] using hWindow (shift n)
    · intro n x hx
      simpa only [hStage n, Function.comp_apply] using hMetric (shift n) x hx
    · intro τ hτ
      exact (hShift.eventually (hΓ τ hτ)).mono (fun _ h x hx i j k => h x hx j i k)
    · intro n i
      simpa only [hStage n, Function.comp_apply] using hAin (shift n) i
    · intro n j i
      simpa only [hStage n, Function.comp_apply] using hJin (shift n) j i
    · intro n i j
      simpa only [hStage n, Function.comp_apply] using hF (shift n) i j
    · intro n
      simpa only [hStage n, Function.comp_apply] using hCoulomb (shift n)
    · intro n p
      simpa only [hStage n, Function.comp_apply] using hForcing (shift n) p
    · intro n
      simpa only [hStage n, Function.comp_apply] using hForcingRead (shift n)
    · intro n
      simpa only [hStage n, Function.comp_apply] using hDensity (shift n)
    · intro n
      simpa only [hStage n] using hEnergy (shift n)
    · intro n
      simpa only [hStage n, Function.comp_apply] using hPlateau (shift n)
    · intro n B hB
      exact (hChartAt (n + N) c hc (hReady n)).2.1 B hB

#print axioms the_same_separator_good_cover_keeps_the_scaled_stage_budgets

end KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Synchronized

end CP007Synchronized

section CP007Strong

open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Strong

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

private theorem d196_chart_geometry :
    let Kchart := Metric.closedBall (0 : E4) (5 / 32)
    let Ochart := Metric.ball (0 : E4) (9 / 64)
    let Pstar := Metric.closedBall (0 : E4) (1 / 8)
    IsCompact Kchart ∧ IsOpen Ochart ∧ Ochart ⊆ Kchart ∧
    Kchart ⊆ OriginalGoodBallCoulombHasItsSameHolderFields.innerBall ∧
    IsCompact Pstar ∧ Pstar ⊆ Ochart ∧
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ochart ∧
      (∀ x ∈ Pstar, χ x = 1 ∧
        ∀ j : Fin 4, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) := by
  dsimp only
  refine ⟨isCompact_closedBall _ _, Metric.isOpen_ball, ?_, ?_,
    isCompact_closedBall _ _, Metric.closedBall_subset_ball (by norm_num), ?_⟩
  · exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  · exact Metric.closedBall_subset_ball (show (5 / 32 : ℝ) < 1 / 4 by norm_num)
  · let bump : ContDiffBump (0 : E4) := ⟨33 / 256, 35 / 256, by norm_num, by norm_num⟩
    refine ⟨bump, bump.contDiff, bump.hasCompactSupport, ?_, ?_⟩
    · rw [bump.tsupport_eq]
      exact Metric.closedBall_subset_ball (by norm_num [bump])
    · intro x hx
      have hInside : x ∈ Metric.ball (0 : E4) bump.rIn :=
        Metric.closedBall_subset_ball (by norm_num [bump]) hx
      have hGerm : (bump : E4 → ℝ) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
        bump.eventuallyEq_one_of_mem_ball hInside
      refine ⟨bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hInside), fun j => ?_⟩
      rw [hGerm.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

private theorem d196_finite_diagonal {α : Type*} (centers : Finset α)
    (Good : α → (ℕ → ℕ) → Prop)
    (extend : ∀ c ∈ centers, ∀ r : ℕ → ℕ, StrictMono r →
      ∃ t : ℕ → ℕ, StrictMono t ∧ Good c (r ∘ t))
    (persist : ∀ c ∈ centers, ∀ r t : ℕ → ℕ, StrictMono t → Good c r → Good c (r ∘ t)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ c ∈ centers, Good c τ := by
  classical
  induction centers using Finset.induction_on with
  | empty =>
      exact ⟨id, strictMono_id, by simp⟩
  | @insert c rest hc ih =>
      obtain ⟨r, hr, hrest⟩ := ih
        (fun d hd => extend d (Finset.mem_insert_of_mem hd))
        (fun d hd => persist d (Finset.mem_insert_of_mem hd))
      obtain ⟨t, ht, hcNew⟩ := extend c (Finset.mem_insert_self c rest) r hr
      refine ⟨r ∘ t, hr.comp ht, ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with hdc | hdr
      · subst d
        exact hcNew
      · exact persist d (Finset.mem_insert_of_mem hdr) r t ht (hrest d hdr)

theorem the_actual_scaled_separator_stages_keep_their_same_strong_limits :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec CH₁ : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧ 0 < CH₁ ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U Cpt : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → E4) (s : ℕ → ℝ) (radius : E4 → ℝ) (centers : Finset E4),
      let D := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let base := fun n (x : E4) => Y n + s n • x
      let baseEnergy := fun n x => (s n)^4 * e (ι n) (base n x)
      let l := fun n c => s n * radius c
      let ψ := fun n c (x : E4) => base n c + l n c • x
      let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      IsCompact Cpt → (centers : Set E4) ⊆ Cpt →
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) →
      (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) →
      (∀ᶠ n in atTop, ∀ c ∈ centers,
        observed (ι n) (Metric.closedBall (base n c) (l n c)) < ENNReal.ofReal α) →
      ∃ (N : ℕ) (τ : ℕ → ℕ),
        let tail := fun n : ℕ => n + N
        StrictMono tail ∧ StrictMono τ ∧
        (StrictMono ι → StrictMono (ι ∘ tail ∘ τ)) ∧
        (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
        (∀ n c, c ∈ centers →
          observed (ι (tail n)) (Metric.closedBall (base (tail n) c) (l (tail n) c)) < ENNReal.ofReal α) ∧
      ∀ c ∈ centers,
        ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
          (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
          (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
          (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
          let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
          let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
          let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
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
            SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M ∧
             SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec ((l (tail n) c)^2 * M) ∧
             ‖(fun i => (a n i).val)‖ + ‖a₄ n‖ ≤
               CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, eChart (tail n) c x)).toReal) ∧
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
          Tendsto (fun n => ∫ x, ‖eChart (tail (τ n)) c x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) := by
  classical
  intro m basisColor
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, CH₁, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hCH, hSynchronized⟩ :=
    KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Synchronized.the_same_separator_good_cover_keeps_the_scaled_stage_budgets
      m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, CH₁, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hCH, ?_⟩
  intro ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s radius centers
    D d₀ F₀ ξ₀ observed base baseEnergy l ψ eChart
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hOriginalMetricDeck hWeak
    hOriginalConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos
    hCompact hCenters hCover hRadius hSelectedMass
  obtain ⟨N, hTailMono, _, hResidualMass, hSelectedPhysical, hActualCharts⟩ :=
    @hSynchronized ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s radius centers
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hOriginalMetricDeck hWeak
      hOriginalConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos
      hCompact hCenters hCover hRadius hSelectedMass
  let tail : ℕ → ℕ := fun n => n + N
  let Kchart := Metric.closedBall (0 : E4) (5 / 32)
  let Ochart := Metric.ball (0 : E4) (9 / 64)
  let Pstar := Metric.closedBall (0 : E4) (1 / 8)
  have hTail : StrictMono tail := hTailMono
  obtain ⟨hKchart, hOchart, hOchartK, hKinner, hPstar, hPstarO,
    χ, hχ, hχCompact, hχO, hPlateau⟩ := d196_chart_geometry
  have hKclosed : Kchart ⊆ ClosedBall :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hKsmall : Kchart ⊆ Metric.closedBall (0 : E4) (3 / 16) :=
    Metric.closedBall_subset_closedBall (by norm_num)

  -- This is literally the original stage package and its native limit on τ.
  -- Persistence below transports only the subsequence, never the stage data or the limit.
  let Good (c : E4) (τ : ℕ → ℕ) : Prop :=
        ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
          (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
          (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
          (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
          let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
          let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
          let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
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
            SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M ∧
             SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec ((l (tail n) c)^2 * M) ∧
             ‖(fun i => (a n i).val)‖ + ‖a₄ n‖ ≤
               CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, eChart (tail n) c x)).toReal) ∧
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
          Tendsto (fun n => ∫ x, ‖eChart (tail (τ n)) c x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0)

  have hRefine (c : E4) (hc : c ∈ centers) (r : ℕ → ℕ) (hr : StrictMono r) :
      ∃ t : ℕ → ℕ, StrictMono t ∧ Good c (r ∘ t) := by
    obtain ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel⟩ := hActualCharts c hc
    let ρ : ℕ → ℝ := fun n => l (tail (r n)) c
    let ξ : ℕ → E4 → Fin 6 → V := fun n x p =>
      (ρ n)^2 • ξ₀ (ι (tail (r n))) (ψ (tail (r n)) c x) p
    have hρ : Tendsto ρ atTop (𝓝 0) := by
      simpa only [ρ, l, Function.comp_apply, zero_mul] using
        (hs.comp (hTail.comp hr).tendsto_atTop).mul_const (radius c)
    have hGmK (n : ℕ) (x : E4) (hx : x ∈ Kchart) :
        gm (r n) x = q (r n) x ∧ 0 ≤ d (r n) x ∧ d (r n) x ≤ 2 := by
      obtain ⟨_, _, hqgm, hdlo, hdhi⟩ := hMetric (r n) x (hKclosed hx)
      exact ⟨hqgm.symm, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hdlo, hdhi⟩
    obtain ⟨t, reps, L, Djet, ht, hRep, hLim, hJet, hWeakRows, hDiv, hASD,
      hMemStage, hMemLim, hStrong, hDensityStrong, hEnergyStrong⟩ :=
      OriginalGoodCoulombStagesYieldTheirNativeLimit.the_same_actual_good_coulomb_stages_yield_their_native_limit
        Kchart Ochart Pstar hKchart hOchart hOchartK hKinner hPstar hPstarO
        m basisColor X tr (a ∘ r) (a₄ ∘ r) (aGauge ∘ r)
        (fun n i j x => F (r n) i j x) ξ (q ∘ r) (G ∘ r) (gm ∘ r) (d ∘ r)
        (normal ∘ r) ρ (Γ ∘ r) (fun n => eChart (tail (r n)) c)
        E 8 Q C₃ C₆ C_sec δ M hGraph (fun n i => hRead₄ (r n) i)
        hE.le (by norm_num) hQ hC₃.le hC₆.le hCsec.le hδ.le hM
        (fun n => (hCoulomb (r n)).1) (fun n => (hCoulomb (r n)).2.2.2.1)
        (fun n => hMeas (r n)) (fun n j i => hInvMeas (r n) j i)
        (fun n j i k => hΓMeas (r n) j i k) hGmK
        (fun n x j i k hx => hΓNative (r n) x j i k (hKsmall hx))
        (fun ε' hε' => (hr.tendsto_atTop.eventually (hGram ε' hε')).mono
          fun _ hn x hx => hn x (hKsmall hx))
        (fun ε' hε' => (hr.tendsto_atTop.eventually (hInv ε' hε')).mono
          fun _ hn x hx j i => hn x (hKsmall hx) j i)
        (fun ε' hε' => (hr.tendsto_atTop.eventually (hΓ ε' hε')).mono
          fun _ hn x hx j i k => hn x (hKsmall hx) i j k)
        hρ (fun n i j => hSmooth (r n) i j)
        (fun n x hx => (hMetric (r n) x hx).1) (fun n => hCoefficient (r n))
        (fun n => (hGaugeJet (r n)).2.1) (fun n => (hCoulomb (r n)).2.2.1)
        (fun n p => (hForceLp (r n) p).1) (fun n => hForceRows (r n))
        (fun n => hCurvature (r n)) (fun n => hDensity (r n))
        χ hχ hχCompact hχO hPlateau
    refine ⟨t, ht, ?_⟩
    dsimp only [Good]
    exact ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
      (reps ∘ t), L, Djet, (fun n => hRep (t n)), hLim, hJet, hWeakRows,
      hDiv, hASD, hMemStage, hMemLim, hStrong, hDensityStrong, hEnergyStrong⟩

  have hPersist (c : E4) (_hc : c ∈ centers) (r t : ℕ → ℕ) (ht : StrictMono t)
      (hold : Good c r) : Good c (r ∘ t) := by
    dsimp only [Good] at hold ⊢
    obtain ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
      reps, L, Djet, hRep, hLim, hJet, hWeakRows,
      hDiv, hASD, hMemStage, hMemLim, hStrong, hDensityStrong, hEnergyStrong⟩ := hold
    exact ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
      (reps ∘ t), L, Djet, (fun n => hRep (t n)),
      (fun c' i => (hLim c' i).comp ht.tendsto_atTop), hJet, hWeakRows,
      hDiv, hASD, (fun n => hMemStage (t n)), hMemLim,
      (fun i j => (hStrong i j).comp ht.tendsto_atTop),
      hDensityStrong.comp ht.tendsto_atTop, hEnergyStrong.comp ht.tendsto_atTop⟩

  obtain ⟨τ, hτ, hCommon⟩ := d196_finite_diagonal centers Good hRefine hPersist
  exact ⟨N, τ, hTail, hτ, (fun hι => hι.comp (hTail.comp hτ)), hResidualMass,
    hSelectedPhysical, hCommon⟩

#print axioms the_actual_scaled_separator_stages_keep_their_same_strong_limits

end KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Strong

end CP007Strong

section CP007BufferedAdapters

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.PrepFixedD190BufferedAnnulusHasItsNativeWeakFrame
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (MatrixOverlapJet onAmbient the_same_actual_matrix_overlap_jets_have_one_uniform_subsequence
    the_actual_window_matrix_representatives_restrict_to_the_same_values)
open KnotHolonomy.ProofExecution20261113.OriginalExhaustedStageTransitionsKeepTheirActualPhysicalFirstJets
  (the_actual_continuous_stage_representatives_keep_their_same_overlap_weak_jet)
open KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
  (actualTransitionDerivative the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet)
open KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
  (the_actual_local_weak_six_jets_have_their_same_compact_window_approximation)
open KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (derivativeRow SmoothSecondApproximation)
open private overlapWeakDerivative_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem restrict_matrix_jet_to_subwindow
    {O W : Set E4} (hWO : W ⊆ O) {H : E4 → Matrix2}
    {D : Fin 4 → E4 → Matrix2} {Q : Fin 4 → Fin 4 → E4 → Matrix2}
    (h : MatrixOverlapJet O H D Q) : MatrixOverlapJet W H D Q := by
  have hle : (volume : Measure E4).restrict W ≤ volume.restrict O :=
    Measure.restrict_mono hWO le_rfl
  exact ⟨h.1.mono_measure hle,
    fun i => ⟨(h.2.1 i).1.mono_measure hle, overlapWeakDerivative_restrict hWO (h.2.1 i).2⟩,
    fun j i => ⟨(h.2.2 j i).1.mono_measure hle, overlapWeakDerivative_restrict hWO (h.2.2 j i).2⟩⟩

/-- D198 at a repeated copy of ONE existing D197 physical stage. The result's
continuous representative and its true C¹ derivative read this stage, not a newly selected limit. -/
theorem the_actual_buffered_overlap_has_its_same_c1_row
    (O K W : Set E4) (H : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2)
    (Q : Fin 4 → Fin 4 → E4 → Matrix2) (M : ℝ)
    (hO : IsOpen O) (hBall : O ⊆ Ball) (hK : IsCompact K) (hKO : K ⊆ O)
    (hW : IsOpen W) (hWK : W ⊆ K) (hM : 0 ≤ M) (hJet : MatrixOverlapJet O H D Q)
    (hH : (eLpNorm H 6 ((volume : Measure E4).restrict O)).toReal ≤ M)
    (hD : ∀ i, (eLpNorm (D i) 6 ((volume : Measure E4).restrict O)).toReal ≤ M)
    (hQ : ∀ j i, (eLpNorm (Q j i) 6 ((volume : Measure E4).restrict O)).toReal ≤ M) :
    ∃ (G : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2),
      G =ᵐ[((volume : Measure E4).restrict W)] H ∧
      (∀ i, P i =ᵐ[((volume : Measure E4).restrict W)] D i) ∧
      MatrixOverlapJet W G P Q ∧
      (∀ x ∈ W, HasFDerivAt G (actualTransitionDerivative (fun k => P k x)) x) ∧
      (∀ k x, x ∈ W → derivativeRow G k x = P k x) ∧ ContDiffOn ℝ 1 G W ∧
      (∀ i, ContinuousOn (P i) W) := by
  classical
  obtain ⟨rep,first,_,_,_,_,hRep,hFirst,_⟩ :=
    the_same_actual_matrix_overlap_jets_have_one_uniform_subsequence
      Unit K O hK hO hKO (fun _ _ => H) (fun _ _ => D) (fun _ _ => Q) M hM
      (fun _ _ => hJet) (fun _ _ => hH) (fun _ _ => hD) (fun _ _ => hQ)
  let G := onAmbient (rep 0 ())
  let P := fun k => onAmbient (first 0 () k)
  have hG := the_actual_window_matrix_representatives_restrict_to_the_same_values
    K W H (rep 0 ()) hK.isClosed.measurableSet.nullMeasurableSet hWK (hRep 0 ())
  have hP := fun i => the_actual_window_matrix_representatives_restrict_to_the_same_values
    K W (D i) (first 0 () i) hK.isClosed.measurableSet.nullMeasurableSet hWK (hFirst 0 () i)
  have hJ : MatrixOverlapJet W G P Q :=
    the_actual_continuous_stage_representatives_keep_their_same_overlap_weak_jet
      W H G D P Q (restrict_matrix_jet_to_subwindow (hWK.trans hKO) hJet) hG.1
        (fun i => (hP i).1)
  have hC := the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet
    W G P Q hW (hWK.trans (hKO.trans hBall)) hG.2 (fun i => (hP i).2) hJ
  exact ⟨G,P,hG.1,(fun i => (hP i).1),hJ,hC.1,hC.2.1,hC.2.2,(fun i => (hP i).2)⟩

theorem the_actual_weak_average_has_its_same_compact_approximants
    (O K W : Set E4) (a : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2)
    (J : Fin 4 → Fin 4 → E4 → Matrix2)
    (hO : IsOpen O) (hBall : O ⊆ Ball) (hK : IsCompact K) (hKO : K ⊆ O)
    (hW : IsOpen W) (hWK : W ⊆ K) (ha : ContinuousOn a O)
    (hD : ∀ i, ContinuousOn (D i) O) (hJet : MatrixOverlapJet O a D J) :
    ∃ f : ℕ → E4 → Matrix2, SmoothSecondApproximation W f a D J := by
  obtain ⟨f,hSmooth,hU,hDU,hA,hDA,hJA,hM⟩ :=
    the_actual_local_weak_six_jets_have_their_same_compact_window_approximation
      Matrix2 O K W a D J hO hBall hK hKO hW.measurableSet hWK ha hD hJet.1
      (fun i => ⟨(hJet.2.1 i).1,
        fun φ hφ hφc hφO => ((hJet.2.1 i).2 φ hφ hφc hφO).2.2⟩)
      (fun j i => ⟨(hJet.2.2 j i).1,
        fun φ hφ hφc hφO => ((hJet.2.2 j i).2 φ hφ hφc hφO).2.2⟩)
  exact ⟨f,⟨fun n => (hSmooth n).1.contDiffOn,hU.mono hWK,hA,hDA⟩,
    (fun i => (hDU i).mono hWK),hM,hJA⟩

end KnotHolonomy.ProofExecution20261113.PrepFixedD190BufferedAnnulusHasItsNativeWeakFrame

end CP007BufferedAdapters

section CP007CompactMean

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ProofExecution20261113.PrepD190ActualOverlapMeanCompactTail

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (SmoothFirstApproximation SmoothSecondApproximation WeakSecondJet StrongSixOn chainFirst chainSecond
    the_actual_smooth_chain_passes_to_its_identical_local_weak_second_jet)
open private su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private quaternionicCoefficients quaternionic_coefficients_su2 normalizeQuaternionic
  normalizedQuaternionic_is_unit normalizeQuaternionic_twosided
  normalizeQuaternionic_smooth_at determinant_positive_near_unit real_det_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Actual asymmetric mean of two native frames on their common overlap. Both
coefficients are positive; no assumed near-identity of the assigned critical gauge. -/
def originalLeftMean (t : ℝ) (h : Matrix2) : Matrix2 :=
  (1-t) • (1 : Matrix2) + t • h

def originalRightMean (t : ℝ) (h : SU2) : Matrix2 :=
  (1-t) • (↑(h⁻¹ : SU2) : Matrix2) + t • (1 : Matrix2)

def originalMeanInverse (t : ℝ) (h : Matrix2) : Matrix2 :=
  star (normalizeQuaternionic (originalLeftMean t h))

private theorem strong_drop {W : Set E4} {f : ℕ → E4 → Matrix2} {H : E4 → Matrix2}
    (h : StrongSixOn W f H) (N : ℕ) :
    StrongSixOn W (fun n => f (N+n)) H := by
  have hT : Tendsto (fun n : ℕ => N+n) atTop atTop :=
    (show StrictMono (fun n : ℕ => N+n) from fun _ _ hlt => Nat.add_lt_add_left hlt N).tendsto_atTop
  exact ⟨fun n => h.1 (N+n),h.2.1,h.2.2.comp hT⟩

private theorem uniform_drop {W : Set E4} {f : ℕ → E4 → Matrix2} {H : E4 → Matrix2}
    (h : TendstoUniformlyOn f H atTop W) (N : ℕ) :
    TendstoUniformlyOn (fun n => f (N+n)) H atTop W := by
  have hT : Tendsto (fun n : ℕ => N+n) atTop atTop :=
    (show StrictMono (fun n : ℕ => N+n) from fun _ _ hlt => Nat.add_lt_add_left hlt N).tendsto_atTop
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  exact hT.eventually (Metric.tendstoUniformlyOn_iff.mp h δ hδ)

private theorem approx_drop {W : Set E4} {f : ℕ → E4 → Matrix2} {H : E4 → Matrix2}
    {D : Fin 4 → E4 → Matrix2} {J : Fin 4 → Fin 4 → E4 → Matrix2}
    (h : SmoothSecondApproximation W f H D J) (N : ℕ) :
    SmoothSecondApproximation W (fun n => f (N+n)) H D J := by
  refine ⟨⟨fun n => h.1.1 (N+n),uniform_drop h.1.2.1 N,strong_drop h.1.2.2.1 N,
    fun i => strong_drop (h.1.2.2.2 i) N⟩, (fun i => uniform_drop (h.2.1 i) N), ?_,
    (fun j i => strong_drop (h.2.2.2 j i) N)⟩
  obtain ⟨M,hM,hBound⟩ := h.2.2.1
  exact ⟨M,hM,fun n x hx i => hBound (N+n) x hx i⟩

/-- This is the genuine compact range packet: constructed from the actual
relative representative and the uniform tail of its OWN smooth approximants. -/
theorem the_actual_native_relative_mean_builds_its_compact_tail
    (W : Set E4) (H : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2)
    (J : Fin 4 → Fin 4 → E4 → Matrix2) (f : ℕ → E4 → Matrix2)
    (hW : IsOpen W) (hBound : Bornology.IsBounded W)
    (hU : ∀ x ∈ W, H x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hF : SmoothSecondApproximation W f H D J) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ N : ℕ,
      (∀ x ∈ W, 0 < (originalLeftMean t (H x)).det.re) ∧
      SmoothSecondApproximation W (fun n => originalMeanInverse t ∘ f (N+n))
        (originalMeanInverse t ∘ H)
        (chainFirst (originalMeanInverse t) H D) (chainSecond (originalMeanInverse t) H D J) ∧
      WeakSecondJet W (originalMeanInverse t ∘ H)
        (chainFirst (originalMeanInverse t) H D) (chainSecond (originalMeanInverse t) H D J) := by
  obtain ⟨δ,hδ,hδPos⟩ := determinant_positive_near_unit
  let t := min (1/4 : ℝ) (δ/16)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have htOne : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htδ : t ≤ δ/16 := min_le_right _ _
  let C : Set Matrix2 := Metric.closedBall 0 2
  let S : Set Matrix2 := {X | 0 < (originalLeftMean t X).det.re}
  have hMean : ContDiff ℝ ∞ (originalLeftMean t) :=
    contDiff_const.add (contDiff_id.const_smul t)
  have hOpenS : IsOpen S :=
    (isOpen_lt continuous_const real_det_smooth.continuous).preimage hMean.continuous
  have hCS : C ⊆ S := by
    intro X hX
    have hNorm : ‖X‖ ≤ 2 := by
      simpa only [dist_zero_right] using (Metric.mem_closedBall.1 hX : dist X 0 ≤ 2)
    have hOne : ‖(1 : Matrix2)‖ ≤ 1 := su2_norm_le_one (1 : SU2)
    have heq : originalLeftMean t X - 1 = t • (X - 1) := by
      unfold originalLeftMean
      rw [sub_smul,one_smul,smul_sub]
      abel
    apply hδPos
    rw [heq,norm_smul,Real.norm_of_nonneg ht.le]
    have hB : ‖X-1‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_mul htδ hB (norm_nonneg _) (by positivity)).trans_lt (by linarith)
  have hSmooth : ContDiffOn ℝ ∞ (originalMeanInverse t) S := by
    intro X hx
    have h := (normalizeQuaternionic_smooth_at (originalLeftMean t X) hx).comp X hMean.contDiffAt
    exact ((show ContDiff ℝ ∞ (fun Y : Matrix2 => star Y) by
      exact (show Matrix2 →L[ℝ] Matrix2 from
        (show Matrix2 →ₗ[ℝ] Matrix2 from
          ⟨⟨Matrix.conjTranspose,Matrix.conjTranspose_add⟩,fun c A => by
            ext i j; simp [Matrix.conjTranspose_apply,Matrix.smul_apply]⟩).toContinuousLinearMap
        ).contDiff).contDiffAt.comp X h).contDiffWithinAt
  have hHBound (x : E4) (hx : x ∈ W) : ‖H x‖ ≤ 1 :=
    su2_norm_le_one ⟨H x,hU x hx⟩
  have hHC : MapsTo H W C := by
    intro x hx
    have hTwo : (1 : ℝ) ≤ 2 := by norm_num
    apply Metric.mem_closedBall.2
    rw [dist_zero_right]
    exact (hHBound x hx).trans hTwo
  have hHalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hNear := Metric.tendstoUniformlyOn_iff.mp hF.1.2.1 (1 / 2 : ℝ) hHalf
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hNear
  have hfC : ∀ n, MapsTo (f (N+n)) W C := by
    intro n x hx
    have hf : ‖f (N+n) x-H x‖ < (1/2 : ℝ) := by
      rw [← dist_eq_norm]
      first
      | exact hN (N+n) (Nat.le_add_right _ _) x hx
      | rw [dist_comm]
        exact hN (N+n) (Nat.le_add_right _ _) x hx
    apply Metric.mem_closedBall.2
    rw [dist_zero_right, ← sub_add_cancel (f (N+n) x) (H x)]
    exact (norm_add_le _ _).trans (by linarith [hf.le,hHBound x hx])
  obtain ⟨hKeep,hWeak⟩ :=
    the_actual_smooth_chain_passes_to_its_identical_local_weak_second_jet
      Matrix2 Matrix2 W C S (originalMeanInverse t) (fun n => f (N+n)) H D J
      hW hBound (isCompact_closedBall _ _) hOpenS hCS hSmooth hfC hHC (approx_drop hF N)
  exact ⟨t,ht,htOne,N,(fun x hx => hCS (hHC hx)),hKeep,hWeak⟩

/-- The left and right means are the same normalized quaternionic correction
read in two actual frames, even when their existing raw relative map is not small. -/
theorem the_actual_two_sided_mean_reads_one_common_native_gauge
    (t : ℝ) (L R h : SU2) (hRel : h = L*R⁻¹)
    (hPos : 0 < (originalLeftMean t (h : Matrix2)).det.re) :
    ∃ P Q : SU2,
      (P : Matrix2) = normalizeQuaternionic (originalLeftMean t (h : Matrix2)) ∧
      (Q : Matrix2) = normalizeQuaternionic (originalRightMean t h) ∧
      P⁻¹ * L = Q⁻¹ * R := by
  have hEq : originalLeftMean t (h : Matrix2) = (h : Matrix2) * originalRightMean t h := by
    unfold originalLeftMean originalRightMean
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one]
    have hInv : (h : Matrix2) * (↑(h⁻¹ : SU2) : Matrix2) = 1 := by
      change ((h*h⁻¹ : SU2) : Matrix2) = 1
      simp
    rw [hInv]
  have hRight : 0 < (originalRightMean t h).det.re := by
    have hDet : (h : Matrix2).det = 1 := h.property.2
    rw [hEq,Matrix.det_mul,hDet,one_mul] at hPos
    exact hPos
  have hQuat : originalRightMean t h ∈ quaternionicCoefficients :=
    quaternionicCoefficients.add_mem
      (quaternionicCoefficients.smul_mem _ (quaternionic_coefficients_su2 h⁻¹))
      (quaternionicCoefficients.smul_mem _ (quaternionic_coefficients_su2 1))
  let Q : SU2 :=
    ⟨normalizeQuaternionic (originalRightMean t h),normalizedQuaternionic_is_unit _ hQuat hRight⟩
  refine ⟨h*Q,Q,?_,rfl,?_⟩
  · change (h : Matrix2) * normalizeQuaternionic (originalRightMean t h) =
      normalizeQuaternionic (originalLeftMean t (h : Matrix2))
    rw [hEq]
    symm
    simpa only [show ((1 : SU2) : Matrix2) = 1 from rfl,mul_one] using
      normalizeQuaternionic_twosided h (1 : SU2) (originalRightMean t h)
  · rw [hRel]
    group

#print axioms the_actual_native_relative_mean_builds_its_compact_tail
#print axioms the_actual_two_sided_mean_reads_one_common_native_gauge

end KnotHolonomy.ProofExecution20261113.PrepD190ActualOverlapMeanCompactTail

end CP007CompactMean

section CP007PublicPair

/- The two gauges below are not reselected after the strengthened D196 call. -/

open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.ActualReceiver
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
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (WeakSecondJet chainFirst chainSecond derivativeRow)
open PrepFixedD190BufferedAnnulusHasItsNativeWeakFrame
  (the_actual_buffered_overlap_has_its_same_c1_row the_actual_weak_average_has_its_same_compact_approximants)
open PrepD190ActualOverlapMeanCompactTail
  (originalMeanInverse originalLeftMean the_actual_native_relative_mean_builds_its_compact_tail
    the_actual_two_sided_mean_reads_one_common_native_gauge)
open private su2_inv_eq_star from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private isClosed_SU2 mem_closed_on_open_of_ae from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

/-- Independently sealed original CP007 statement. The stock fixture uses this exact literal. -/
def ExpectedOriginalFixedD190NativePairCP007 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec CH₁ : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧ 0 < CH₁ ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U Cpt : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → E4) (s : ℕ → ℝ) (radius : E4 → ℝ) (centers : Finset E4),
      let D := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let base := fun n (x : E4) => Y n + s n • x
      let baseEnergy := fun n x => (s n)^4 * e (ι n) (base n x)
      let l := fun n c => s n * radius c
      let ψ := fun n c (x : E4) => base n c + l n c • x
      let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      IsCompact Cpt → (centers : Set E4) ⊆ Cpt →
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) →
      (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) →
      (∀ᶠ n in atTop, ∀ c ∈ centers,
        observed (ι n) (Metric.closedBall (base n c) (l n c)) < ENNReal.ofReal α) →
    ∃ (N : ℕ) (τ : ℕ → ℕ),
      let tail := fun n : ℕ => n + N
      StrictMono tail ∧ StrictMono τ ∧
      (StrictMono ι → StrictMono (ι ∘ tail ∘ τ)) ∧
      ∀ (c d : ↥(centers : Set E4)), c ≠ d → ∀ (n : ℕ),
        let Ubox := Metric.ball (0 : E4) (1/8)
        let T := fun x : E4 => (radius d.val)⁻¹ • (c.val + radius c.val • x - d.val)
        let Ovl := Ubox ∩ T ⁻¹' Ubox
        ∀ K K' W W' : Set E4,
          IsCompact K → K ⊆ Ovl → IsOpen W → W ⊆ K →
          IsCompact K' → K' ⊆ W → IsOpen W' → W' ⊆ K' → Bornology.IsBounded W' →
          W'.Nonempty →
          base (tail (τ n)) c.val ≠ base (tail (τ n)) d.val ∧
          (∀ x, ψ (tail (τ n)) d.val (T x) = ψ (tail (τ n)) c.val x) ∧
          ∃ (UL UR : E4 → SU2) (F_L F_R : E4 → Fin 4 → Fin 4 → V)
            (aL aR : Fin 4 → X) (a4L a4R : Fin 4 → Lp V 4 μ) (dL dR : E4 → ℝ)
            (H : E4 → Matrix2) (D_H : Fin 4 → E4 → Matrix2)
            (J_H : Fin 4 → Fin 4 → E4 → Matrix2) (t : ℝ),
            SamePhysicalLocalW16 basisColor aL a4L dL E 8 Q C₃ C₆ C_sec
              ((l (tail (τ n)) c.val)^2 * M) ∧
            SamePhysicalLocalW16 basisColor aR a4R dR E 8 Q C₃ C₆ C_sec
              ((l (tail (τ n)) d.val)^2 * M) ∧
            ‖(fun i => (aL i).val)‖ + ‖a4L‖ ≤
              CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, eChart (tail (τ n)) c.val x)).toReal ∧
            ‖(fun i => (aR i).val)‖ + ‖a4R‖ ≤
              CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, eChart (tail (τ n)) d.val x)).toReal ∧
            (∀ x, F_L x = curvatureRow (fun i => (aL i).val.1 x) (fun j i => (aL i).val.2 j x)) ∧
            (∀ x, F_R x = curvatureRow (fun i => (aR i).val.1 x) (fun j i => (aR i).val.2 j x)) ∧
            H =ᵐ[((volume : Measure E4).restrict W)] overlapGaugeValue UL (UR ∘ T) ∧
            ContDiffOn ℝ 1 H W ∧ 0 < t ∧ t < 1 ∧
            (∀ x ∈ W', 0 < (originalLeftMean t (H x)).det.re) ∧
            WeakSecondJet W' (originalMeanInverse t ∘ H)
              (chainFirst (originalMeanInverse t) H D_H) (chainSecond (originalMeanInverse t) H D_H J_H) ∧
            (∀ᵐ x ∂((volume : Measure E4).restrict W'), ∃ PL PR : SU2,
              (↑(PL⁻¹ : SU2) : Matrix2) = originalMeanInverse t (H x) ∧
              PL⁻¹ * UL x = PR⁻¹ * UR (T x)) ∧
            (∀ᵐ x ∂((volume : Measure E4).restrict W'), ∀ i j,
              F_L x i j = (radius c.val / radius d.val)^2 •
                actualAd (UL x * (UR (T x))⁻¹) (F_R (T x) i j)) ∧
            (∀ B : Set E4, MeasurableSet B →
              (∫ x in B, eChart (tail (τ n)) c.val x) =
                ∫ x in ψ (tail (τ n)) c.val '' B, e (ι (tail (τ n))) x)

/-- One actual pair on any compact buffered overlap of the same native D190/D196 batch.
    The positive chart and the weighted projection read the exact same retained stage. -/
theorem the_original_synchronized_pair_reads_its_actual_weak_mean_at_the_same_physical_point :

  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec CH₁ : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧ 0 < CH₁ ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U Cpt : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → E4) (s : ℕ → ℝ) (radius : E4 → ℝ) (centers : Finset E4),
      let D := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let base := fun n (x : E4) => Y n + s n • x
      let baseEnergy := fun n x => (s n)^4 * e (ι n) (base n x)
      let l := fun n c => s n * radius c
      let ψ := fun n c (x : E4) => base n c + l n c • x
      let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      IsCompact Cpt → (centers : Set E4) ⊆ Cpt →
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) →
      (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) →
      (∀ᶠ n in atTop, ∀ c ∈ centers,
        observed (ι n) (Metric.closedBall (base n c) (l n c)) < ENNReal.ofReal α) →
    ∃ (N : ℕ) (τ : ℕ → ℕ),
      let tail := fun n : ℕ => n + N
      StrictMono tail ∧ StrictMono τ ∧
      (StrictMono ι → StrictMono (ι ∘ tail ∘ τ)) ∧
      ∀ (c d : ↥(centers : Set E4)), c ≠ d → ∀ (n : ℕ),
        let Ubox := Metric.ball (0 : E4) (1/8)
        let T := fun x : E4 => (radius d.val)⁻¹ • (c.val + radius c.val • x - d.val)
        let Ovl := Ubox ∩ T ⁻¹' Ubox
        ∀ K K' W W' : Set E4,
          IsCompact K → K ⊆ Ovl → IsOpen W → W ⊆ K →
          IsCompact K' → K' ⊆ W → IsOpen W' → W' ⊆ K' → Bornology.IsBounded W' →
          W'.Nonempty →
          base (tail (τ n)) c.val ≠ base (tail (τ n)) d.val ∧
          (∀ x, ψ (tail (τ n)) d.val (T x) = ψ (tail (τ n)) c.val x) ∧
          ∃ (UL UR : E4 → SU2) (F_L F_R : E4 → Fin 4 → Fin 4 → V)
            (aL aR : Fin 4 → X) (a4L a4R : Fin 4 → Lp V 4 μ) (dL dR : E4 → ℝ)
            (H : E4 → Matrix2) (D_H : Fin 4 → E4 → Matrix2)
            (J_H : Fin 4 → Fin 4 → E4 → Matrix2) (t : ℝ),
            SamePhysicalLocalW16 basisColor aL a4L dL E 8 Q C₃ C₆ C_sec
              ((l (tail (τ n)) c.val)^2 * M) ∧
            SamePhysicalLocalW16 basisColor aR a4R dR E 8 Q C₃ C₆ C_sec
              ((l (tail (τ n)) d.val)^2 * M) ∧
            ‖(fun i => (aL i).val)‖ + ‖a4L‖ ≤
              CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, eChart (tail (τ n)) c.val x)).toReal ∧
            ‖(fun i => (aR i).val)‖ + ‖a4R‖ ≤
              CH₁ * Real.sqrt (ENNReal.ofReal (∫ x in Ball, eChart (tail (τ n)) d.val x)).toReal ∧
            (∀ x, F_L x = curvatureRow (fun i => (aL i).val.1 x) (fun j i => (aL i).val.2 j x)) ∧
            (∀ x, F_R x = curvatureRow (fun i => (aR i).val.1 x) (fun j i => (aR i).val.2 j x)) ∧
            H =ᵐ[((volume : Measure E4).restrict W)] overlapGaugeValue UL (UR ∘ T) ∧
            ContDiffOn ℝ 1 H W ∧ 0 < t ∧ t < 1 ∧
            (∀ x ∈ W', 0 < (originalLeftMean t (H x)).det.re) ∧
            WeakSecondJet W' (originalMeanInverse t ∘ H)
              (chainFirst (originalMeanInverse t) H D_H) (chainSecond (originalMeanInverse t) H D_H J_H) ∧
            (∀ᵐ x ∂((volume : Measure E4).restrict W'), ∃ PL PR : SU2,
              (↑(PL⁻¹ : SU2) : Matrix2) = originalMeanInverse t (H x) ∧
              PL⁻¹ * UL x = PR⁻¹ * UR (T x)) ∧
            (∀ᵐ x ∂((volume : Measure E4).restrict W'), ∀ i j,
              F_L x i j = (radius c.val / radius d.val)^2 •
                actualAd (UL x * (UR (T x))⁻¹) (F_R (T x) i j)) ∧
            (∀ B : Set E4, MeasurableSet B →
              (∫ x in B, eChart (tail (τ n)) c.val x) =
                ∫ x in ψ (tail (τ n)) c.val '' B, e (ι (tail (τ n))) x) := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m basisColor
  obtain ⟨X,tr,ε,δ,E,Q,C₃,C₆,C_sec,CH₁,hGraph,hClosed,hComplete,hε,hδ,hE,
    hQ,hC₃,hC₆,hCsec,hCH,hProduce⟩ :=
    KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Strong.the_actual_scaled_separator_stages_keep_their_same_strong_limits m basisColor
  refine ⟨X,tr,ε,δ,E,Q,C₃,C₆,C_sec,CH₁,hGraph,hClosed,hComplete,hε,hδ,hE,
    hQ,hC₃,hC₆,hCsec,hCH,?_⟩
  intro ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s radius centers
    Deck d₀ F₀ ξ₀ observed base baseEnergy l ψ eChart
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck
    hWeak hDeckConn he heNonneg hM hSource hα hαε hY hs hsPos
    hCompact hCenters hCover hRadius hSelectedMass
  obtain ⟨N,τ,hTail,hτ,hClock,_hCap,_hSelected,hLocal⟩ :=
    @hProduce ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s radius centers
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck
      hWeak hDeckConn he heNonneg hM hSource hα hαε hY hs hsPos
      hCompact hCenters hCover hRadius hSelectedMass
  let I := ↥(centers : Set E4)
  let tail := fun n : ℕ => n+N
  choose ord nz q G gm dens normal Γ F aGauge vg Ain a a₄
    hFixed hNonFixed hDeck hChartU hSmooth hMetric hCoefficient hMeas
    hInvMeas hΓMeas hΓNative hGram hInv hΓ hA hJ hF hGaugeJet
    hGaugeDeck hGaugeFirst hCoulomb hRead₄ hCurvature hForceLp hForceRows
    hDensity hEnergy hCentral hBorel χ hχ hχCompact hχO hPlateau
    reps L Djet hRep hLim hJet hWeakRows hDiv hASD hMemStage hMemLim
    hStrong hDensityStrong hEnergyStrong using (fun c : I => hLocal c.val c.property)
  let f := fun (c : I) n x => protectedCurvatureDensity (dens c n x) (q c n) x
    (curvatureRow (fun i => (a c n i).val.1 x) (fun j i => (a c n i).val.2 j x))
  have hGaugeSource (c : I) (n : ℕ) : ∀ᵐ x ∂μ, ∀ i,
      (vg c (τ n)).2.1 i x =
        (aGauge c (τ n) x : Matrix2) * matrixRead (l (tail (τ n)) c.val •
          A (ι (tail (τ n))) i (ψ (tail (τ n)) c.val x)) -
        matrixRead ((a c (τ n) i).val.1 x) * (aGauge c (τ n) x : Matrix2) := by
    filter_upwards [hGaugeFirst c (τ n),ae_all_iff.2 (fun i => hA c (τ n) i)]
      with x hx hA'
    intro i
    rw [hx i,hA' i]
  let Fg (i : I) (n : ℕ) (x : E4) := curvatureRow
    (fun k => (a i (τ n) k).val.1 x) (fun j k => (a i (τ n) k).val.2 j x)
  have hGaugeCurvSource (c : I) (n : ℕ) : ∀ᵐ x ∂μ, ∀ i j,
      Fg c n x i j = actualAd (aGauge c (τ n) x)
        ((l (tail (τ n)) c.val)^2 • F₀ (ι (tail (τ n))) (ψ (tail (τ n)) c.val x) i j) := by
    have hRaw : ∀ᵐ x ∂μ, ∀ i j, F c (τ n) i j x =
        (l (tail (τ n)) c.val)^2 • F₀ (ι (tail (τ n))) (ψ (tail (τ n)) c.val x) i j :=
      ae_all_iff.2 (fun i => ae_all_iff.2 (hF c (τ n) i))
    filter_upwards [hCurvature c (τ n), hRaw] with x hGauge hScale
    intro i j
    exact (hGauge i j).trans (congrArg (actualAd (aGauge c (τ n) x)) (hScale i j))
  have hD197 :=
    OriginalSynchronizedSeparatorGaugesKeepTheirMeasuredOverlaps.the_same_synchronized_separator_gauges_keep_their_measured_overlaps
      centers radius Y s ι tail τ A J e m basisColor X δ E Q C₃ C₆ C_sec M
      (fun c => (hRadius c.val c.property).1) hsPos hTail hτ hδ.le hQ hC₃.le hC₆.le
      dens aGauge vg a a₄ f reps L
      (fun c n => ⟨(hCoulomb c (τ n)).1,(hCoulomb c (τ n)).2.2.2.1⟩)
      (fun c n => ⟨(hGaugeJet c (τ n)).1,(hGaugeJet c (τ n)).2.2⟩)
      hGaugeSource hRep hLim hGaugeCurvSource
      (fun c n => hDensity c (τ n)) (fun c n => (hEnergy c (τ n)).1)
  obtain ⟨_hClock,hPoint,hGeom,_hId,_hTriple,hGaugeCurv,_hDensity,_hMass,Mrel,hMr,hRel⟩ := hD197
  refine ⟨N,τ,hTail,hτ,hClock,?_⟩
  intro c d hcd n Ubox T Ovl K K' W W' hK hKO hW hWK hK' hK'W hW' hW'K' hW'bound _hWitness
  let H0 := overlapGaugeValue (aGauge c (τ n)) (aGauge d (τ n) ∘ T)
  let Bc (i : Fin 4) (x : E4) := (a c (τ n) i).val.1 x
  let Bd (i : Fin 4) (x : E4) := (radius c.val/radius d.val) • (a d (τ n) i).val.1 (T x)
  let Jc (j i : Fin 4) (x : E4) := (a c (τ n) i).val.2 j x
  let Jd (j i : Fin 4) (x : E4) := (radius c.val/radius d.val)^2 • (a d (τ n) i).val.2 j (T x)
  let P0 := overlapRelativeRow H0 Bc Bd
  let Q0 := overlapRelativeSecondRow H0 Bc Bd Jc Jd
  have hOvlBall : Ovl ⊆ Ball :=
    Set.inter_subset_left.trans (Metric.ball_subset_ball (by norm_num))
  obtain ⟨H,P,hHeq,_hPeq,hPjet,_hFirst,_hRows,hC1,hPcont⟩ :=
    the_actual_buffered_overlap_has_its_same_c1_row Ovl K W H0 P0 Q0 Mrel
      (hGeom c d).1 hOvlBall hK hKO hW hWK hMr
      (hRel n c d).1 (hRel n c d).2.1 (hRel n c d).2.2.1 (hRel n c d).2.2.2
  have hHsu : ∀ x ∈ W, H x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    mem_closed_on_open_of_ae hW hC1.continuousOn isClosed_SU2 <| hHeq.mono fun x hx => by
      rw [hx]
      exact (aGauge c (τ n) x * (aGauge d (τ n) (T x))⁻¹).property
  obtain ⟨smooth,hsmooth⟩ := the_actual_weak_average_has_its_same_compact_approximants
    W K' W' H P Q0 hW (hWK.trans (hKO.trans hOvlBall)) hK' hK'W hW' hW'K'
      hC1.continuousOn hPcont hPjet
  have hW'W : W' ⊆ W := hW'K'.trans hK'W
  obtain ⟨t,ht,ht1,_Nt,hPositive,_hSm,hWeak⟩ :=
    the_actual_native_relative_mean_builds_its_compact_tail
      W' H P Q0 smooth hW' hW'bound (fun x hx => hHsu x (hW'W hx)) hsmooth
  have hDistinct : base (tail (τ n)) c.val ≠ base (tail (τ n)) d.val := by
    intro hEqual
    apply hcd
    apply Subtype.ext
    change Y (tail (τ n)) + s (tail (τ n)) • c.val =
      Y (tail (τ n)) + s (tail (τ n)) • d.val at hEqual
    have hScaleEq := congrArg (fun z : E4 => (s (tail (τ n)))⁻¹ • z) (add_left_cancel hEqual)
    simpa only [inv_smul_smul₀ (hsPos (tail (τ n))).ne'] using hScaleEq
  refine ⟨hDistinct,(fun x => (hPoint n c d x).1),aGauge c (τ n),aGauge d (τ n),Fg c n,Fg d n,
    a c (τ n),a d (τ n),a₄ c (τ n),a₄ d (τ n),dens c (τ n),dens d (τ n),
    H,P,Q0,t,(hCoulomb c (τ n)).2.2.2.2.1,(hCoulomb d (τ n)).2.2.2.2.1,
    (hCoulomb c (τ n)).2.2.2.2.2,(hCoulomb d (τ n)).2.2.2.2.2,
    (fun _ => rfl),(fun _ => rfl),hHeq,hC1,ht,ht1,hPositive,hWeak,?_,?_,hBorel c (τ n)⟩
  · filter_upwards [ae_mono (Measure.restrict_mono hW'W le_rfl) hHeq,
      ae_restrict_mem hW'.measurableSet] with x hHx hx
    let hNative := aGauge c (τ n) x * (aGauge d (τ n) (T x))⁻¹
    have hNativeRead : H x = (hNative : Matrix2) := hHx
    obtain ⟨PL,PR,hL,_hR,hShare⟩ := the_actual_two_sided_mean_reads_one_common_native_gauge
      t (aGauge c (τ n) x) (aGauge d (τ n) (T x)) hNative rfl
      (by rw [← hNativeRead]; exact hPositive x hx)
    refine ⟨PL,PR,?_,hShare⟩
    rw [su2_inv_eq_star,hL,← hNativeRead]
    rfl
  · exact ae_mono (Measure.restrict_mono (hW'W.trans (hWK.trans hKO)) le_rfl) (hGaugeCurv n c d)

open Lean in
run_cmd do
  let env ← getEnv
  let name := ``the_original_synchronized_pair_reads_its_actual_weak_mean_at_the_same_physical_point
  let some (.thmInfo info) := env.find? name | throwError "CP007 actual proof missing {name}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Strong.the_actual_scaled_separator_stages_keep_their_same_strong_limits, 2),
     (``OriginalSynchronizedSeparatorGaugesKeepTheirMeasuredOverlaps.the_same_synchronized_separator_gauges_keep_their_measured_overlaps, 44),
     (``the_actual_buffered_overlap_has_its_same_c1_row, 18),
      (``the_actual_weak_average_has_its_same_compact_approximants, 15),
     (``the_actual_native_relative_mean_builds_its_compact_tail, 9),
     (``the_actual_two_sided_mean_reads_one_common_native_gauge, 6)]
  for (head, minArgs) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minArgs) |
      throwError "CP007 actual edge missing {name} {head} {minArgs}"
    logInfo m!"CP007_PHYSICAL_EDGE {name} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms name
  unless axs.all (fun x => [`propext,`Classical.choice,`Quot.sound].contains x) do
    throwError "CP007 unexpected axioms {name} {axs}"
  logInfo m!"CP007_NATIVE_STD3 {name} {axs}"

#print axioms the_original_synchronized_pair_reads_its_actual_weak_mean_at_the_same_physical_point
end KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.ActualReceiver

end CP007PublicPair

open Lean in
run_cmd do
  let env ← getEnv
  let roots : List (Name × List (Name × Nat)) := [
    (``KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Zero.the_same_actual_affine_stage_at_zero_core_keeps_scaled_w16,
      [(``KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombKeepsItsCommonEnergyAndW16.the_same_actual_original_deck_coulomb_keeps_its_common_energy_and_w16, 6),
       (``KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.the_same_actual_affine_connection_enters_its_trace_graph_and_curvature, 15),
       (``KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.the_same_actual_affine_connection_keeps_its_integer_deck_rows, 13),
       (``KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy.the_actual_quartic_rescaling_keeps_its_metric_curvature_density, 8),
       (``KnotHolonomy.ProofExecution20261113.OriginalAffineStageReadsItsActualPhysicalForcing.the_same_actual_affine_stage_reads_its_positive_projected_forcing, 18)]),
    (``KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Moving.the_same_actual_physical_windows_keep_their_true_shift_and_scaled_w16,
      [(``KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Zero.the_same_actual_affine_stage_at_zero_core_keeps_scaled_w16, 2),
       (``KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions, 3),
       (``KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualPhysicalStageMargins.the_same_actual_moving_rescaling_has_its_physical_stage_margins, 23)]),
    (``KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Synchronized.the_same_separator_good_cover_keeps_the_scaled_stage_budgets,
      [(``KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Moving.the_same_actual_physical_windows_keep_their_true_shift_and_scaled_w16, 2),
       (``KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall.the_actual_affine_quartic_mass_uses_its_own_image, 5),
       (``KnotHolonomy.ProofExecution20261113.OriginalMovingConcentrationUsesItsActualDeckOrbit.the_actual_order_one_deck_and_lift_are_trivial, 2)]),
    (``KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Strong.the_actual_scaled_separator_stages_keep_their_same_strong_limits,
      [(``KnotHolonomy.ProofExecution20261113.PrepD190ZeroCoreSynchronizedGaugesKeepTheirActualScaledBudget.Synchronized.the_same_separator_good_cover_keeps_the_scaled_stage_budgets, 2),
       (``KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombStagesYieldTheirNativeLimit.the_same_actual_good_coulomb_stages_yield_their_native_limit, 69)]),
    (``KnotHolonomy.ProofExecution20261113.PrepFixedD190BufferedAnnulusHasItsNativeWeakFrame.the_actual_buffered_overlap_has_its_same_c1_row,
      [(``KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit.the_same_actual_matrix_overlap_jets_have_one_uniform_subsequence, 16),
       (``KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit.the_actual_window_matrix_representatives_restrict_to_the_same_values, 7),
       (``KnotHolonomy.ProofExecution20261113.OriginalExhaustedStageTransitionsKeepTheirActualPhysicalFirstJets.the_actual_continuous_stage_representatives_keep_their_same_overlap_weak_jet, 9),
       (``KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows.the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet, 9)]),
    (``KnotHolonomy.ProofExecution20261113.PrepFixedD190BufferedAnnulusHasItsNativeWeakFrame.the_actual_weak_average_has_its_same_compact_approximants,
      [(``KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation.the_actual_local_weak_six_jets_have_their_same_compact_window_approximation, 21)]),
    (``KnotHolonomy.ProofExecution20261113.PrepD190ActualOverlapMeanCompactTail.the_actual_native_relative_mean_builds_its_compact_tail,
      [(``KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.the_actual_smooth_chain_passes_to_its_identical_local_weak_second_jet, 25)])
  ]
  for (name, edges) in roots do
    let some (.thmInfo info) := env.find? name | throwError "CP007 stage proof absent {name}"
    for (head, minArgs) in edges do
      let some app := info.value.find? (fun x => x.getAppFn.isConstOf head && x.getAppNumArgs' ≥ minArgs) |
        throwError "CP007 native stage edge missing {name} {head} {minArgs}"
      logInfo m!"CP007_NATIVE_STAGE_EDGE {name} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms name
    unless axs.all (fun x => [`propext, `Classical.choice, `Quot.sound].contains x) do
      throwError "CP007 unexpected stage axioms {name} {axs}"
    logInfo m!"CP007_NATIVE_STAGE_STD3 {name} {axs}"

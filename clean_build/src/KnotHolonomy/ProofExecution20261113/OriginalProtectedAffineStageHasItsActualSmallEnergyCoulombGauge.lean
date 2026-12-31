import KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalAffineStageReadsItsActualPhysicalForcing
import KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombKeepsItsCommonEnergyAndW16

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineStageHasItsActualSmallEnergyCoulombGauge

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

def ExpectedActualProtectedAffineStageHasItsSameCoulombGauge : Prop :=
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
        0 < r → r ≤ 1 → 0 < α → 0 ≤ M →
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
          SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec M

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
set_option maxRecDepth 4096

theorem the_same_actual_protected_affine_stage_has_its_coulomb_gauge :
    ExpectedActualProtectedAffineStageHasItsSameCoulombGauge := by
  intro m basisColor
  obtain ⟨X, tr, η, ηNear, δ, δW, ε, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
      hη, hηNear, hδ, hδW, hε, hC, hE, hQ, hC₃, hC₆, hC_sec, hCoulomb⟩ :=
    the_same_actual_original_deck_coulomb_keeps_its_common_energy_and_w16
      m basisColor (1 / 2) 1 (by norm_num) (by norm_num)
  refine ⟨X, tr, η, ηNear, δ, δW, ε, C, E, Q, C₃, C₆, C_sec,
    hGraph, hClosed, hComplete, hη, hηNear, hδ, hδW, hε, hC, hE, hQ, hC₃, hC₆, hC_sec, ?_⟩
  intro ν ell hν K O P x₀ y r α M d g₀ g G normal A₀ J₀ e ξ₀ ψ centered d₀ F₀ eStage ξ
    hCompact hOpen hOK hBall hPB hr hrOne _hα hM hSmooth hPos hPhysical hD₀ hMetricBounds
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
    hForcing, hBothForcing, hGaugedDensity, hGaugedPlateau, hW16⟩

end KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineStageHasItsActualSmallEnergyCoulombGauge

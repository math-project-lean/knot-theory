import KnotHolonomy.ProofExecution20261113.OriginalSmallPhysicalDeckChartsHaveTheirActualCoulombStages
import KnotHolonomy.ProofExecution20261113.OriginalProtectedCoulombStagesKeepTheirSampledNonflatLimit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallPhysicalDeckChartsYieldTheirNativeNonflatLimit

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

def ExpectedActualSmallPhysicalDeckChartsYieldTheirSameNativeNonflatLimit : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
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
    ∀ (y : ℕ → E4) (r : ℕ → ℝ) (β : ℝ),
      let ψ := fun n (x : E4) => y n + r n • x
      let eLoc := fun n x => (r n)^4 * e n (ψ n x)
      let ξ := fun n x p => (r n)^2 • ξ₀ n (ψ n x) p
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      Tendsto y atTop (𝓝 x₀) → Tendsto r atTop (𝓝 0) → (∀ n, 0 < r n) →
      (∀ n (k : ℤ), integerDeck ν k (y n - x₀) = y n - x₀) →
      0 < β →
      (∀ᶠ n in atTop, β ≤ (∫ x in P, eLoc n x) ∧ (∫ x in Ball, eLoc n x) < ε^2) →
    ∃ (s : ℕ → ℕ) (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
      (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (t : ℕ → ℕ) (aLim : Fin 4 → E4 → V) (jLim : Fin 4 → Fin 4 → E4 → V),
      let OLoc := Metric.ball (0 : E4) (3 / 16)
      let μK : Measure E4 := volume.restrict K
      let μP : Measure E4 := volume.restrict P
      let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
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
        SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
      (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
      (∀ n p, MemLp (fun x => ξ (s n) x p) ⊤ (physicalVolume Ball (d n)) ∧
        eLpNorm (fun x => ξ (s n) x p) ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((r (s n))^2 * M)) ∧
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        ‖ξ (s n) x p‖ ≤ (r (s n))^2 * M ∧
        positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ (s n) x p) ∧
      (∀ n, Integrable (eLoc (s n)) (volume : Measure E4) ∧ β ≤ (∫ x in P, eLoc (s n) x)) ∧
      (∀ n, f n =ᵐ[μ] eLoc (s n)) ∧
      StrictMono t ∧
      OriginalNativeAffineWeakRows K OLoc aLim jLim ∧
      (∀ᵐ x ∂((volume : Measure E4).restrict OLoc), (∑ i : Fin 4, jLim i i x) = 0) ∧
      (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
        nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
      (∀ n i j, MemLp (fun x => Fg (t n) x i j) 2 μP) ∧
      (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
      (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (t n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ x, ‖f (t n) x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
      (∀ n, β ≤ (∫ x in P, f (t n) x)) ∧
      β ≤ (∫ x in P, coordinateTwoSquare (FLim x)) ∧
      ¬ (∀ᵐ x ∂μP, ∀ i j, FLim x i j = 0)

set_option Elab.async false
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

open OriginalSmallPhysicalDeckChartsHaveTheirActualCoulombStages
  (the_same_actual_small_physical_deck_charts_have_their_coulomb_stages)
open OriginalProtectedCoulombStagesKeepTheirSampledNonflatLimit
  (the_same_actual_protected_coulomb_stages_keep_their_sampled_nonflat_limit)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open private inner_cutoff from
  KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall

theorem the_same_actual_small_physical_deck_charts_yield_their_native_nonflat_limit :
    ExpectedActualSmallPhysicalDeckChartsYieldTheirSameNativeNonflatLimit := by
  classical
  intro m basisColor
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hStages⟩ :=
    the_same_actual_small_physical_deck_charts_have_their_coulomb_stages m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M centered d₀ F₀ ξ₀ hK₀ hO hU hUO hOK hx₀ hgAt
    hgMeas hgSmooth hgPositive hgDeck hWeak hDeckA he hM hSource
    y r β ψ eLoc ξ K P hy hr hrPos hFixed hβ hMassStage
  obtain ⟨s, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄, hs, hWindow, hIntertwining,
    hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual, hGram, hInv, hΓ, hAin, hJin, hF,
    hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb, hRead₄, hCovariance, hForcing, hForcingRead,
    hEnergy, hDensity⟩ :=
    hStages ν ell K₀ O U x₀ g₀ A J e M hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth
      hgPositive hgDeck hWeak hDeckA he hM hSource y r β hy hr hrPos hFixed hβ hMassStage
  let OLoc := Metric.ball (0 : E4) (3 / 16)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hP : IsCompact P := isCompact_closedBall _ _
  have hOKLoc : OLoc ⊆ K := Metric.ball_subset_closedBall
  have hKInner : K ⊆ innerBall := Metric.closedBall_subset_ball (by norm_num)
  have hKClosed : K ⊆ ClosedBall := Metric.closedBall_subset_closedBall (by norm_num)
  have hPOLoc : P ⊆ OLoc := Metric.closedBall_subset_ball (by norm_num)
  have hGmBounds (n : ℕ) (x : E4) (hx : x ∈ K) :
      gm n x = q n x ∧ 0 ≤ d n x ∧ d n x ≤ 2 := by
    obtain ⟨_, _, hSame, hLower, hUpper⟩ := hMetric n x (hKClosed hx)
    exact ⟨hSame.symm, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hLower, hUpper⟩
  obtain ⟨χ, hχ, hχCompact, hχSupport, hχOnP⟩ := inner_cutoff
  obtain ⟨t, _, l, D, ht, _, _, _, hWeakLimit, hCoulombLimit, hASD, hFMem, hFLimMem, hFStrong,
    hDensityStrong, hMass, hLimitMass, hNonflat⟩ :=
    the_same_actual_protected_coulomb_stages_keep_their_sampled_nonflat_limit
      K OLoc P hK Metric.isOpen_ball hOKLoc hKInner hP hPOLoc
      (fun _ => 0) 0 (1 / 8) β hβ tendsto_const_nhds (fun _ => subset_rfl) subset_rfl
      m basisColor X tr a a₄ aGauge (fun n i j x => F n i j x) (fun n => ξ (s n))
      q G gm d normal (r ∘ s) Γ (eLoc ∘ s) E 8 Q C₃ C₆ C_sec δ M
      hGraph hRead₄ hE.le (by norm_num) hQ hC₃.le hC₆.le hCsec.le hδ.le hM
      (fun n => (hCoulomb n).1) (fun n => (hCoulomb n).2.2.2)
      hgm hInvMeas hΓMeas hGmBounds hΓActual hGram hInv hΓ (hr.comp hs.tendsto_atTop) hSmooth
      (fun n x hx => (hMetric n x hx).1) hRows (fun n => (hGauge n).2.1)
      (fun n => (hCoulomb n).2.2.1) (fun n p => (hForcing n p).1)
      hForcingRead hCovariance hDensity (fun n => (hEnergy n).2)
      χ hχ hχCompact hχSupport hχOnP
  let uLim : Fin m → Fin 4 → E4 → ℝ := fun c i x =>
    @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K))
      (fun hx => l c i ⟨x, hx⟩) (fun _ => 0)
  let aLim : Fin 4 → E4 → V := fun i x =>
    recoverNativeColorValue basisColor (fun c => uLim c i) x
  let jLim : Fin 4 → Fin 4 → E4 → V := fun j i x =>
    recoverNativeColorValue basisColor (fun c x => D c j i x) x
  exact ⟨s, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄, t, aLim, jLim,
    hs, hWindow, hIntertwining, hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual,
    hGram, hInv, hΓ, hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb, hRead₄,
    hCovariance, hForcing, hForcingRead, hEnergy, hDensity, ht, hWeakLimit, hCoulombLimit, hASD,
    hFMem, hFLimMem, hFStrong, hDensityStrong, hMass, hLimitMass, hNonflat⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallPhysicalDeckChartsYieldTheirNativeNonflatLimit

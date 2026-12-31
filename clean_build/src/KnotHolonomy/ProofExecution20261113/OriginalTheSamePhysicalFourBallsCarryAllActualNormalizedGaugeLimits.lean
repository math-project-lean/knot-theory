import KnotHolonomy.ProofExecution20261113.OriginalEverySufficientlySmallFixedDeckBallHasItsSameHolderSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalAllSmallNormalizedFourBallsReadEveryPhysicalSubregionAtTheSameScale

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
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

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalEverySufficientlySmallFixedDeckBallHasItsSameHolderSubsequence
open OriginalAllSmallNormalizedFourBallsReadEveryPhysicalSubregionAtTheSameScale

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalFourBallsCarryAllActualNormalizedGaugeLimits

theorem the_same_oriented_normalization_gives_all_original_curvature_integrals_and_fixed_ball_holder_limits :
  (
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (δ C E Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < δ ∧ 0 < C ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (c : E4) (K O U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4),
    let raw := fun j => nativeObservedEnergyDensity g (A j) (J j)
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let x₀ := L.symm c
    let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
    let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A j a (L x)
    let J₀ := fun (j : ℕ) (i l : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b l) • J j a b (L x)
    let F₀ := fun j x => curvatureRow (fun i => A₀ j i x) (fun i l => J₀ j i l x)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K → c ∈ U →
    (∀ x ∈ K, (g x).PosDef) →
    (∀ j, OriginalNativeAffineWeakRows K O (A j) (J j)) →
    (∀ j i, MemLp (A j i) 4 ((volume : Measure E4).restrict K)) →
    P.det = LinearMap.det L.toLinearEquiv.toLinearMap →
    (∀ i l, ContinuousOn (fun x => g₀ x i l) (L ⁻¹' K)) →
    (∀ x ∈ L ⁻¹' K, (g₀ x).PosDef) →
    (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ Metric.closedBall c a ⊆ U ∧
      ∀ (j : ℕ) (W : Set E4), MeasurableSet W → W ⊆ Metric.closedBall c a →
        (∫ x in W, raw j x) < ε) →
    g₀ x₀ = 1 → Measurable g₀ →
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g₀ x i j) (L ⁻¹' U)) →
    ∀ (ν ell : ℕ) [NeZero ν],
      let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
      ((∀ (k : ℤ) x, x ∈ L ⁻¹' U → centered k x ∈ L ⁻¹' U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A₀ j i =ᵐ[((volume : Measure E4).restrict (L ⁻¹' U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A₀ j l (centered k x)))) →
    ∀ (M : ℝ),
      0 ≤ M → (∀ j p, MemLp (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
        ⊤ (physicalVolume (L ⁻¹' U) d₀) ∧
        eLpNorm (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
          ⊤ (physicalVolume (L ⁻¹' U) d₀) ≤ ENNReal.ofReal M) →
      let ξ₀ := fun j x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x))
      ∃ e : ℕ → E4 → ℝ,
      (∀ j, Integrable (e j) (volume : Measure E4) ∧
        e j =ᵐ[(volume : Measure E4).restrict (L ⁻¹' U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ j x)) ∧
      ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0 < r n) →
      ∀ᶠ n in atTop,
        let t := r n
        let ψ := fun x : E4 => x₀ + t • x
        (∀ j (Q : Set E4), MeasurableSet Q → Q ⊆ ClosedBall →
          (∫ x in Q, t^4 * e j (ψ x)) = ∫ y in (L ∘ ψ) '' Q, raw j y) ∧
        0 < t ∧ t ≤ 1 ∧ ψ '' ClosedBall ⊆ L ⁻¹' U ∧
        ∃ (g G : MetricField) (d : E4 → ℝ) (normal : Sphere → Fin 4 → ℝ),
          (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
          (∀ x ∈ ClosedBall, (g x).PosDef ∧ g x = g₀ (ψ x) ∧ (1 / 2 : ℝ) ≤ d x ∧ d x ≤ 2) ∧
          physicalCoefficientRows g d G normal ∧
          (∀ k x, ψ (integerDeck ν k x) = centered k (ψ x)) ∧
          (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) ∧
          ∃ (Axs : ℕ → Fin 4 → X) (Fs : ℕ → Curvature 2) (vs : ℕ → GaugeSecondJet)
            (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X) (as₄ : ℕ → Fin 4 → Lp V 4 μ),
          (∀ j : ℕ,
            let Ain := Axs j
            let F := Fs j
            let v := vs j
            let U := Us j
            let a := as_ j
            let a₄ := as₄ j
            let eStage := fun x : E4 => t ^ 4 * e j (ψ x)
            let ξ := fun (x : E4) (p : Fin 6) => t ^ 2 • ξ₀ j (ψ x) p
          (∀ i, (fun x : E4 => (Ain i).val.1 x) =ᵐ[μ] fun x => t • A₀ j i (ψ x)) ∧
          (∀ k i, (fun x : E4 => (Ain i).val.2 k x) =ᵐ[μ] fun x => t ^ 2 • J₀ j k i (ψ x)) ∧
          (∀ i l, (fun x : E4 => F i l x) =ᵐ[μ] fun x => t ^ 2 • F₀ j (ψ x) i l) ∧
          actualWeakBallCurvatureEnergy g d F = ENNReal.ofReal (∫ x in Ball, eStage x) ∧
          weakMatrixSecond v ∧ Measurable U ∧
          ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
          (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
            fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
          (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
            (U x : Matrix2) * matrixRead ((Ain i).val.1 x) -
              matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
          traceNormal tr normal a =ᵐ[σ] (0 : Sphere → V) ∧
          metricDelta d G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
          (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
          ‖a₄‖ < δ ∧
          ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (actualWeakBallCurvatureEnergy g d F).toReal ∧
          (∀ᵐ x ∂μ, ∀ i j,
            curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j =
              actualAd (U x) (F i j x)) ∧
          (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball d) ∧
            eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (t ^ 2 * M)) ∧
          (∀ᵐ x ∂physicalVolume Ball d, ∀ p,
            ‖ξ x p‖ ≤ t ^ 2 * M ∧
              positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) ∧
          (fun x => protectedCurvatureDensity (d x) g x
            (curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x))) =ᵐ[μ] eStage ∧
          SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec M) ∧
          ∀ K : Set E4, IsCompact K → K ⊆ innerBall →
          ∃ H : ℝ, 0 ≤ H ∧
      ∃ (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ) (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ))
          (W : ℕ → Fin 4 → (BoundedContinuousFunction K V)) (A : Fin 4 → (BoundedContinuousFunction K V)),
        SameHolderTransfer (H) (fun n => fieldColor basisColor (as_ n)) w s l ∧
        (∀ n i x, W n i x = ∑ c : Fin m, w n c i x • basisColor c) ∧
        (∀ i x, A i x = ∑ c : Fin m, l c i x • basisColor c) ∧
        (∀ n i, ∀ᵐ x ∂physicalVolume K d, ∀ hx : x ∈ K, W n i ⟨x,hx⟩ = (as_ n i).val.1 x) ∧
        ∀ i, Tendsto (fun n => W (s n) i) atTop (nhds (A i))
  ) := by
  intro m basisColor
  obtain ⟨X, tr, ε, δ, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hC, hE, hQ, hC₃, hC₆, hCsec, hfixed⟩ :=
    all_the_actual_fixed_ball_gauges_keep_the_original_weak_equations_and_one_common_holder_subsequence
      m basisColor
  refine ⟨X, tr, δ, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hδ, hC, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro c K O U g A J L raw P x₀ g₀ A₀ J₀ F₀ d₀ hK hO hU hUO hOK hc hg hw hA hdet
    hg₀ hp₀ hsmall hcenter hmeas hsmooth ν ell hν centered hdeck M hM hsource ξ₀
  obtain ⟨hw₀, _, e, he, hall⟩ :=
    the_actual_quartic_mass_at_one_common_scale_reads_every_original_subregion_of_every_member
      c K O U g A J L hK hO hU hUO hOK hc hg hw hA hdet hg₀ hp₀ hsmall
  have hx₀ : x₀ ∈ L ⁻¹' U := by
    change L (L.symm c) ∈ U
    rwa [L.apply_symm_apply]
  have hpU : ∀ x ∈ L ⁻¹' U, (g₀ x).PosDef :=
    fun x hx => hp₀ x (hOK (hUO hx))
  refine ⟨e, he, ?_⟩
  intro r hr hrpos
  have hmass := hall r hr hrpos (ε ^ 2) (pow_pos hε 2)
  have henergy : ∀ᶠ n in atTop, ∀ j,
      (∫ x in Ball, (r n)^4 * e j (x₀ + r n • x)) < ε^2 :=
    hmass.mono fun _ hn j => (hn.2 j).1
  have hready := hfixed ν ell (L ⁻¹' K) (L ⁻¹' O) (L ⁻¹' U) x₀ g₀ A₀ J₀ e M
    (L.toHomeomorph.isCompact_preimage.mpr hK) (hO.preimage L.continuous)
    (hU.preimage L.continuous) (Set.preimage_mono hUO) (Set.preimage_mono hOK)
    hx₀ hcenter hmeas hsmooth hpU hdeck.1 hw₀ hdeck.2 he hM hsource r hr hrpos henergy
  refine (hmass.and hready).mono ?_
  intro n hn t ψ
  exact ⟨fun j => (hn.1.2 j).2, hn.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalFourBallsCarryAllActualNormalizedGaugeLimits

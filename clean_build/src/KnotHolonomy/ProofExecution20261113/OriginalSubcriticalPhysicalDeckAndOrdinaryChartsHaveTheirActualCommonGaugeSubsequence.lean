import KnotHolonomy.ProofExecution20261113.OriginalArbitraryLinearChartsRetainTheirActualProjectedBoundsAndOrdinaryDeck
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalFourBallsCarryAllActualNormalizedGaugeLimits
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalChartsKeepTheSameDeckMetricAndAllConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalMetricChoosesItsActualOrientedSmoothNormalizedChart
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalPairEstimatesGiveUniformSubcriticalNeighborhoods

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
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

open OriginalArbitraryLinearChartsRetainTheirActualProjectedBoundsAndOrdinaryDeck
open OriginalTheSamePhysicalFourBallsCarryAllActualNormalizedGaugeLimits
open OriginalNormalizedPhysicalChartsKeepTheSameDeckMetricAndAllConnectionRows
open OriginalMetricChoosesItsActualOrientedSmoothNormalizedChart
open OriginalPhysicalPairEstimatesGiveUniformSubcriticalNeighborhoods

namespace KnotHolonomy.ProofExecution20261113.OriginalSubcriticalPhysicalDeckAndOrdinaryChartsHaveTheirActualCommonGaugeSubsequence

private theorem choose_normalized_chart_and_bound :
    ∀ (ν ell : ℕ) [NeZero ν] (sgn₀ : ℝ)
    (c : E4) (K O U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V),
    let hctr := fun (k : ℤ) (x : E4) => c + integerDeck ν k (x - c)
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K → c ∈ U →
    (sgn₀ = 1 ∨ sgn₀ = -1) → Measurable g →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K) →
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ K, (g x).PosDef) →
    (∀ j, OriginalNativeAffineWeakRows K O (A j) (J j)) →
    (∀ j i, MemLp (A j i) 4 ((volume : Measure E4).restrict K)) →
    ((ν = 1 ∧ ell = 0) ∨ ((∀ (k : ℤ) x, x ∈ U → hctr k x ∈ U → ∀ i j : Fin 4,
        g (hctr k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A j i =ᵐ[((volume : Measure E4).restrict (U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A j l (hctr k x))))) →
    (∀ L : E4 ≃L[ℝ] E4,
      let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
      let h := fun x : E4 => Pᵀ * (g (L x) * P)
      0 < sgn₀ * P.det → P.det = LinearMap.det L.toLinearEquiv.toLinearMap → h (L.symm c) = 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E4).restrict K,
        let F := curvatureRow (fun i => A n i x) (fun i j => J n i j x)
        let FL := fun (i j : Fin 4) => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b
        ∀ l : Fin 6, ‖positiveProjectedPair (Pᵀ * (g x * P)) (nativePairRead FL) l‖ ≤ M) →
    ∃ L : E4 ≃L[ℝ] E4,
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let x₀ := L.symm c
    let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
    let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A j a (L x)
    let J₀ := fun (j : ℕ) (i l : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b l) • J j a b (L x)
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
    let F₀ := fun j x => curvatureRow (fun i => A₀ j i x) (fun i l => J₀ j i l x)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    0 < sgn₀ * P.det ∧ P.det = LinearMap.det L.toLinearEquiv.toLinearMap ∧
    (∀ (k : ℤ) x, L (centered k x) = hctr k (L x)) ∧
    g₀ x₀ = 1 ∧ Measurable g₀ ∧
    (∀ i l, ContinuousOn (fun x => g₀ x i l) (L ⁻¹' K)) ∧
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g₀ x i j) (L ⁻¹' U)) ∧
    (∀ x ∈ L ⁻¹' K, (g₀ x).PosDef) ∧
    ((∀ (k : ℤ) x, x ∈ L ⁻¹' U → centered k x ∈ L ⁻¹' U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A₀ j i =ᵐ[((volume : Measure E4).restrict (L ⁻¹' U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A₀ j l (centered k x)))) ∧
    ∃ M : ℝ, 0 ≤ M ∧
    (∀ j p, MemLp (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
        ⊤ (physicalVolume (L ⁻¹' U) d₀) ∧
        eLpNorm (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
          ⊤ (physicalVolume (L ⁻¹' U) d₀) ≤ ENNReal.ofReal M) := by
  intro ν ell _ sgn₀ c K O U g A J hctr hK hO hU hUO hOK hc hsign hgm hgc hgs hgp
    hweak hA hdeck hpoint
  rcases hdeck with ⟨rfl, rfl⟩ | hd
  · obtain ⟨L, hor, hdet, hnorm, hmeas, hcont, hsmooth, hpos⟩ :=
      the_same_original_metric_has_its_actual_smooth_normalized_linear_chart
        g K U c sgn₀ (hOK (hUO hc)) hsign hgm hgc hgs hgp
    obtain ⟨M, hM, hb⟩ := hpoint L hor hdet hnorm
    obtain ⟨hproj, hcov⟩ :=
      the_actual_linear_chart_has_its_physical_projected_envelope_and_the_exact_order_one_deck_identities
        c K O U g A J L hK hO hUO hOK hgp hweak hA hdet hcont hpos M hM hb
    refine ⟨L, ?_⟩
    intro P x₀ g₀ A₀ J₀ centered F₀ d₀
    refine ⟨hor, hdet, ?_, hnorm, hmeas, hcont, hsmooth, hpos, hcov, M, hM, hproj⟩
    intro k x
    obtain ⟨_, hSpatial, _, _, hOne, _⟩ :=
      the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions 1 0
    have hIndex : Multiplicative.ofAdd (k : ZMod 1) = (1 : DeckGroup 1) :=
      Subsingleton.elim _ _
    have ht (y : E4) : integerDeck 1 k y = y := by
      change KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates 1 k y = y
      rw [← hSpatial k y, hIndex, hOne]
    change L (x₀ + integerDeck 1 k (x - x₀)) = c + integerDeck 1 k (L x - c)
    rw [ht, ht, add_comm x₀, sub_add_cancel, add_comm c, sub_add_cancel]
  · obtain ⟨L, hor, hdet, hcenter, hnorm, hmeas, hcont, hsmooth, hpos, hcov⟩ :=
      the_actual_signed_normalizing_chart_conjugates_the_centered_rotations_and_transports_every_weak_connection_row
        ν ell sgn₀ c K O U g A J hK hO hU hUO hOK hc hsign hgm hgc hgs hgp hweak hA hd
    obtain ⟨M, hM, hb⟩ := hpoint L hor hdet hnorm
    have hproj :=
      (the_actual_linear_chart_has_its_physical_projected_envelope_and_the_exact_order_one_deck_identities
        c K O U g A J L hK hO hUO hOK hgp hweak hA hdet hcont hpos M hM hb).1
    refine ⟨L, ?_⟩
    intro P x₀ g₀ A₀ J₀ centered F₀ d₀
    exact ⟨hor, hdet, hcenter, hnorm, hmeas, hcont, hsmooth, hpos, hcov, M, hM, hproj⟩

theorem each_subcritical_physical_chart_keeps_one_signed_normalization_and_its_actual_fixed_ball_curvature_and_holder_limits :
  (
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (δ C E Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < δ ∧ 0 < C ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (ν ell : ℕ) [NeZero ν] (sgn₀ : ℝ)
    (c : E4) (K O U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (E₀ : ℝ),
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let hctr := fun (k : ℤ) (x : E4) => c + integerDeck ν k (x - c)
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K → c ∈ U →
    (sgn₀ = 1 ∨ sgn₀ = -1) → Measurable g →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K) →
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ K, (g x).PosDef) →
    (∀ j, OriginalNativeAffineWeakRows K O (A j) (J j)) →
    (∀ j i, MemLp (A j i) 4 ((volume : Measure E4).restrict K)) →
    ((ν = 1 ∧ ell = 0) ∨ ((∀ (k : ℤ) x, x ∈ U → hctr k x ∈ U → ∀ i j : Fin 4,
        g (hctr k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A j i =ᵐ[((volume : Measure E4).restrict (U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A j l (hctr k x))))) →
    (∀ n, IntegrableOn (raw n) K (volume : Measure E4)) →
    0 ≤ E₀ → (∀ n, (∫ x in K, raw n x) ≤ E₀) → E₀ < 4 * Real.pi^2 →
    (∀ L : E4 ≃L[ℝ] E4,
      let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
      let h := fun x : E4 => Pᵀ * (g (L x) * P)
      0 < sgn₀ * P.det → P.det = LinearMap.det L.toLinearEquiv.toLinearMap → h (L.symm c) = 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E4).restrict K,
        let F := curvatureRow (fun i => A n i x) (fun i j => J n i j x)
        let FL := fun (i j : Fin 4) => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b
        ∀ l : Fin 6, ‖positiveProjectedPair (Pᵀ * (g x * P)) (nativePairRead FL) l‖ ≤ M) →
    ∃ L : E4 ≃L[ℝ] E4,
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let x₀ := L.symm c
    let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
    let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A j a (L x)
    let J₀ := fun (j : ℕ) (i l : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b l) • J j a b (L x)
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
    let F₀ := fun j x => curvatureRow (fun i => A₀ j i x) (fun i l => J₀ j i l x)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    0 < sgn₀ * P.det ∧ P.det = LinearMap.det L.toLinearEquiv.toLinearMap ∧
    (∀ (k : ℤ) x, L (centered k x) = hctr k (L x)) ∧
    g₀ x₀ = 1 ∧ Measurable g₀ ∧
    (∀ i l, ContinuousOn (fun x => g₀ x i l) (L ⁻¹' K)) ∧
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g₀ x i j) (L ⁻¹' U)) ∧
    (∀ x ∈ L ⁻¹' K, (g₀ x).PosDef) ∧
    ((∀ (k : ℤ) x, x ∈ L ⁻¹' U → centered k x ∈ L ⁻¹' U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A₀ j i =ᵐ[((volume : Measure E4).restrict (L ⁻¹' U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A₀ j l (centered k x)))) ∧
    ∃ M : ℝ, 0 ≤ M ∧
    (∀ j p, MemLp (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
        ⊤ (physicalVolume (L ⁻¹' U) d₀) ∧
        eLpNorm (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
          ⊤ (physicalVolume (L ⁻¹' U) d₀) ≤ ENNReal.ofReal M) ∧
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
  obtain ⟨X, tr, δ, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
      hδ, hC, hE, hQ, hC₃, hC₆, hCsec, hfixed⟩ :=
    the_same_oriented_normalization_gives_all_original_curvature_integrals_and_fixed_ball_holder_limits
      m basisColor
  refine ⟨X, tr, δ, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hδ, hC, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell _ sgn₀ c K O U g A J E₀ raw hctr hK hO hU hUO hOK hc hsign hgm hgc hgs hgp
    hweak hA hdeck hi hE₀ hbudget hsub hpoint
  have hsmall :=
    the_same_subcritical_physical_rows_have_small_neighborhoods_from_actual_pointwise_projection_bounds
      m basisColor c K O U g sgn₀ A J E₀ hK hO hU hUO hOK hc hsign hgm hgc hgs hgp
      hweak hA hi hE₀ hbudget hsub hpoint
  obtain ⟨L, hor, hdet, hcenter, hnorm, hmeas, hcont, hsmooth, hpos, hcov, M, hM, hproj⟩ :=
    choose_normalized_chart_and_bound ν ell sgn₀ c K O U g A J hK hO hU hUO hOK hc
      hsign hgm hgc hgs hgp hweak hA hdeck hpoint
  refine ⟨L, ?_⟩
  intro P x₀ g₀ A₀ J₀ centered F₀ d₀
  refine ⟨hor, hdet, hcenter, hnorm, hmeas, hcont, hsmooth, hpos, hcov, M, hM, hproj, ?_⟩
  exact hfixed c K O U g A J L hK hO hU hUO hOK hc hgp hweak hA hdet hcont hpos
    hsmall hnorm hmeas hsmooth ν ell hcov M hM hproj

end KnotHolonomy.ProofExecution20261113.OriginalSubcriticalPhysicalDeckAndOrdinaryChartsHaveTheirActualCommonGaugeSubsequence

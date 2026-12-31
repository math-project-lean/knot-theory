import KnotHolonomy.ProofExecution20261113.OriginalTheChosenGaugeAdmitsAnInnerCoreWithTheSameSmallInverseGramInItsActualCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalChosenPhysicalWindowsAdmitOneFurtherLimitOnEveryCountableSubcover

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
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1200000
set_option maxHeartbeats 30000000

open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open OriginalAllSmallerOverlapWindowsReadTheSameActualLimitAndSequence
open scoped BoundedContinuousFunction
open OriginalTheChosenGaugeAdmitsAnInnerCoreWithTheSameSmallInverseGramInItsActualCoordinates OriginalChosenPhysicalWindowsAdmitOneFurtherLimitOnEveryCountableSubcover
set_option maxHeartbeats 187000000
set_option maxRecDepth 65000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalCentersKeepTheSmallInverseErrorBeforeAnyCountableChoice

universe u

theorem the_same_actual_gauges_have_small_inverse_grams_before_every_countable_subcover_and_every_subsequence_choice :
  ∀ {I : Type u} [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C E Q C₃ C₆ C_sec : ℝ)
    (ν ell : I → ℕ) (sgn₀ : I → ℝ) (c : I → E4) (K U : I → Set E4) (g : I → MetricField)
    (A : I → ℕ → Fin 4 → E4 → V) (J : I → ℕ → Fin 4 → Fin 4 → E4 → V),
    (∀ i, SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C E Q C₃ C₆ C_sec
      (ν i) (ell i) (sgn₀ i) (c i) (K i) (U i) (g i) (A i) (J i)) →
    ∀ θ : ℝ, 0 < θ →
    ∀ (W : I → Set E4) (ε : I → ℝ), (∀ i, IsOpen (W i) ∧ c i ∈ W i ∧ 0 < ε i) →
      ∃ (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ) (α : I → E4 ≃ₜ E4) (ρ r : I → ℝ)
        (vs : I → ℕ → GaugeSecondJet) (Us : I → ℕ → E4 → SU2) (as_ : I → ℕ → Fin 4 → X),
      let e := S4StereographicMetric.basis
      let A₀ := fun (i : I) (n : ℕ) (j : Fin 4) (x : E4) =>
        t i • ∑ k : Fin 4, (L i (e j)).ofLp k • A i n k (α i x)
      let a := fun i n j (x : E4) => (as_ i n j).val.1 x
      let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      (∀ i,
        let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L i (e j)).ofLp a
        let h := fun z => Pᵀ * (g i (α i z) * P)
        0 < r i ∧ r i < 1 / 8 ∧
        Metric.closedBall (c i) (ρ i) ⊆ α i '' Metric.ball 0 (r i / 4) ∧
        Metric.closedBall (0 : E4) (r i) ⊆ Ball ∧
        Metric.closedBall (0 : E4) (r i) ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
        ContDiffOn ℝ ∞ h (Metric.ball 0 (r i)) ∧ h 0 = 1 ∧
        ∀ z ∈ Metric.closedBall (0 : E4) (r i), (h z).PosDef ∧
          ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) ∧
      (∀ i, SameSelectedPhysicalGauge m basisColor X tr δ C E Q C₃ C₆ C_sec
        (ν i) (ell i) (sgn₀ i) (c i) (K i) (U i) (g i) (A i) (J i)
        (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i) ∧
        0 < t i ∧ t i < ε i ∧ (∀ x, α i x = L i ((L i).symm (c i) + t i • x)) ∧
        α i '' ClosedBall ⊆ W i ∧ α i '' ClosedBall ⊆ U i ∧
        0 < ρ i ∧ Metric.closedBall (c i) (ρ i) ⊆ α i '' Metric.ball 0 (1 / 8 : ℝ) ∧
        (∀ k x, α i (integerDeck (ν i) k x) = c i + integerDeck (ν i) k (α i x - c i)) ∧
        ∀ n, weakMatrixSecond (vs i n) ∧ Measurable (Us i n) ∧
          ((fun x => (vs i n).1 x) =ᵐ[μ] fun x => (Us i n x : Matrix2)) ∧
          (∀ k : ℤ, (fun x => Us i n (integerDeck (ν i) k x)) =ᵐ[μ]
            fun x => integerLift (ν i) (ell i) k * Us i n x * (integerLift (ν i) (ell i) k)⁻¹) ∧
          ∀ᵐ x ∂μ, ∀ j, (vs i n).2.1 j x = (Us i n x : Matrix2) * matrixRead (A₀ i n j x) -
            matrixRead (a i n j x) * (Us i n x : Matrix2)) ∧
      ∀ D : Set I, D.Countable →
    ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (r : ℕ → ℕ) (W : ∀ _ : ↥D, ℕ → Fin 4 → (↥(B) →ᵇ V))
        (p : ∀ _ : ↥D, Fin 4 → (↥(B) →ᵇ V)),
        StrictMono r ∧
        (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (B),
          ∀ hx : x ∈ B, W i n j ⟨x,hx⟩ = a i.val (s (r n)) j x) ∧
        (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (p i j))) ∧
        (∀ i, ∃ D : ℝ, 0 ≤ D ∧
          (∀ n j (x y : ↥(B)), ‖W i n j x‖ ≤ D ∧
            ‖W i n j x - W i n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
          ∀ j (x y : ↥(B)), ‖p i j x‖ ≤ D ∧
            ‖p i j x - p i j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
        ∀ (i : ↥D) (J : Set E4) (hJ : J ⊆ B),
          let X : ↥J → ↥(B) := fun x => ⟨x.1,hJ x.2⟩
          ∃ (u : ℕ → Fin 4 → (↥J →ᵇ V)) (v : Fin 4 → (↥J →ᵇ V)),
            (∀ n j x, u n j x = W i n j (X x)) ∧ (∀ j x, v j x = p i j (X x)) ∧
            (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict J,
              ∀ hx : x ∈ J, u n j ⟨x,hx⟩ = a i.val (s (r n)) j x) ∧
            (∀ j, Tendsto (fun n => u n j) atTop (𝓝 (v j))) ∧
            ∀ (t : ℕ → ℕ), StrictMono t →
              ∀ j, Tendsto (fun n => u (t n) j) atTop (𝓝 (v j)) := by
  classical
  intro I _ _ m basisColor X tr δ C E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    hwindows θ hθ W ε hW
  obtain ⟨L, t, α, ρ, vs, Us, as_, hfixed, hlater⟩ :=
    the_same_normalized_gauges_and_actual_fields_admit_one_subsequence_on_any_later_countable_subcover
      m basisColor X tr δ C E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
      hwindows W ε hW
  have hcore := fun i : I =>
    every_selected_physical_gauge_keeps_all_its_data_on_a_smaller_core_with_arbitrarily_small_inverse_gram_error
      m basisColor X tr δ C E Q C₃ C₆ C_sec
      (ν i) (ell i) (sgn₀ i) (c i) (K i) (U i) (g i) (A i) (J i)
      (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i) (hfixed i).1 θ hθ
  let r : I → ℝ := fun i => Classical.choose (hcore i)
  have hfirst := fun i : I => Classical.choose_spec (hcore i)
  let η : I → ℝ := fun i => Classical.choose (hfirst i)
  have hboth := fun i : I => Classical.choose_spec (hfirst i)
  refine ⟨L, t, α, η, r, vs, Us, as_, ?_, ?_, hlater⟩
  · intro i
    obtain ⟨hr, hr₈, _, _, hlift, hball, hbox, hsmooth, hzero, hinv, _⟩ :=
      hboth i
    exact ⟨hr, hr₈, hlift, hball, hbox, hsmooth, hzero, hinv⟩
  · intro i
    obtain ⟨_, ht, htε, hα, hW', hU, _, houter, hdeck, hweak⟩ :=
      hfixed i
    obtain ⟨_, _, hη, hηρ, _, _, _, _, _, _, hselected⟩ := hboth i
    have hsub : Metric.closedBall (c i) (η i) ⊆ Metric.closedBall (c i) (ρ i) :=
      Metric.closedBall_subset_closedBall hηρ
    have houter' : Metric.closedBall (c i) (η i) ⊆
        α i '' Metric.ball 0 (1 / 8 : ℝ) :=
      hsub.trans houter
    exact ⟨hselected, ht, htε, hα, hW', hU, hη, houter', hdeck, hweak⟩

end KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalCentersKeepTheSmallInverseErrorBeforeAnyCountableChoice

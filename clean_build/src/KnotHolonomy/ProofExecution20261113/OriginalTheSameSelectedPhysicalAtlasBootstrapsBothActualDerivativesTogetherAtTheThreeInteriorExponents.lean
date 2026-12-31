import KnotHolonomy.ProofExecution20261113.OriginalEachActualSelectedGaugeHasTheInteriorGainFromItsLiteralSelfDualCurvatureAndColorComponents
import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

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
set_option maxHeartbeats 164000000
set_option maxRecDepth 52000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open scoped BoundedContinuousFunction
set_option maxHeartbeats 209000000
set_option maxRecDepth 70000
open OriginalTheSameActualPhysicalGaugesProduceUniformScalarWeakSixthPowerSystemsForTheirRepresentatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedRaw)
set_option maxHeartbeats 245000000
open OriginalOneSelectedGaugeAndItsExactPhysicalProjectionSupplyAllScalarSystemsInTheActualAffineCoordinates
open OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
open OriginalTheActualClosedBallColorReadingsGiveTheSameInteriorHolderLimitsOnAllPhysicalSubwindows
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (derivativeColor)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
set_option maxHeartbeats 314000000
set_option maxRecDepth 87000
set_option synthInstance.maxHeartbeats 2200000
open OriginalEachActualSelectedGaugeHasTheInteriorGainFromItsLiteralSelfDualCurvatureAndColorComponents
set_option maxHeartbeats 347000000
set_option maxRecDepth 92000
set_option synthInstance.maxHeartbeats 3200000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSelectedPhysicalAtlasBootstrapsBothActualDerivativesTogetherAtTheThreeInteriorExponents

universe u

/-- Each source request lies in the allowed exponent range. -/
private theorem stage_range
    (p : ℝ) (hp : p = 1/4 ∨ p = 7/12 ∨ p = 11/12) :
    0 < p ∧ p ≤ 1 := by
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- The input to each step is available on the entire atlas before any
chart uses the next source. The last step crosses one derivative. -/
private theorem three_steps_on_the_same_atlas
    {I : Type u} (H D : I → ℝ → Prop)
    (initial : ∀ i, H i (1/4))
    (step : ∀ p : ℝ, (p = 1/4 ∨ p = 7/12 ∨ p = 11/12) →
      (∀ i, H i p) → ∀ i,
      (p + 1/3 < 1 → H i (p + 1/3)) ∧
      (1 < p + 1/3 → D i (p + 1/3 - 1))) :
    (∀ p : ℝ, (p = 1/4 ∨ p = 7/12 ∨ p = 11/12) → ∀ i, H i p) ∧
    ∀ i, D i (1/4) := by
  have second : ∀ i, H i (7/12) := by
    intro i
    have gain := (step (1/4) (Or.inl rfl) initial i).1 (by norm_num)
    rw [show (1/4 : ℝ) + 1/3 = 7/12 by norm_num] at gain
    exact gain
  have third : ∀ i, H i (11/12) := by
    intro i
    have gain := (step (7/12) (Or.inr (Or.inl rfl)) second i).1 (by norm_num)
    rw [show (7/12 : ℝ) + 1/3 = 11/12 by norm_num] at gain
    exact gain
  constructor
  · intro p hp
    rcases hp with rfl | rfl | rfl
    · exact initial
    · exact second
    · exact third
  · intro i
    have gain := (step (11/12) (Or.inr (Or.inr rfl)) third i).2 (by norm_num)
    rw [show (11/12 : ℝ) + 1/3 - 1 = 1/4 by norm_num] at gain
    exact gain

/-- At the value stage the source needs only its exact a.e. identity
and the interior bound. It may depend on the limits on all charts. -/
private theorem value_stages
    {I : Type u} (Ω : I → Set E4)
    (w : I → ℕ → E4 → C) (z : I → E4 → C)
    (R : I → ℕ → E4 → C) (s : ℕ → ℕ) :
    let stage := fun p : ℝ => p = 1/4 ∨ p = 7/12 ∨ p = 11/12
    let H := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (w i) (z i)
    let source := fun i (S : ℕ → E4 → C) =>
      ∀ n, S n =ᵐ[(volume : Measure E4).restrict (Ω i)] R i (s n)
    let first := fun i => (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (w i n) x) ∧
      ∀ x ∈ Ω i, DifferentiableAt ℝ (z i) x
    let J₁ := fun i p => SameInteriorHolderLimit (Ω i) p
      (fun n => fderiv ℝ (w i n)) (fderiv ℝ (z i))
    H (1/4) →
    (∀ p, stage p → H p → ∀ i, ∃ S,
      source i S ∧ SameInteriorHolderBounds (Ω i) p S) →
    (∀ i S, source i S → ∀ p : ℝ, 0 < p → p ≤ 1 →
      SameInteriorHolderLimit (Ω i) p (w i) (z i) →
      SameInteriorHolderBounds (Ω i) p S →
      (p + 1/3 < 1 → SameInteriorHolderLimit (Ω i) (p + 1/3) (w i) (z i)) ∧
      (1 < p + 1/3 → first i ∧ J₁ i (p + 1/3 - 1))) →
    (∀ p, stage p → H p) ∧ (∀ i, first i) ∧ ∀ i, J₁ i (1/4) := by
  intro stage H source first J₁ initial supply gain
  let values := fun i p => SameInteriorHolderLimit (Ω i) p (w i) (z i)
  let derivatives := fun i p => first i ∧ J₁ i p
  have step : ∀ p, stage p → H p → ∀ i,
      (p + 1/3 < 1 → values i (p + 1/3)) ∧
      (1 < p + 1/3 → derivatives i (p + 1/3 - 1)) := by
    intro p hp hall i
    obtain ⟨hpos, hle⟩ := stage_range p hp
    obtain ⟨S, hS, hbound⟩ := supply p hp hall i
    exact gain i S hS p hpos hle (hall i) hbound
  obtain ⟨allValues, differentiated⟩ :=
    three_steps_on_the_same_atlas values derivatives initial step
  exact ⟨allValues, fun i => (differentiated i).1, fun i => (differentiated i).2⟩

/-- Use the already proved value limits at the matching exponent.
The representative can change with the exponent, but both of its
bounds and its differentiability refer to that one representative. -/
private theorem derivative_stages
    {I : Type u} (Ω : I → Set E4)
    (w : I → ℕ → E4 → C) (z : I → E4 → C)
    (R : I → ℕ → E4 → C) (s : ℕ → ℕ) :
    let Dw := fun i n => fderiv ℝ (w i n)
    let Dz := fun i => fderiv ℝ (z i)
    let stage := fun p : ℝ => p = 1/4 ∨ p = 7/12 ∨ p = 11/12
    let H := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (w i) (z i)
    let J₁ := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (Dw i) (Dz i)
    let first := ∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (w i n) x) ∧
      ∀ x ∈ Ω i, DifferentiableAt ℝ (z i) x
    let source := fun i (S : ℕ → E4 → C) =>
      ∀ n, S n =ᵐ[(volume : Measure E4).restrict (Ω i)] R i (s n)
    let second := fun i p =>
      (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (Dw i n) x) ∧
      (∀ x ∈ Ω i, DifferentiableAt ℝ (Dz i) x) ∧
      SameInteriorHolderLimit (Ω i) p (fun n => fderiv ℝ (Dw i n)) (fderiv ℝ (Dz i))
    (∀ p, stage p → H p) → first → J₁ (1/4) →
    (∀ p, stage p → H p → first → J₁ p → ∀ i, ∃ S,
      source i S ∧ SameInteriorHolderBounds (Ω i) p S ∧
      (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (S n) x) ∧
      SameInteriorHolderBounds (Ω i) p (fun n => fderiv ℝ (S n))) →
    (∀ i S, source i S → ∀ p : ℝ, 0 < p → p ≤ 1 →
      SameInteriorHolderLimit (Ω i) p (w i) (z i) →
      SameInteriorHolderBounds (Ω i) p S →
      (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (S n) x) →
      SameInteriorHolderLimit (Ω i) p (Dw i) (Dz i) →
      SameInteriorHolderBounds (Ω i) p (fun n => fderiv ℝ (S n)) →
      (p + 1/3 < 1 → SameInteriorHolderLimit (Ω i) (p + 1/3) (Dw i) (Dz i)) ∧
      (1 < p + 1/3 → second i (p + 1/3 - 1))) →
    (∀ p, stage p → J₁ p) ∧ ∀ i, second i (1/4) := by
  intro Dw Dz stage H J₁ first source second values hfirst initial supply gain
  let derivatives := fun i p => SameInteriorHolderLimit (Ω i) p (Dw i) (Dz i)
  refine three_steps_on_the_same_atlas derivatives second initial ?_
  intro p hp hall i
  have hvalues : H p := values p hp
  obtain ⟨hpos, hle⟩ := stage_range p hp
  obtain ⟨S, hS, hbound, hdiff, hDbound⟩ :=
    supply p hp hvalues hfirst hall i
  exact gain i S hS p hpos hle (hvalues i) hbound hdiff (hall i) hDbound


theorem the_actual_physical_readings_gain_two_derivatives_if_the_projected_forcing_preserves_the_three_common_exponents :
  ∃ θ : ℝ, 0 < θ ∧
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))] {I : Type u}
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : I → ℕ) (sgn₀ : I → ℝ) (c : I → E4) (K U : I → Set E4) (g : I → MetricField)
    (A : I → ℕ → Fin 4 → E4 → V) (J : I → ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ) (α : I → E4 ≃ₜ E4) (ρ : I → ℝ)
    (vs : I → ℕ → GaugeSecondJet) (Us : I → ℕ → E4 → SU2) (as_ : I → ℕ → Fin 4 → X)
    (b : OrthonormalBasis (Fin 3) ℝ V),
    let P : I → Matrix (Fin 4) (Fin 4) ℝ := fun i => (fun a j => (L i (S4StereographicMetric.basis j)).ofLp a : Matrix (Fin 4) (Fin 4) ℝ)
    let h := fun i z => (P i)ᵀ * (g i (α i z) * P i)
    let VA := fun i n (z : E4) (j : Fin 4) => ∑ k : Fin 4, P i k j • A i n k (α i z)
    let VJ := fun i n (z : E4) (j l : Fin 4) =>
      ∑ k : Fin 4, ∑ m : Fin 4, (P i k j * P i m l) • J i n k m (α i z)
    let ξ := fun i n z p => t i ^ 2 • positiveProjectedPair (h i z)
      (nativePairRead (curvatureRow (VA i n z) (VJ i n z))) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun i n z => enc (fun j => (if j = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (Us i n z) (ξ i n z p)) j)
    let a := fun i n z => enc (fun j => (as_ i n j).val.1 z)
    0 ≤ δ → 0 ≤ E → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ C_sec →
    actualTraceGraph X tr →
    (∀ i, SameSelectedPhysicalGauge 3 b X tr δ C₀ E Q C₃ C₆ C_sec
      (ν i) (ell i) (sgn₀ i) (c i) (K i) (U i) (g i) (A i) (J i)
      (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i)) →
    let B := Metric.closedBall (0 : E4) (1/8)
    let B₀ := Metric.ball (0 : E4) (1/8)
    ∀ (s : ℕ → ℕ) (W : I → ℕ → Fin 4 → (↥B →ᵇ V)) (Z : I → Fin 4 → (↥B →ᵇ V)),
    (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict B,
      ∀ hx : x ∈ B, W i n j ⟨x,hx⟩ = (as_ i (s n) j).val.1 x) →
    (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (Z i j))) →
    (∀ i, ∃ D : ℝ, 0 ≤ D ∧
      (∀ n j (x y : ↥B), ‖W i n j x‖ ≤ D ∧
        ‖W i n j x - W i n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
      ∀ j (x y : ↥B), ‖Z i j x‖ ≤ D ∧
        ‖Z i j x - Z i j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) →
    ∃ (read : I → (Fin 4 → V) ≃L[ℝ] C) (w : I → ℕ → E4 → C) (z : I → E4 → C),
      (∀ i F, read i F = enc F) ∧
      (∀ i n (x : ↥B), w i n x.val = enc (fun j => W i n j x)) ∧
      (∀ i (x : ↥B), z i x.val = enc (fun j => Z i j x)) ∧
      (∀ i n, w i n =ᵐ[(volume : Measure E4).restrict B] a i (s n)) ∧
      ∀ Ω : I → Set E4,
        (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ B₀ ∧ ContDiffOn ℝ ∞ (h i) (Ω i) ∧
          (∀ x ∈ Ω i, (h i x).PosDef) ∧
          (∀ x ∈ Ω i, ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h i x)⁻¹ j k| ≤ θ)) →
        let Dw := fun i n => fderiv ℝ (w i n)
        let Dz := fun i => fderiv ℝ (z i)
        let stage := fun p : ℝ => p = 1/4 ∨ p = 7/12 ∨ p = 11/12
        let H := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (w i) (z i)
        let J₁ := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (Dw i) (Dz i)
        let first := ∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (w i n) x) ∧
          ∀ x ∈ Ω i, DifferentiableAt ℝ (z i) x
        let source := fun i (S : ℕ → E4 → C) =>
          ∀ n, S n =ᵐ[(volume : Measure E4).restrict (Ω i)] R i (s n)
        H (1/4) ∧
        ((∀ p, stage p → H p → ∀ i, ∃ S,
            source i S ∧ SameInteriorHolderBounds (Ω i) p S) →
          (∀ p, stage p → H p) ∧ first ∧ J₁ (1/4) ∧
          ((∀ p, stage p → H p → first → J₁ p → ∀ i, ∃ S,
              source i S ∧ SameInteriorHolderBounds (Ω i) p S ∧
              (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (S n) x) ∧
              SameInteriorHolderBounds (Ω i) p (fun n => fderiv ℝ (S n))) →
            (∀ p, stage p → J₁ p) ∧
            ∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (Dw i n) x) ∧
              (∀ x ∈ Ω i, DifferentiableAt ℝ (Dz i) x) ∧
              SameInteriorHolderLimit (Ω i) (1/4)
                (fun n => fderiv ℝ (Dw i n)) (fderiv ℝ (Dz i)))) := by
  obtain ⟨θ, hθ, selected⟩ :=
    one_threshold_serves_all_selected_gauges_and_all_refinements_with_the_actual_projected_forcing
  refine ⟨θ, hθ, ?_⟩
  intro _ _ I X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ b P h VA VJ ξ enc R a
    hδ hE hQ hC₃ hC₆ hsec htr hselected
    B B₀ s W Z hagree hconv hbound

  -- Only the readings and their extensions are chosen chart by chart.
  -- In particular s, W and Z were already fixed for all windows.
  have family (i : I) :=
    selected X tr δ C₀ E Q C₃ C₆ C_sec
      (ν i) (ell i) (sgn₀ i) (c i) (K i) (U i) (g i) (A i) (J i)
      (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i) b
      hδ hE hQ hC₃ hC₆ hsec htr (hselected i)
      s (W i) (Z i) (hagree i) (hconv i) (hbound i)
  choose read w z data using family
  refine ⟨read, w, z, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (data i).1
  · intro i
    exact (data i).2.1
  · intro i
    exact (data i).2.2.1
  · intro i
    exact (data i).2.2.2.1
  intro Ω hΩ Dw Dz stage H J₁ first source
  have window (i : I) :=
    (data i).2.2.2.2 (Ω i) (hΩ i).1 (hΩ i).2.1
  have initial : H (1/4) := by
    intro i
    exact (window i).1 (1/4) (by norm_num) (by norm_num)
  refine ⟨initial, ?_⟩
  intro supplyValues
  have improve (i : I) :=
    (window i).2 (hΩ i).2.2.1 (hΩ i).2.2.2.1 (hΩ i).2.2.2.2

  -- At every invocation the source matches R i (s n) on this very Ω i.
  have valuesAndFirst := value_stages Ω w z R s initial supplyValues
    (by
      intro i S hS p hp hle hw hboundS
      exact (improve i S hS p hp hle hw hboundS).1)
  obtain ⟨allValues, hfirst, firstLimit⟩ := valuesAndFirst
  refine ⟨allValues, hfirst, firstLimit, ?_⟩
  intro supplyDerivatives
  refine derivative_stages Ω w z R s allValues hfirst firstLimit supplyDerivatives ?_
  intro i S hS p hp hle hw hboundS hdiffS hDw hDS
  exact (improve i S hS p hp hle hw hboundS).2 (hfirst i) hdiffS hDw hDS

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSelectedPhysicalAtlasBootstrapsBothActualDerivativesTogetherAtTheThreeInteriorExponents

import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyH1ConnectionHasItsActualCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option Elab.async false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 240000

namespace KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge


open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd curvatureRow)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover (deckGauge)

def integerDeck (ν : ℕ) (k : ℤ) (x : E4) : E4 := ASDAdjoint.deckCoordinates ν k x

def integerLift (ν ell : ℕ) (k : ℤ) : SU2 :=
  deckGauge ell (ASDAdjoint.deckCircle ν k)

def integerRotationEntry (ν : ℕ) (k : ℤ) (j i : Fin 4) : ℝ :=
  inner ℝ (S4StereographicMetric.basis j) (integerDeck ν k (S4StereographicMetric.basis i))

def ExpectedActualOriginalDeckConnectionHasItsSmallEnergyCoulombGauge : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (η δ : ℝ),
    actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧ 0 < η ∧ 0 < δ ∧
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η) →
      ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧
        ∀ (ν ell : ℕ) [NeZero ν],
          (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) →
          ∀ (A : Fin 4 → X),
            (∀ (k : ℤ) i, (fun x : E4 => (A i).val.1 x) =ᵐ[μ] fun x =>
              ∑ j : Fin 4, integerRotationEntry ν k j i • actualAd (integerLift ν ell k)⁻¹ ((A j).val.1 (integerDeck ν k x))) →
            ∃ F : Curvature 2,
              (∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] fun x =>
                curvatureRow (fun k => (A k).val.1 x) (fun k j => (A j).val.2 k x) i j) ∧
              actualWeakBallCurvatureEnergy g ρ F ≠ ⊤ ∧
              (actualWeakBallCurvatureEnergy g ρ F < ENNReal.ofReal (ε ^ 2) →
                ∃ (v : GaugeSecondJet) (U : E4 → SU2) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
                  weakMatrixSecond v ∧ Measurable U ∧
                  ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
                  (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
                    fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
                  (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
                    (U x : Matrix2) * matrixRead ((A i).val.1 x) -
                      matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
                  traceNormal tr n a =ᵐ[σ] (0 : Sphere → V) ∧
                  metricDelta ρ G (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V) ∧
                  (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
                  ‖a₄‖ < δ ∧
                  ‖(fun j => (a j).val)‖ + ‖a₄‖ ≤
                    C * Real.sqrt (actualWeakBallCurvatureEnergy g ρ F).toReal ∧
                  (∀ᵐ x ∂μ, ∀ i j,
                    curvatureRow (fun k => (a k).val.1 x) (fun k j => (a j).val.2 k x) i j =
                      actualAd (U x) (F i j x)))

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup actualFiniteDeckLift the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)

set_option backward.isDefEq.respectTransparency false

theorem the_same_original_deck_connection_has_its_actual_small_energy_coulomb_gauge :
    ExpectedActualOriginalDeckConnectionHasItsSmallEnergyCoulombGauge := by
  obtain ⟨X, tr, η, δ, hGraph, hClosed, hComplete, hη, hδ, hGauge⟩ :=
    OriginalSmallEnergyH1ConnectionHasItsActualCoulombGauge.the_same_small_energy_h1_connection_has_its_actual_coulomb_gauge.{0}
  refine ⟨X, tr, η, δ, hGraph, hClosed, hComplete, hη, hδ, ?_⟩
  intro g G ρ n hg hPos hCoeff hInv hNear hDeriv
  obtain ⟨ε, C, hε, hC, hForDeck⟩ := hGauge g G ρ n hg hPos hCoeff hInv hNear hDeriv
  refine ⟨ε, C, hε, hC, ?_⟩
  intro ν ell _ hMetric A hConnection
  let : Fintype (DeckGroup ν) := inferInstanceAs (Fintype (ZMod ν))
  let τ : DeckGroup ν → SU2 := actualFiniteDeckLift ν ell
  obtain ⟨O, hO, _, _, _, hOMul, hτ, _, _, hAdMul, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  have hSpatial (k : ℤ) (x : E4) :
      O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x := hO k x
  have hLift (k : ℤ) : τ (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k := hτ k
  let representative (γ : DeckGroup ν) : ℤ := Int.ofNat (Multiplicative.toAdd γ).val
  have hRepresentative (γ : DeckGroup ν) :
      Multiplicative.ofAdd (representative γ : ZMod ν) = γ := by
    have hCast : (representative γ : ZMod ν) = Multiplicative.toAdd γ :=
      (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (Multiplicative.toAdd γ))
    exact congrArg Multiplicative.ofAdd hCast
  have hSpatialRep (γ : DeckGroup ν) (x : E4) :
      O γ x = integerDeck ν (representative γ) x :=
    (congrArg (fun α => O α x) (hRepresentative γ).symm).trans (hSpatial (representative γ) x)
  have hLiftRep (γ : DeckGroup ν) : τ γ = integerLift ν ell (representative γ) :=
    (congrArg τ (hRepresentative γ).symm).trans (hLift (representative γ))
  have hEntryRep (γ : DeckGroup ν) (i j : Fin 4) :
      rotationEntry (O γ) i j = integerRotationEntry ν (representative γ) i j :=
    congrArg (inner ℝ (S4StereographicMetric.basis i))
      (hSpatialRep γ (S4StereographicMetric.basis j))
  have hMetricRep (γ : DeckGroup ν) (x : E4) (hx : x ∈ ClosedBall) (i j : Fin 4) :
      G (O γ x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
        rotationEntry (O γ) i p * G x p q * rotationEntry (O γ) j q := by
    simpa only [hSpatialRep, hEntryRep] using hMetric (representative γ) x hx i j
  have hConnectionRep (γ : DeckGroup ν) (i : Fin 4) :
      (fun x : E4 => (A i).val.1 x) =ᵐ[μ] fun x =>
        ∑ j : Fin 4, rotationEntry (O γ) j i • actualAd (τ γ)⁻¹ ((A j).val.1 (O γ x)) := by
    simpa only [hEntryRep, hSpatialRep, hLiftRep] using hConnection (representative γ) i
  obtain ⟨F, hF, hFinite, hResult⟩ :=
    hForDeck (DeckGroup ν) O τ hOMul hAdMul hMetricRep A hConnectionRep
  refine ⟨F, hF, hFinite, ?_⟩
  intro hSmall
  obtain ⟨v, U, a, a₄, hWeak, hMeas, hRead, hDeck, hFirst, hNormal, hDelta,
      hRead₄, hCut, hBound, hCurvature⟩ := hResult hSmall
  have hDeckInteger (k : ℤ) : (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
      fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹ := by
    simpa only [hSpatial, hLift] using hDeck (Multiplicative.ofAdd (k : ZMod ν))
  exact ⟨v, U, a, a₄, hWeak, hMeas, hRead, hDeckInteger, hFirst, hNormal, hDelta,
    hRead₄, hCut, hBound, hCurvature⟩

end KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge

#print axioms KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.the_same_original_deck_connection_has_its_actual_small_energy_coulomb_gauge

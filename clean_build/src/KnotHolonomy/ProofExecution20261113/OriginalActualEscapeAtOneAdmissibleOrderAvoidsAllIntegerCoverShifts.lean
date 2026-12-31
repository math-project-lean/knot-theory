import KnotHolonomy.ProofExecution20261113.OriginalPhysicalEscapeForcesTwoActualFlatComparisonsSeparatedAfterSubtraction
import KnotHolonomy.ProofExecution20261113.OriginalSeparatedBoundedChargesAvoidEveryPeriodOnOneTrueCover

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open OriginalEscapeGapSurvivesSmoothApproximationAndBothFlatErrors
open OriginalZeroTraceSelectsGenuineTwoEndChernCuts
open OriginalClosedZeroTracesHaveActualSmoothApproximationsOnBothChernCuts
set_option maxHeartbeats 12500000
open OriginalTwoActualBoundaryDifferencesApproximateThePhysicalTailWithExplicitError
open OriginalClosedTracesEitherHaveUniformlySmallTailsOrSeparatedActualSmoothCuts
open OriginalPhysicalEscapeForcesTwoActualFlatComparisonsSeparatedAfterSubtraction
open OriginalSeparatedBoundedChargesAvoidEveryPeriodOnOneTrueCover

namespace KnotHolonomy.ProofExecution20261113.OriginalActualEscapeAtOneAdmissibleOrderAvoidsAllIntegerCoverShifts

universe u

theorem one_original_order_before_the_geometry_separates_the_actual_flat_comparisons_from_every_integral_cover_value :
  ∀ (m : ℕ) (hm : 2 ≤ m) (r : ParameterInterval m) (ha : r ∈ spectralParameters m),
    let x : SourceSpectralPoint := ⟨m, hm, r, ha⟩
    let freq : ℝ := r
    freq = 2 / (21 * (m : ℝ)) →
    0 < freq → 0 < x.phaseAction → x.phaseAction < 3 * freq / 4 →
    ∃ d₀ : ℕ, (d₀ = 4 ∨ d₀ = 5) ∧
    let ν := 21 * m * d₀
    0 < (ν : ℝ) ∧ (ν : ℝ) * freq = ((2 * d₀ : ℕ) : ℝ) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot}
    (S : ASDSetup.Raw.{u} disk ν freq),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω →
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
      smallSelection γ path ε C M L B →
      ∀ (P : ℕ) (b : Coefficients), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 →
      ∀ (z : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
        (y : ℕ → ℕ → EquationSpace S) (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
        (H : ℕ → ASDClosedGraph.TwoForm S.bundle) (f : ℕ → PhysicalBodyRead S),
      (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b (z j) (a j) (y j) (F j) (W j)) →
      (∀ j, sameNativeWeakCurvature S (z j) (H j)) →
      (∀ j, ((fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j))) →
      (∀ j, (1 - γ^2) * (‖f j‖^2 / 2) ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * freq^2) + 2 * (1/2 : ℝ)^2 * ‖b‖^2) →
      let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q => ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
      let κ := fun U => ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric U
      let Q := fun U (t : ℝ) => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ U q ∂S.measure)
      let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) ∨
      ∃ η δ ζ₀ : ℝ, 0 < η ∧ 0 < δ ∧ 0 < ζ₀ ∧
      ∀ R₀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ → ∀ N : ℕ,
      ∃ (j : ℕ) (t : ℝ) (ht : 1 < t), R₀ < t ∧ 2 < t ∧ η ≤ T j t ∧
        ∃ (n : ℕ) (Aₙ : ASDConfiguration.SmoothSU2Connection S.bundle)
                (R : EndRestrictionOutput S (coreConnection S (a j n))),
              N ≤ n ∧ sameNativeSmoothPrototype S (a j n) Aₙ (F j n) ∧
              sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B (a j n) R (F j n) (W j n) ∧
              ∃ A₀ : ∀ e, SmoothConnection (ASDGeometry.endKnot (K := Knot) e),
              let Zt := fun e => R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
              let U := fun (e : Bool) (B₀ : SmoothConnection (ASDGeometry.endKnot (K := Knot) e)) =>
                ∫ y, inner ℝ (formRows ν (Zt e) y - formRows ν B₀ y)
                  (spatialRows ν (Zt e) y - (1/3 : ℝ) • quadraticRows ν (Zt e) B₀ y)
                  ∂endBaseVolume Knot ν e
              let Γ := fun e => U e (S.boundary e) - U e (A₀ e)
              (∀ e : Bool,
                let μ := endBaseVolume Knot ν e
                let A := Zt e
                let Δ := fun y => formRows ν A y - formRows ν (A₀ e) y
                let q := quadraticRows ν A (A₀ e)
                let J := fun y => inner ℝ (Δ y) (spatialRows ν A y - (1/3 : ℝ) • q y)
                (∀ y, spatialRows ν (A₀ e) y = 0) ∧
                (∀ y, formRows ν ((V e).gradient (path e t) (A₀ e)) y = 0) ∧
                MemLp (spatialRows ν A) 2 μ ∧ MemLp Δ 2 μ ∧ MemLp q 2 μ ∧
                (∫ y, ‖spatialRows ν A y‖^2 ∂μ) < ζ ∧
                (∫ y, ‖Δ y‖^2 ∂μ) ≤ (2 * C e)^2 * ζ ∧
                (∫ y, ‖q y‖^2 ∂μ) < ζ ∧
                Integrable J μ ∧ |U e (A₀ e)| ≤ (8/3 : ℝ) * C e * ζ) ∧
              |Γ true - Γ false - Q (H j) t| < ((1 : ℝ) + (8/3 : ℝ) * (C true + C false)) * ζ ∧
              |Γ true - Γ false| < ‖f j‖^2 / 2 + ((1 : ℝ) + (8/3 : ℝ) * (C true + C false)) * ζ ∧
              ∀ σ z₀ : ℤ, |σ| ≤ 1 →
                δ ≤ |Γ true - Γ false - 2 * Real.pi^2 *
                  ((σ : ℝ) * x.phaseAction + 2 * (z₀ : ℝ) / (ν : ℝ))| := by
  intro m hm r ha x freq hω hf he hu
  obtain ⟨d₀, hd₀, horder, hgap⟩ :=
    the_same_order_before_all_errors_keeps_a_uniform_gap_even_from_every_cover_integer
      m hm freq x.phaseAction hω hf he hu
  obtain ⟨ρ, hρ, hρ1, halt⟩ :=
    an_actual_failure_of_tightness_forces_separated_genuine_flat_comparisons_at_arbitrarily_small_slices.{u}
      m hm r ha hω
  refine ⟨d₀, hd₀, ?_⟩
  intro ν
  refine ⟨horder.1, horder.2, ρ, hρ, hρ1, ?_⟩
  intro Knot disk S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hM hN hFlat hFrames h Z value further D Ω htable «Π₀» V path γ ε C M L B hsel
    P b hP hγ hb hγ8 hbν z a y F W H f htrace hH hfread hY d κ Q T
  rcases halt S hν hG hM hN hFlat hFrames Z value further D Ω htable «Π₀» V path γ ε C M L B
      hsel P b hP hγ hb z a y F W H f htrace hH hfread hY with
    htight | ⟨η, δ, hη, hδ, hescape⟩
  · exact Or.inl htight
  right
  obtain ⟨δ₀, hδ₀, hchoose⟩ := hgap δ hδ
  obtain ⟨ζ₀, hζ₀, hsep⟩ := hchoose C (fun e => (hsel e).2.1)
  refine ⟨η, δ₀, ζ₀, hη, hδ₀, hζ₀, ?_⟩
  intro R₀ ζ hζ hζle N
  obtain ⟨j, t, ht, htR, ht₂, htail, n, Aₙ, R, hn, hA, hslices, A₀, hboth, herr, hupper, hshift⟩ :=
    hescape R₀ ζ hζ N
  refine ⟨j, t, ht, htR, ht₂, htail, n, Aₙ, R, hn, hA, hslices, A₀, ?_⟩
  intro Zt U Γ
  refine ⟨hboth, herr, hupper, ?_⟩
  exact hsep P γ ‖b‖ (‖f j‖^2 / 2) hP hγ8 hbν (hY j) ζ
    (Γ true - Γ false) hζ hζle hupper hshift

end KnotHolonomy.ProofExecution20261113.OriginalActualEscapeAtOneAdmissibleOrderAvoidsAllIntegerCoverShifts

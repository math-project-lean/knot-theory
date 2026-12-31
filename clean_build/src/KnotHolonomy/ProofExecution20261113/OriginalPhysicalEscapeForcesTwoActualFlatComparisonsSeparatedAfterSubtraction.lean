import KnotHolonomy.ProofExecution20261113.OriginalTwoActualBoundaryDifferencesApproximateThePhysicalTailWithExplicitError
import KnotHolonomy.ProofExecution20261113.OriginalClosedTracesEitherHaveUniformlySmallTailsOrSeparatedActualSmoothCuts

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalEscapeForcesTwoActualFlatComparisonsSeparatedAfterSubtraction

universe u

theorem an_actual_failure_of_tightness_forces_separated_genuine_flat_comparisons_at_arbitrarily_small_slices :
  ∀ (m : ℕ) (hm : 2 ≤ m) (r : ParameterInterval m) (ha : r ∈ spectralParameters m),
    let x : SourceSpectralPoint := ⟨m, hm, r, ha⟩
    let freq : ℝ := r
    freq = 2 / (21 * (m : ℝ)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ}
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
      ∀ (P : ℕ) (b : Coefficients), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ ρ → ‖b‖ ≤ ρ →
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
      ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ R₀ ζ : ℝ, 0 < ζ → ∀ N : ℕ,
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
              ∀ σ k l : ℤ, |σ| ≤ 1 →
                δ ≤ |Γ true - Γ false - 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * freq * (l : ℝ))| := by
  classical
  intro m hm r ha x freq hω
  obtain ⟨ρ,hρ,hρ1,halt⟩ :=
    the_actual_physical_escape_alternative_has_a_uniform_gap_after_both_true_comparison_integrals
      m hm r ha hω
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro Knot disk ν S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hM hN hFlat hFrames h Z value further D Ω htable «Π₀» V path γ ε C M L B hsel
    P b hP hγ hb z a y F W H f htrace hH hf hY d κ Q T
  rcases halt S hν hG hM hN hFlat hFrames Z value further D Ω htable «Π₀» V path γ ε C M L B
      hsel P b hP hγ hb z a y F W H f htrace hH hf hY with
    htight | ⟨c,hc,η,δ,hη,hδ,hescape⟩
  · exact Or.inl htight
  right
  refine ⟨η,δ,hη,hδ,?_⟩
  intro R₀ ζ hζ N
  obtain ⟨j,t,ht,htR,ht₂,htail,n,Aₙ,R,hn,hA,hslices,_,hclose,hE,hsep⟩ :=
    hescape R₀ ζ hζ N
  choose A₀ h₀ using fun e : Bool => (hE e).2.2.2.2.2.2
  refine ⟨j,t,ht,htR,ht₂,htail,n,Aₙ,R,hn,hA,hslices,A₀,?_⟩
  intro Zt U Γ
  let E := fun e : Bool => ∫ y, d (F j n) (c e (endTimeCylinder Knot e (t,y))).val
    ∂endBaseVolume Knot ν e
  have hraw (e : Bool) : |U e (A₀ e)| ≤ (8/3 : ℝ) * C e * E e :=
    (h₀ e).2.2.2.2.2.2.2
  have hsmall (e : Bool) : |U e (A₀ e)| ≤ (8/3 : ℝ) * C e * ζ :=
    (hraw e).trans (mul_le_mul_of_nonneg_left (hE e).2.1.le
      (mul_nonneg (by norm_num) (hsel e).2.1))
  have hgap := hsep (fun e => U e (A₀ e)) hraw
  obtain ⟨_,_,_,hcompare⟩ :=
    the_same_smooth_restriction_compared_with_both_reference_pairs_approximates_the_true_tail
      S hν hG hM hN hFlat hFrames c hc Z value further D Ω htable «Π₀» V path γ ε C M L B hsel
      b (z j) (a j) (y j) (F j) (W j) (htrace j) (H j) (hH j) (f j) (hf j)
      (hγ.trans hρ1.le) n Aₙ R hA t ht
  obtain ⟨hΓ,herr,hupper⟩ := hcompare ζ A₀ hclose hsmall
  refine ⟨?_,herr,hupper,?_⟩
  · intro e μ A Δ q J
    obtain ⟨_,he,_,_,hm,hs,_⟩ := hE e
    obtain ⟨hz,hgrad,hΔ,hq,hΔb,hqb,hJ,_⟩ := h₀ e
    exact ⟨hz,hgrad,hm,hΔ,hq,hs.trans_lt he,
      hΔb.trans (mul_le_mul_of_nonneg_left he.le (sq_nonneg _)),
      hqb.trans_lt he,hJ,hsmall e⟩
  · intro σ k l hσ
    rw [show Γ true - Γ false = _ from hΓ]
    exact hgap σ k l hσ

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalEscapeForcesTwoActualFlatComparisonsSeparatedAfterSubtraction

import KnotHolonomy.ProofExecution20261113.OriginalEscapeGapSurvivesSmoothApproximationAndBothFlatErrors
import KnotHolonomy.ProofExecution20261113.OriginalZeroTraceSelectsGenuineTwoEndChernCuts
import KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTracesHaveActualSmoothApproximationsOnBothChernCuts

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

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedTracesEitherHaveUniformlySmallTailsOrSeparatedActualSmoothCuts

universe u

theorem the_actual_physical_escape_alternative_has_a_uniform_gap_after_both_true_comparison_integrals :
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
      ∃ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
      let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
      ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ R₀ ζ : ℝ, 0 < ζ → ∀ N : ℕ,
      ∃ (j : ℕ) (t : ℝ) (ht : 1 < t), R₀ < t ∧ 2 < t ∧ η ≤ T j t ∧
        ∃ (n : ℕ) (Aₙ : ASDConfiguration.SmoothSU2Connection S.bundle)
                (R : EndRestrictionOutput S (coreConnection S (a j n))),
              N ≤ n ∧ sameNativeSmoothPrototype S (a j n) Aₙ (F j n) ∧
              sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B (a j n) R (F j n) (W j n) ∧
              let u := (a j n).val.val
              let J := fun q : NativeP S => metricOrientationSign S.completion q * ∑ i : Fin 4,
                ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) h q
                  (CovariantSobolev.metricFrame S.metricData.metric q i)) *
                    originalWeakNativeMetricTripleRead S u 0 (F j n) 0 (i.succAbove 0)
                      (i.succAbove 1) (i.succAbove 2) q
              let Φ := fun t => -(4 * Real.pi^2) * (slice J false t + slice J true t)
              Q (F j n) t = Φ t ∧ |Q (H j) t - Φ t| < ζ ∧
              let E := slice (d (F j n))
              (∀ e : Bool, 0 ≤ E e t ∧ E e t < ζ ∧ E e t < (ε e)^2 ∧
                Integrable (fun y => d (F j n) (pt e t y)) (endBaseVolume Knot ν e) ∧
                let A := R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
                let K := ASDGeometry.endKnot (K := Knot) e
                let μ := endBaseVolume Knot ν e
                MemLp (spatialRows ν A) 2 μ ∧
                (∫ y, ‖spatialRows ν A y‖^2 ∂μ) ≤ E e t ∧
                (
                  ∃ A₀ : SmoothConnection K,
                  let δ := fun y => formRows ν A y - formRows ν A₀ y
                  let q := quadraticRows ν A A₀
                  let J := fun y => inner ℝ (δ y) (spatialRows ν A y - (1/3 : ℝ) • q y)
                  (∀ y, spatialRows ν A₀ y = 0) ∧
                  (∀ y, formRows ν ((V e).gradient (path e t) A₀) y = 0) ∧
                  MemLp δ 2 μ ∧ MemLp q 2 μ ∧
                  (∫ y, ‖δ y‖^2 ∂μ) ≤ (2 * C e)^2 * E e t ∧
                  (∫ y, ‖q y‖^2 ∂μ) ≤ E e t ∧
                  Integrable J μ ∧ |∫ y, J y ∂μ| ≤ (8/3 : ℝ) * C e * E e t)) ∧
              ∀ (D : Bool → ℝ), (∀ e, |D e| ≤ (8/3 : ℝ) * C e * E e t) →
                ∀ σ k l : ℤ, |σ| ≤ 1 →
                  δ ≤ |(Φ t - (D true - D false)) - 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * freq * (l : ℝ))| := by
  intro m hm r ha x freq hω
  obtain ⟨ρ,hρ,hρ1,hgap⟩ :=
    the_same_spectral_tolerance_separates_arbitrarily_remote_approximations_after_both_flat_errors
      m hm r ha hω
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro Knot disk ν S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hM hN hFlat hFrames h Z value further D Ω htable «Π₀» V path γ ε C M L B hsel
    P b hP hγ hb z a y F W H f htrace hH hf hY d κ Q T
  obtain ⟨c,hc,_,_,hcuts⟩ :=
    the_same_actual_closed_zero_trace_reads_both_true_small_slices_and_their_signed_current
      S hν hG hM hN hFlat hFrames
  let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
  let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
  let Y := fun j => ‖f j‖^2 / 2
  let QH := fun j => Q (H j)
  let BH := fun j => slice (d (H j))
  let G : ℕ → ℝ → Prop := fun j t =>
      ∀ ht : 1 < t,
            ∀ (ξ : ℝ), 0 < ξ → ∀ N : ℕ,
              ∃ (n : ℕ) (Aₙ : ASDConfiguration.SmoothSU2Connection S.bundle)
                (R : EndRestrictionOutput S (coreConnection S (a j n))),
              N ≤ n ∧ sameNativeSmoothPrototype S (a j n) Aₙ (F j n) ∧
              sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B (a j n) R (F j n) (W j n) ∧
              let u := (a j n).val.val
              let J := fun q : NativeP S => metricOrientationSign S.completion q * ∑ i : Fin 4,
                ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) h q
                  (CovariantSobolev.metricFrame S.metricData.metric q i)) *
                    originalWeakNativeMetricTripleRead S u 0 (F j n) 0 (i.succAbove 0)
                      (i.succAbove 1) (i.succAbove 2) q
              let Φ := fun t => -(4 * Real.pi^2) * (slice J false t + slice J true t)
              Q (F j n) t = Φ t ∧ |Q (H j) t - Φ t| < ξ ∧
              let E := slice (d (F j n))
              ∀ e : Bool, 0 ≤ E e t ∧ E e t < slice (d (H j)) e t + ξ ∧
                Integrable (fun y => d (F j n) (pt e t y)) (endBaseVolume Knot ν e) ∧
                let A := R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
                let K := ASDGeometry.endKnot (K := Knot) e
                let μ := endBaseVolume Knot ν e
                MemLp (spatialRows ν A) 2 μ ∧
                (∫ y, ‖spatialRows ν A y‖^2 ∂μ) ≤ E e t ∧
                (E e t < (ε e)^2 →
                  ∃ A₀ : SmoothConnection K,
                  let δ := fun y => formRows ν A y - formRows ν A₀ y
                  let q := quadraticRows ν A A₀
                  let J := fun y => inner ℝ (δ y) (spatialRows ν A y - (1/3 : ℝ) • q y)
                  (∀ y, spatialRows ν A₀ y = 0) ∧
                  (∀ y, formRows ν ((V e).gradient (path e t) A₀) y = 0) ∧
                  MemLp δ 2 μ ∧ MemLp q 2 μ ∧
                  (∫ y, ‖δ y‖^2 ∂μ) ≤ (2 * C e)^2 * E e t ∧
                  (∫ y, ‖q y‖^2 ∂μ) ≤ E e t ∧
                  Integrable J μ ∧ |∫ y, J y ∂μ| ≤ (8/3 : ℝ) * C e * E e t)
  have hgood (j : ℕ) : ∀ᵐ t : ℝ, 2 < t → G j t :=
    the_original_closed_trace_has_arbitrarily_late_smooth_approximations_at_the_same_two_end_cuts
      S hν hG hM hN hFlat hFrames c hc «Π₀» V path γ ε C M L B Ω hsel b
      (z j) (a j) (y j) (F j) (W j) (htrace j) (H j) (hH j)
  have hdata (j : ℕ) :
      Antitone (T j) ∧
      (∀ t, 2 ≤ t → 0 ≤ T j t ∧ (1 - γ^2) * T j t ≤ QH j t ∧
        QH j t ≤ T j t ∧ T j t ≤ Y j) ∧
      ∀ s θ, 2 ≤ s → 0 < θ → T j s - T j (s+1) ≤ θ →
        ∃ t ∈ Ioo s (s+1), G j t ∧ (∀ e, 0 ≤ BH j e t ∧ BH j e t ≤ 2 * θ) := by
    obtain ⟨_,_,_,_,hanti,_,hbound,hdrop⟩ :=
      hcuts Z value further D Ω htable «Π₀» V path γ ε C M L B hsel b
        (z j) (a j) (y j) (F j) (W j) (htrace j) (H j) (hH j)
    refine ⟨hanti,fun t ht => hbound (f j) (hf j) t (lt_of_lt_of_le (by norm_num) ht),?_⟩
    intro s θ hs hθ hd
    obtain ⟨t,ht,hg,_,he⟩ := hdrop (G j) (hgood j) s θ hs hθ hd
    exact ⟨t,ht,hg,he⟩
  have hb' : |‖b‖| ≤ ρ := by rwa [abs_of_nonneg (norm_nonneg b)]
  rcases hgap P γ ‖b‖ hP hγ hb' Y T QH BH G hY
    (fun j => (hdata j).1) (fun j => (hdata j).2.1) (fun j => (hdata j).2.2)
    ε C (fun e => ⟨(hsel e).1,(hsel e).2.1⟩) with
    htight | ⟨η,δ,hη,hδ,hescape⟩
  · exact Or.inl htight
  right
  refine ⟨c,hc,η,δ,hη,hδ,?_⟩
  intro R₀ ζ hζ N
  obtain ⟨j,t,τ,htR,ht₂,hg,htail,hτ,hstable⟩ := hescape R₀ ζ hζ
  have ht : 1 < t := lt_trans (by norm_num) ht₂
  obtain ⟨n,Aₙ,R,hn,hA,hslices,hΦ,hclose,hE⟩ :=
    hg ht (min τ ζ) (lt_min hτ hζ) N
  refine ⟨j,t,ht,htR,ht₂,htail,n,Aₙ,R,hn,hA,hslices,?_⟩
  intro u J Φ
  refine ⟨hΦ,hclose.trans_le (min_le_right _ _),?_⟩
  intro E
  obtain ⟨hsmall,hsep⟩ := hstable (Φ t) (fun e => E e t)
    (hclose.trans_le (min_le_left _ _)) (fun e => ⟨(hE e).1,
      (hE e).2.1.trans_le (add_le_add le_rfl (min_le_left τ ζ))⟩)
  refine ⟨?_,hsep⟩
  intro e
  obtain ⟨he,_,hi,hm,hle,hcomp⟩ := hE e
  exact ⟨he,(hsmall e).1,(hsmall e).2,hi,hm,hle,hcomp (hsmall e).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalClosedTracesEitherHaveUniformlySmallTailsOrSeparatedActualSmoothCuts

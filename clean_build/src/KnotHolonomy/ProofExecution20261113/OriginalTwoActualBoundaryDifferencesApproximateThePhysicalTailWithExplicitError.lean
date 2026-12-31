import KnotHolonomy.ProofExecution20261113.OriginalSignedCutIsTheDifferenceOfTheTwoActualBoundaryIntegrals
import KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTraceHasItsRelativeChargeBoundOnEveryPhysicalTail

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
open OriginalSignedCutIsTheDifferenceOfTheTwoActualBoundaryIntegrals
open OriginalClosedZeroTraceHasItsRelativeChargeBoundOnEveryPhysicalTail
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoActualBoundaryDifferencesApproximateThePhysicalTailWithExplicitError

universe u

private theorem signed_error (X Y a b Q E ζ c d : ℝ)
    (hq : 0 ≤ Q) (he : Q ≤ E) (hz : |Q - (X - Y)| < ζ)
    (ha : |a| ≤ (8 / 3 : ℝ) * c * ζ) (hb : |b| ≤ (8 / 3 : ℝ) * d * ζ) :
    (X - a) - (Y - b) = X - Y - (a - b) ∧
    |(X - a) - (Y - b) - Q| < (1 + (8 / 3 : ℝ) * (c + d)) * ζ ∧
    |(X - a) - (Y - b)| < E + (1 + (8 / 3 : ℝ) * (c + d)) * ζ := by
  have herr : |(X - a) - (Y - b) - Q| < (1 + (8 / 3 : ℝ) * (c + d)) * ζ := by
    calc
      _ = |(Q - (X - Y)) + (a + -b)| := by
        rw [← abs_neg ((X - a) - (Y - b) - Q)]
        congr 1
        ring
      _ ≤ |Q - (X - Y)| + (|a| + |b|) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        simpa only [abs_neg] using abs_add_le a (-b)
      _ < ζ + (8 / 3 * c * ζ + 8 / 3 * d * ζ) :=
        add_lt_add_of_lt_of_le hz (add_le_add ha hb)
      _ = _ := by ring
  refine ⟨by ring, herr, ?_⟩
  calc
    _ = |Q + ((X - a) - (Y - b) - Q)| := by rw [add_comm Q, sub_add_cancel]
    _ ≤ |Q| + |(X - a) - (Y - b) - Q| := abs_add_le _ _
    _ < _ := add_lt_add_of_le_of_lt ((abs_of_nonneg hq).le.trans he) herr

theorem the_same_smooth_restriction_compared_with_both_reference_pairs_approximates_the_true_tail :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
      let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
      ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω →
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
      smallSelection γ path ε C M L B →
      ∀ (b : Coefficients) (x : S.Configuration) (a : ℕ → ActualCore S)
      (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
      actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
      ∀ H : ASDClosedGraph.TwoForm S.bundle, sameNativeWeakCurvature S x H →
        ∀ (f : PhysicalBodyRead S), ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S H) →
        |γ| ≤ 1 →
        ∀ (n : ℕ) (Aₙ : ASDConfiguration.SmoothSU2Connection S.bundle)
          (R : EndRestrictionOutput S (coreConnection S (a n))),
          sameNativeSmoothPrototype S (a n) Aₙ (F n) →
          ∀ (t : ℝ) (ht : 1 < t),
          let u := (a n).val.val
          let J := fun q : NativeP S => metricOrientationSign S.completion q * ∑ i : Fin 4,
            ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) h q
              (CovariantSobolev.metricFrame S.metricData.metric q i)) *
                originalWeakNativeMetricTripleRead S u 0 (F n) 0 (i.succAbove 0)
                  (i.succAbove 1) (i.succAbove 2) q
          let Φ := fun t => -(4 * Real.pi^2) * (slice J false t + slice J true t)
          let Q := 4 * Real.pi^2 * (∫ q in {q | t ≤ h q},
            ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric H q ∂S.measure)
          let Zt := fun e => R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
          let U := fun (e : Bool) (B₀ : SmoothConnection (ASDGeometry.endKnot (K := Knot) e)) =>
            ∫ y, inner ℝ (formRows ν (Zt e) y - formRows ν B₀ y)
              (spatialRows ν (Zt e) y - (1/3 : ℝ) • quadraticRows ν (Zt e) B₀ y)
              ∂endBaseVolume Knot ν e
          Φ t = U true (S.boundary true) - U false (S.boundary false) ∧
          0 ≤ Q ∧ Q ≤ ‖f‖^2 / 2 ∧
          ∀ (ζ : ℝ) (A₀ : ∀ e, SmoothConnection (ASDGeometry.endKnot (K := Knot) e)),
          |Q - Φ t| < ζ →
          (∀ e, |U e (A₀ e)| ≤ (8/3 : ℝ) * C e * ζ) →
          let Γ := fun e => U e (S.boundary e) - U e (A₀ e)
          Γ true - Γ false = Φ t - (U true (A₀ true) - U false (A₀ false)) ∧
          |Γ true - Γ false - Q| < ((1 : ℝ) + (8/3 : ℝ) * (C true + C false)) * ζ ∧
          |Γ true - Γ false| < ‖f‖^2 / 2 + ((1 : ℝ) + (8/3 : ℝ) * (C true + C false)) * ζ := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hS _hMeasured hflat hbound hframes h c hc pt slice
    Z value further D Ω htable «Π₀» V path γ ε C M L B hsel
    b x a y F W htrace H hH f hf hγ n Aₙ R hA t ht u J Φ Q Zt U
  have hcut : Φ t = U true (S.boundary true) - U false (S.boundary false) :=
    (the_actual_signed_smooth_cut_is_the_outgoing_integral_minus_the_incoming_integral
      S hν hS hflat hbound hframes c hc (a n) Aₙ (F n) hA R t ht).2
  obtain ⟨hT, hlo, hhi, hE⟩ :=
    (the_actual_closed_zero_trace_loses_no_interior_error_on_any_true_end_tail
      S hν hS hflat hbound hframes Z value further D Ω htable «Π₀» V path γ ε C M L B hsel
      b x a y F W htrace H hH).2.2 f hf t ht
  have hQ : 0 ≤ Q :=
    (mul_nonneg (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one γ).mpr hγ)) hT).trans hlo
  have hupper : Q ≤ ‖f‖^2 / 2 := hhi.trans hE
  refine ⟨hcut, hQ, hupper, ?_⟩
  intro ζ A₀ hz hU Γ
  rw [hcut] at hz ⊢
  exact signed_error (U true (S.boundary true)) (U false (S.boundary false))
    (U true (A₀ true)) (U false (A₀ false)) Q (‖f‖^2 / 2) ζ (C true) (C false)
    hQ hupper hz (hU true) (hU false)

end KnotHolonomy.ProofExecution20261113.OriginalTwoActualBoundaryDifferencesApproximateThePhysicalTailWithExplicitError

import KnotHolonomy.ProofExecution20261113.OriginalOneTightPhysicalEscapeHasGeometricDecayAndAllCubicMoments
import KnotHolonomy.ProofExecution20261113.OriginalOneActualTraceSampleSuppliesEverySignedBandTest

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency.types false
open OriginalOneTightPhysicalEscapeHasGeometricDecayAndAllCubicMoments
open OriginalHeightSlabsDisintegrateInTheTwoActualUncutEndCoordinates
open private read_closed_tail from KnotHolonomy.ProofExecution20261113.OriginalOneActualTraceSampleSuppliesEverySignedBandTest

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalApproximationHasTheWholeCubicEndCost

universe u

theorem the_same_physical_approximation_has_the_whole_cubic_end_cost :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S X value further D Ω →
        ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
          P.CutoffConditions → (∀ e, P.fixed e = 0) →
          ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
            (∀ e, 0 < ε e) → (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
            ∀ phase : ℝ,
            (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e))
              (Γ : Bool → ℝ),
              (∀ e : Bool,
                let k := ASDGeometry.endKnot (K := K) e
                let μ := endBaseVolume K ν e
                let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
                let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
                MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
                Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
                ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
                  ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
            ∀ (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
              (z : ℕ → ℕ → EquationSpace S)
              (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
              (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
              let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
              (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B Ω b
                (x j) (a j) (z j) (F j) (W j)) →
              (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
              let h := fun p : NativeP S => actualCompletedHeight disk p.val
              let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
                ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
              let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
              (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
              ∃ R₀ D₀ : ℝ, 3 ≤ R₀ ∧ 0 < D₀ ∧
                ∀ (j : ℕ) (f : ASDClosedGraph.TwoForm S.bundle) (δ : ℝ),
                  0 ≤ δ → Integrable (d f) S.measure →
                  (∀ E : Set (NativeP S),
                    |(∫ p in E, d f p ∂S.measure) - (∫ p in E, d (H j) p ∂S.measure)| ≤ δ) →
                  let D := fun e (s : ℝ) =>
                    ∫ y, d f (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => D false s + D true s
                  (∀ t, 0 ≤ cost t) ∧
                  (∀ s : ℝ, 3 ≤ s → (∫ t in Ioc s (s + 1), cost t) ≤ T j s + δ) ∧
                  ∀ a : ℝ, R₀ ≤ a → ∀ N : ℕ,
                    IntegrableOn cost (Ioc a (a + (N : ℝ) + 1)) ∧
                    (∫ t in Ioc a (a + (N : ℝ) + 1), (1 + t - a) ^ 3 * cost t) ≤
                      D₀ * T j a + ((N : ℝ) + 2) ^ 4 * δ := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
    P V hcP hf γ ε C M L B b hε hC hM phase hLattice x a z F W H path
    htrace hweak h d T htight
  obtain ⟨_, _, R₀, D₀, hR, hD, hT, hm⟩ :=
    one_tight_physical_escape_has_geometric_decay_and_all_cubic_moments
      S hν hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
      P V hcP hf γ ε C M L B b hε hC hM phase hLattice x a z F W H htrace hweak htight
  -- Identify the supplied coordinates once, independently of the approximation.
  obtain ⟨c₀, hc₀, _, _, hpush⟩ :=
    the_original_physical_height_tests_disintegrate_on_the_two_actual_uncut_ends S hG
  have heq : c₀ = c := by
    funext e
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact ((hc₀ e).1 x).trans ((hc e).1 x).symm
  subst c₀
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  have hcont : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  refine ⟨R₀, D₀, hR, hD, ?_⟩
  intro j f δ hδ hi hclose rows cost
  have hn (e : Bool) (t : ℝ) : 0 ≤ rows e t :=
    integral_nonneg fun y =>
      div_nonneg (sq_nonneg ‖readOriginalFullCurvature S f
        (c e (endTimeCylinder K e (t,y))).val‖) (by norm_num)
  have hc₀' (t : ℝ) : 0 ≤ cost t := add_nonneg (hn false t) (hn true t)
  have hray := read_closed_tail S.measure h (d f) rows hcont.measurable hi (hpush (d f))
  -- Compare with one physical closed ray, so the error is charged only once.
  have hband (s : ℝ) (hs : 3 ≤ s) :
      (∫ t in Ioc s (s + 1), cost t) ≤ T j s + δ := by
    obtain ⟨hint, hread⟩ := hray s (lt_of_lt_of_le (by norm_num) hs)
    have hsub : Ioc s (s + 1) ⊆ Ici s := fun _ ht => ht.1.le
    calc
      _ ≤ ∫ t in Ici s, cost t :=
        setIntegral_mono_set (show IntegrableOn cost (Ici s) from hint)
          (Eventually.of_forall hc₀') hsub.eventuallyLE
      _ = ∫ p in {p | s ≤ h p}, d f p ∂S.measure := hread.symm
      _ ≤ δ + T j s := sub_le_iff_le_add.mp (abs_le.mp (hclose {p | s ≤ h p})).2
      _ = _ := add_comm _ _
  refine ⟨hc₀', hband, ?_⟩
  intro r hr N
  have hr₃ := hR.trans hr
  have hint : IntegrableOn cost (Ici r) :=
    (hray r (lt_of_lt_of_le (by norm_num) hr₃)).1
  have hwindow : IntegrableOn cost (Ioc r (r + (N : ℝ) + 1)) :=
    hint.mono_set (fun _ ht => ht.1.le)
  have hunit (i : ℕ) (_hi : i ≤ N) :
      (∫ t in Ioc (r + (i : ℝ)) (r + (i : ℝ) + 1), cost t) ≤
        T j (r + (i : ℝ)) + δ :=
    hband _ (hr₃.trans (le_add_of_nonneg_right (Nat.cast_nonneg i)))
  exact ⟨hwindow, ((hm j).2 r hr (hT j r) N δ hδ cost hwindow
    (Eventually.of_forall hc₀') hunit).1⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S X value further D Ω →
        ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
          P.CutoffConditions → (∀ e, P.fixed e = 0) →
          ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
            (∀ e, 0 < ε e) → (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
            ∀ phase : ℝ,
            (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e))
              (Γ : Bool → ℝ),
              (∀ e : Bool,
                let k := ASDGeometry.endKnot (K := K) e
                let μ := endBaseVolume K ν e
                let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
                let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
                MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
                Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
                ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
                  ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
            ∀ (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
              (z : ℕ → ℕ → EquationSpace S)
              (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
              (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
              let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
              (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B Ω b
                (x j) (a j) (z j) (F j) (W j)) →
              (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
              let h := fun p : NativeP S => actualCompletedHeight disk p.val
              let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
                ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
              let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
              (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
              ∃ R₀ D₀ : ℝ, 3 ≤ R₀ ∧ 0 < D₀ ∧
                ∀ (j : ℕ) (f : ASDClosedGraph.TwoForm S.bundle) (δ : ℝ),
                  0 ≤ δ → Integrable (d f) S.measure →
                  (∀ E : Set (NativeP S),
                    |(∫ p in E, d f p ∂S.measure) - (∫ p in E, d (H j) p ∂S.measure)| ≤ δ) →
                  let D := fun e (s : ℝ) =>
                    ∫ y, d f (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => D false s + D true s
                  (∀ t, 0 ≤ cost t) ∧
                  (∀ s : ℝ, 3 ≤ s → (∫ t in Ioc s (s + 1), cost t) ≤ T j s + δ) ∧
                  ∀ a : ℝ, R₀ ≤ a → ∀ N : ℕ,
                    IntegrableOn cost (Ioc a (a + (N : ℝ) + 1)) ∧
                    (∫ t in Ioc a (a + (N : ℝ) + 1), (1 + t - a) ^ 3 * cost t) ≤
                      D₀ * T j a + ((N : ℝ) + 2) ^ 4 * δ := the_same_physical_approximation_has_the_whole_cubic_end_cost.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalApproximationHasTheWholeCubicEndCost

import KnotHolonomy.ProofExecution20261113.OriginalTheSameFarBandHasItsTwoActualLimitsAndOneError
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualSlabSelectsOneChargeCompatibleWitness
import KnotHolonomy.ProofExecution20261113.OriginalOneActualCutControlsTheCubicMomentAndEveryLastWindow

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
open OriginalTheSameFarBandHasItsTwoActualLimitsAndOneError
open OriginalEveryActualSlabSelectsOneChargeCompatibleWitness
open OriginalOneActualCutControlsTheCubicMomentAndEveryLastWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTightPhysicalEscapeHasGeometricDecayAndAllCubicMoments

universe u

theorem one_tight_physical_escape_has_geometric_decay_and_all_cubic_moments :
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
              let K₀ := 1 + 8 / 3 * (C true + C false)
              let q := K₀ / (1 + K₀)
              0 < q ∧ q < 1 ∧ ∃ R₀ D₀ : ℝ, 3 ≤ R₀ ∧ 0 < D₀ ∧
                (∀ j t, 0 ≤ T j t) ∧
                ∀ j, (∀ r ≥ R₀, T j (r + 1) ≤ q * T j r) ∧
                  ∀ a ≥ R₀, 0 ≤ T j a → ∀ (N : ℕ) (e : ℝ), 0 ≤ e → ∀ F : ℝ → ℝ,
                    IntegrableOn F (Ioc a (a + (N : ℝ) + 1)) →
                    (∀ᵐ t ∂volume.restrict (Ioc a (a + (N : ℝ) + 1)), 0 ≤ F t) →
                    (∀ i : ℕ, i ≤ N →
                      (∫ t in Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1), F t) ≤ T j (a + (i : ℝ)) + e) →
                    (∫ t in Ioc a (a + (N : ℝ) + 1), (1 + t - a) ^ 3 * F t) ≤
                      D₀ * T j a + ((N : ℝ) + 2) ^ 4 * e ∧
                    ((N : ℝ) + 2) ^ 2 * (T j (a + (N : ℝ)) + e) ≤
                      D₀ * T j a + ((N : ℝ) + 2) ^ 2 * e := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
    P V hcP hf γ ε C M L B b hε hC hM phase hLattice x a z F W H path
    htrace hweak h d T htight K₀ q
  -- Choose the threshold before the sequence index and before the cut.
  obtain ⟨hq, hq', θ, hθ, D₀, hD₀, hfamily⟩ :=
    one_actual_cut_controls_the_cubic_moment_and_every_last_window.{0}
      ν hν phase C ε hC hε
  obtain ⟨R, hR, hsmall⟩ := htight θ hθ
  let R₀ := max R 3
  have hthree : 3 ≤ R₀ := le_max_right _ _
  have hstart : R ≤ R₀ := le_max_left _ _
  refine ⟨hq, hq', R₀, D₀, hthree, hD₀, ?_, ?_⟩
  · intro j t
    exact integral_nonneg fun p =>
      div_nonneg (sq_nonneg ‖readOriginalFullCurvature S (H j) p‖) (by norm_num)
  let _ : ∀ e, SFinite (endBaseVolume K ν e) := by
    intro e
    dsimp [endBaseVolume]
    infer_instance
  refine hfamily (Y := EndBase K) (endBaseVolume K ν) (E := Triples)
    T R₀ (hR.trans hstart) ?_
  intro j r hr
  have hr₃ := hthree.trans hr
  have hθr : T j r < θ := hsmall j r (hstart.trans hr)
  -- Both endpoint limits use the very same full-curvature approximants.
  let Tₙ := fun (n : ℕ) (s : ℝ) =>
    ∫ p in {p | s ≤ h p}, d (F j n) p ∂S.measure
  let Qₙ := fun (n : ℕ) (s : ℝ) => 4 * Real.pi^2 *
    (∫ p in {p | s ≤ h p},
      ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric (F j n) p ∂S.measure)
  let P₀ := fun n => ‖(z j n).val.ofLp 0‖^2
  obtain ⟨hP, hleft, hright, hev⟩ :=
    the_same_far_band_has_its_two_actual_limits_and_one_error
      S hν hG hNormal hFlat hFrames X value further D Ω htable P V hcP hf
      γ ε C M L B b (x j) (a j) (z j) (F j) (W j) (htrace j)
      (H j) (hweak j) r hr₃ θ hθ hθr
  refine ⟨Tₙ, Qₙ, P₀, hP, hleft, hright, ?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨hanti, hsigned, hnonneg, herror, henergy⟩ := hn
  -- No further extraction is needed. Use sample n from the endpoint limits.
  obtain ⟨f, rel, hi, hrows, hband, hcharge⟩ :=
    every_actual_slab_selects_one_charge_compatible_witness
      S hν hG hMeasured hNormal hFlat hFrames c hc P.family V path γ ε C M L B
      hC hM phase hLattice Ω b (x j) (a j) (z j) (F j) (W j) (htrace j) n r hr₃
  exact ⟨f, rel, hi, hrows, hanti, hsigned, hnonneg, herror, henergy, hband, hcharge⟩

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
              let K₀ := 1 + 8 / 3 * (C true + C false)
              let q := K₀ / (1 + K₀)
              0 < q ∧ q < 1 ∧ ∃ R₀ D₀ : ℝ, 3 ≤ R₀ ∧ 0 < D₀ ∧
                (∀ j t, 0 ≤ T j t) ∧
                ∀ j, (∀ r ≥ R₀, T j (r + 1) ≤ q * T j r) ∧
                  ∀ a ≥ R₀, 0 ≤ T j a → ∀ (N : ℕ) (e : ℝ), 0 ≤ e → ∀ F : ℝ → ℝ,
                    IntegrableOn F (Ioc a (a + (N : ℝ) + 1)) →
                    (∀ᵐ t ∂volume.restrict (Ioc a (a + (N : ℝ) + 1)), 0 ≤ F t) →
                    (∀ i : ℕ, i ≤ N →
                      (∫ t in Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1), F t) ≤ T j (a + (i : ℝ)) + e) →
                    (∫ t in Ioc a (a + (N : ℝ) + 1), (1 + t - a) ^ 3 * F t) ≤
                      D₀ * T j a + ((N : ℝ) + 2) ^ 4 * e ∧
                    ((N : ℝ) + 2) ^ 2 * (T j (a + (N : ℝ)) + e) ≤
                      D₀ * T j a + ((N : ℝ) + 2) ^ 2 * e := one_tight_physical_escape_has_geometric_decay_and_all_cubic_moments.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneTightPhysicalEscapeHasGeometricDecayAndAllCubicMoments

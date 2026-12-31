import KnotHolonomy.ProofExecution20261113.OriginalTheSameSamplePaysEveryRealProjectionBudgetOnBothEnds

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
open OriginalTheSameSamplePaysEveryRealProjectionBudgetOnBothEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRepeatedEndSamplesPayOneCommonSeamBound

universe u

theorem the_actual_repeated_end_samples_pay_one_common_seam_bound :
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
              ∀ c₀ : Bool → ℝ,
              ∀ N J : ℕ → ℕ, (∀ n, n ≤ N n) →
              (∀ n, ((N n : ℝ) + 2) ^ 4 * (1 / 2 : ℝ) ^ (J n) ≤ (1 / 2 : ℝ) ^ n) →
              ∀ (f : ℕ → ASDClosedGraph.TwoForm S.bundle) (y : ℕ → S.Configuration),
              let δ := fun n => (1 / 2 : ℝ) ^ (J n)
              (∀ n, dist (y n) (x n) ≤ δ n ∧ Integrable (d (f n)) S.measure ∧
                ∀ E : Set (NativeP S),
                  |(∫ p in E, d (f n) p ∂S.measure) -
                    (∫ p in E, d (H n) p ∂S.measure)| ≤ δ n) →
              ∃ R₀ D₀ : ℝ, 3 ≤ R₀ ∧ 0 < D₀ ∧
                let η := fun (n : ℕ) (a : ℝ) => D₀ * T n a + 16 * (1 / 2 : ℝ) ^ n
                let A := fun e => 3 + 4 * (2 * c₀ e) ^ 2
                let A₀ := 3 + 4 * (2 * c₀ false) ^ 2 + 4 * (2 * c₀ true) ^ 2
                let Emax := A₀ * (D₀ + 16)
                0 < Emax ∧
                (∀ α : ℕ → ℝ, Tendsto α atTop atTop →
                  (∀ᶠ n in atTop, α n ≤ (n : ℝ)) →
                  ∀ e, Tendsto (fun n => A e * η n (α n)) atTop (𝓝 0)) ∧
                ∀ (n : ℕ) (a : ℝ), R₀ ≤ a → a ≤ (n : ℝ) →
                  0 ≤ η n a ∧ (∀ e, A e * η n a ≤ Emax) ∧
                  let rows := fun e (s : ℝ) =>
                    ∫ y, d (f n) (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => rows false s + rows true s
                  let L₀ := a + (N n : ℝ)
                  (∀ t, 0 ≤ cost t) ∧
                  IntegrableOn cost (Ioc a (L₀ + 1)) ∧
                  (∀ s : ℝ, 3 ≤ s → (∫ t in Ioc s (s + 1), cost t) ≤ T n s + δ n) ∧
                  (∀ s : ℝ, s ≤ (N n : ℝ) → s ≤ L₀) ∧
                  (L₀ + 2) ^ 4 * δ n ≤ η n a ∧
                  (∫ t in Ioc a (L₀ + 1), (1 + t - a) ^ 3 * cost t) ≤ η n a ∧
                  dist (y n) (x n) ≤ 1 * δ n ∧ δ n ≤ 1 := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
    P V hcP hf γ ε C M L B b hε hC hM phase hLattice x a z F W H path
    htrace hweak h d T htight c₀ N J hnN hpay f y δ hsample
  obtain ⟨R₀, D₀, hR, hD, hE, hfixed, hsmall, hcost⟩ :=
    the_same_sample_pays_every_real_projection_budget_on_both_ends
      S hν hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
      P V hcP hf γ ε C M L B b hε hC hM phase hLattice x a z F W H htrace hweak htight c₀
  refine ⟨R₀, D₀, hR, hD, ?_⟩
  intro η A A₀ Emax
  refine ⟨hE, ?_, ?_⟩
  · intro α hα hαn e
    apply Metric.tendsto_nhds.mpr
    intro ε₁ hε₁
    obtain ⟨r, hr, htail⟩ := hsmall ε₁ hε₁
    filter_upwards [hα.eventually (eventually_ge_atTop r), hαn] with n hrn han
    have hη : 0 ≤ η n (α n) := (hfixed n n (α n) (hr.trans hrn)).1
    have hA : 0 ≤ A e := by
      dsimp [A]
      positivity
    change dist (A e * η n (α n)) 0 < ε₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hA hη)]
    exact htail n n (α n) hrn han e
  · intro n s hs hsn
    obtain ⟨hη, hboth⟩ := hfixed n n s hs
    obtain ⟨hy, hi, hclose⟩ := hsample n
    have hδ : 0 ≤ δ n := by
      dsimp [δ]
      positivity
    exact ⟨hη, hboth, hcost n n (N n) s hs hsn (hnN n) (f n) (δ n) (y n)
      hδ (hpay n) hy hi hclose⟩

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
              ∀ c₀ : Bool → ℝ,
              ∀ N J : ℕ → ℕ, (∀ n, n ≤ N n) →
              (∀ n, ((N n : ℝ) + 2) ^ 4 * (1 / 2 : ℝ) ^ (J n) ≤ (1 / 2 : ℝ) ^ n) →
              ∀ (f : ℕ → ASDClosedGraph.TwoForm S.bundle) (y : ℕ → S.Configuration),
              let δ := fun n => (1 / 2 : ℝ) ^ (J n)
              (∀ n, dist (y n) (x n) ≤ δ n ∧ Integrable (d (f n)) S.measure ∧
                ∀ E : Set (NativeP S),
                  |(∫ p in E, d (f n) p ∂S.measure) -
                    (∫ p in E, d (H n) p ∂S.measure)| ≤ δ n) →
              ∃ R₀ D₀ : ℝ, 3 ≤ R₀ ∧ 0 < D₀ ∧
                let η := fun (n : ℕ) (a : ℝ) => D₀ * T n a + 16 * (1 / 2 : ℝ) ^ n
                let A := fun e => 3 + 4 * (2 * c₀ e) ^ 2
                let A₀ := 3 + 4 * (2 * c₀ false) ^ 2 + 4 * (2 * c₀ true) ^ 2
                let Emax := A₀ * (D₀ + 16)
                0 < Emax ∧
                (∀ α : ℕ → ℝ, Tendsto α atTop atTop →
                  (∀ᶠ n in atTop, α n ≤ (n : ℝ)) →
                  ∀ e, Tendsto (fun n => A e * η n (α n)) atTop (𝓝 0)) ∧
                ∀ (n : ℕ) (a : ℝ), R₀ ≤ a → a ≤ (n : ℝ) →
                  0 ≤ η n a ∧ (∀ e, A e * η n a ≤ Emax) ∧
                  let rows := fun e (s : ℝ) =>
                    ∫ y, d (f n) (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => rows false s + rows true s
                  let L₀ := a + (N n : ℝ)
                  (∀ t, 0 ≤ cost t) ∧
                  IntegrableOn cost (Ioc a (L₀ + 1)) ∧
                  (∀ s : ℝ, 3 ≤ s → (∫ t in Ioc s (s + 1), cost t) ≤ T n s + δ n) ∧
                  (∀ s : ℝ, s ≤ (N n : ℝ) → s ≤ L₀) ∧
                  (L₀ + 2) ^ 4 * δ n ≤ η n a ∧
                  (∫ t in Ioc a (L₀ + 1), (1 + t - a) ^ 3 * cost t) ≤ η n a ∧
                  dist (y n) (x n) ≤ 1 * δ n ∧ δ n ≤ 1 := the_actual_repeated_end_samples_pay_one_common_seam_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRepeatedEndSamplesPayOneCommonSeamBound

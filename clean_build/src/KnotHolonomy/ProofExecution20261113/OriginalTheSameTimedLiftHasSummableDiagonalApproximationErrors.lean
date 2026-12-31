import KnotHolonomy.ProofExecution20261113.OriginalTheActualTimedLiftSuppliesUniformlyTightClassifiedGaugeRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 680000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise ENNReal NNReal
open KnotHolonomy.Dots.Interface KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (Gauge act)
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261113
open OriginalFullPerturbedBodyHasItsActualEnergyControl

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheTimeTraceGapCostsOnlyTheSquareRootOfNativeEnergy
open OriginalOneOutgoingDiskSeparatesBothActualFlatGaugeOrbits

attribute [local instance] LieRing.ofAssociativeRing
set_option linter.style.haveILetI false

open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open OriginalASDDataToCoulombQuotient
open OriginalEveryRegionReadsItsActualSignedChargeAndEnergy
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open scoped BigOperators Bundle InnerProductSpace
open OriginalOneDiagonalOfActualCoresHasUniformlySmallFullCurvatureTails
open OriginalOneWindowControlsBothEndsInTheActualReferenceOrbits

open OriginalOneChosenCoreHasUniformSummableWindowsAtBothEnds
open OriginalTheActualTimedLiftSuppliesUniformlyTightClassifiedGaugeRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTimedLiftHasSummableDiagonalApproximationErrors

universe u

private theorem geometricErrors (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hb : ∀ j, v j < (1 / 2 : ℝ)^j) :
    Summable v ∧ ∀ n : ℕ, (∑' i, v (n+i)) ≤ 2 * (1 / 2 : ℝ)^n := by
  have hg : HasSum (fun i : ℕ => (1 / 2 : ℝ)^i) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) using 1
    norm_num
  refine ⟨Summable.of_nonneg_of_le hv (fun j => (hb j).le) hg.summable, ?_⟩
  intro n
  have hshift := hg.mul_left ((1 / 2 : ℝ)^n)
  have hle (i : ℕ) : v (n+i) ≤ (1 / 2 : ℝ)^n * (1 / 2 : ℝ)^i := by
    rw [← pow_add]
    exact (hb (n+i)).le
  have hs : Summable (fun i => v (n+i)) :=
    Summable.of_nonneg_of_le (fun i => hv (n+i)) hle hshift.summable
  exact (hs.tsum_le_tsum hle hshift.summable).trans_eq
    (hshift.tsum_eq.trans (mul_comm _ _))

/-- The same diagonal controls all three approximation errors by a
summable sequence with an explicit bound on every suffix. -/
theorem sameTimedLiftHasSummableDiagonalApproximationErrors :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      B true = R →
      ActualFlatNormalConvention S → S.BoundaryIsFlat →
      OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B₁ : Bool → ℝ)
        (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
        (y₀ : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
        (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
        (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
        (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B₁ Ω b
          (y₀ j) (a j) (z j) (F j) (W j)) →
        (∀ j, sameNativeWeakCurvature S (y₀ j) (H j)) →
        let δ := fun j : ℕ => (1 / 2 : ℝ)^j
        let density := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
          ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
        let h := fun q : NativeP S => actualCompletedHeight d q.val
        let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, density (H j) q ∂S.measure
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
        smallSelection γ path ε C M L B₁ →
        (∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
           actualTimedLift S «Π₀» V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
           let β := fun e (q : ℝ × EndBase K e) =>
             if ht : 1 < q.1 then
               formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                 formRows ν (B e).val q.2
             else 0
           let density := fun e (q : ℝ × EndBase K e) =>
             ‖readOriginalFullCurvature S (F j n) (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
           let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
               let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
               let μ := endBaseVolume K ν e;
               ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                     (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                     MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                     MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                     (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                       (2 * C e)^2 * ‖U‖^2 ∧
                     (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                       (fun A₁ =>
                       ∃ g : Gauge unknotRepresentative,
                         act g (B false).val = A₁.val)
                       (fun A₁ =>
                       ∃ (J : FlatConnection K)
                         (g : Gauge K),
                         (J = B true ∨ J = F₀) ∧
                           act g J.val = A₁.val) e A₀)
           let Good := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
               let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
               let μ := endBaseVolume K ν e;
               ∃ (G : Lp Triples 2 μ),
                 sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                 (∀ᵐ y₀ ∂μ,
                   let q := (c e (endTimeCylinder K e (t,y₀))).val;
                   ‖readOriginalFullCurvature S
                     (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                       (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                   ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                     ‖U y₀‖^2 + ‖T‖^2) ∧
                 MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                 (‖U‖ < ε e → Classified e t ht U);
           (∀ e : Bool, MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
             ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
               ∃ U, Good e t ht U) ∧
           (∀ w r : ℝ, 0 ≤ w → 1 ≤ r →
             let D := fun e (s : ℝ) =>
               ∫ y₀, density e (s,y₀) + w * ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
             ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
               ‖U‖^2 + w * (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e) ≤
                 ∫ s in Ioc r (r+1), D false s + D true s) ∧
           let D := fun e (s : ℝ) =>
             ∫ y₀, density e (s,y₀) + ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
           let cost := fun e (t : ℝ) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
             ‖U‖^2 + (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e);
           (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
             IntegrableOn (D e) (Ioi 1) volume ∧
             Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
           Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) ∧
           ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
             ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t,
               ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                 (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                   cost e t (U e) ≤ (∫ s in Ioc r (r+1), D false s + D true s) ∧
                   cost e t (U e) < η) ∧
                 cost false t (U false) + cost true t (U true) < η) →
        let Restriction := fun j n =>
          EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n))
        let Z := fun j n (R₁ : Restriction j n) =>
          actualTimedLift S «Π₀» V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n);
        let Good := (fun j n (R₁ : Restriction j n) =>
          let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
              let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
              let μ := endBaseVolume K ν e;
              ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                    (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                    MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                    MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                    (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                      (2 * C e)^2 * ‖U‖^2 ∧
                    (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                      (fun A₁ =>
                      ∃ g : Gauge unknotRepresentative,
                        act g (B false).val = A₁.val)
                      (fun A₁ =>
                      ∃ (J : FlatConnection K)
                        (g : Gauge K),
                        (J = B true ∨ J = F₀) ∧
                          act g J.val = A₁.val) e A₀);
          fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
              let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
              let μ := endBaseVolume K ν e;
              ∃ (G : Lp Triples 2 μ),
                sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                (∀ᵐ y₀ ∂μ,
                  let q := (c e (endTimeCylinder K e (t,y₀))).val;
                  ‖readOriginalFullCurvature S
                    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                      (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                  ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                    ‖U y₀‖^2 + ‖T‖^2) ∧
                MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                (‖U‖ < ε e → Classified e t ht U));
        ∃ (k : ℕ → ℕ) (raw : S.Configuration → PhysicalBodyRead S),
          let sample := fun j => actualCoreOf S (a j (k j));
          let f := fun j => F j (k j);
          let err := fun j => ∫ q, |density (f j) q - density (H j) q| ∂S.measure;
          (StrictMono k ∧ Continuous raw ∧
          (∀ y U, sameNativeWeakCurvature S y U →
            (fun q => raw y q) =ᵐ[S.measure] readOriginalFullCurvature S U) ∧
          (∀ P : ℕ → ℕ → Prop, (∀ j n, P j n) → ∀ j, P j (k j)) ∧
          (∀ P : ℕ → ℕ → Prop, (∀ᶠ j in atTop, ∀ n ≥ j, P j n) →
            ∀ᶠ j in atTop, P j (k j)) ∧
          (∀ j,
            fullCoreRows S «Π₀» V path γ ε C M L B₁ Ω b
              (a j (k j)) (z j (k j)) (f j) (W j (k j)) ∧
            (∃ A : ASDConfiguration.SmoothSU2Connection S.bundle,
              sameNativeSmoothPrototype S (a j (k j)) A (f j)) ∧
            sameNativeWeakCurvature S (sample j) (f j) ∧
            ((fun q => raw (sample j) q) =ᵐ[S.measure] readOriginalFullCurvature S (f j)) ∧
            ((fun q => raw (y₀ j) q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
            Integrable (density (H j)) S.measure ∧ Integrable (density (f j)) S.measure ∧
            dist (sample j) (y₀ j) < δ j ∧ dist (raw (sample j)) (raw (y₀ j)) < δ j ∧
            err j < δ j ∧
            ∀ D : Set (NativeP S),
              |(∫ q in D, density (f j) q ∂S.measure) -
                (∫ q in D, density (H j) q ∂S.measure)| < δ j) ∧
          (
            Tendsto (fun j => dist (sample j) (y₀ j)) atTop (𝓝 0) ∧
            Tendsto (fun j => dist (raw (sample j)) (raw (y₀ j))) atTop (𝓝 0) ∧
            Tendsto err atTop (𝓝 0) ∧
            ∀ D : ℕ → Set (NativeP S),
              Tendsto (fun j => |(∫ q in D j, density (f j) q ∂S.measure) -
                (∫ q in D j, density (H j) q ∂S.measure)|) atTop (𝓝 0)) ∧
          (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
            (∫ q in {q | t ≤ h q}, density (f j) q ∂S.measure) < η ∧
            ∀ D : Set (NativeP S), D ⊆ {q | t ≤ h q} →
              (∫⁻ q in D, (ENNReal.ofReal ‖readOriginalFullCurvature S (f j) q‖)^2
                ∂S.measure) < ENNReal.ofReal η) ∧
          ∃ E₀ : ℝ, 0 < E₀ ∧
          ∀ E : ℝ, 0 < E → E < E₀ →
          ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
          ∃ r : ℝ, 2 ≤ r ∧
          ∃ Q : ℝ → ℝ, (∀ ξ, 0 < ξ → r ≤ Q ξ) ∧
          let s := fun i : ℕ => r + (i : ℝ);
          ∃ (R₁ : ∀ j, Restriction j (k j))
            (t : ℕ → ℕ → ℝ) (ht : ∀ j i, 1 < t j i)
            (U : ℕ → ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e))
            (A₀ : ℕ → ℕ → ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
            (g : ℕ → ℕ → ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
            (a' : ℕ → ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
            (∀ j, Z j (k j) (R₁ j) ∧
              let R₁ := R₁ j
              let t := t j
              let ht := ht j
              let U := U j;
              let A₀ := A₀ j
              let g := g j
              let a' := a' j
              let f₀ := density (f j)
              let L₀ := ∫ q in {q : P | r ≤ h q}, f₀ q ∂S.measure
              let ρ := fun e (x : ℝ × EndBase K e) => f₀ (c e (endTimeCylinder K e x)).val
              let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
              let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
              let μ := patchedConeMeasure K (ν : ℝ)
              let rows := fun e (t : ℝ) (ht : 1 < t)
                  (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
                fun y => formRows ν (R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
                  formRows ν A₀.val y
              let Cost := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e))
                  (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
                MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
                (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2
              let Label := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
                  (A₀ J : FlatConnection K) (g : Gauge K) =>
                Cost true t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
              let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                  MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
                  MemLp (fun y => formRows ν A₀.val y - formRows ν (B e).val y) 2
                    (endBaseVolume K ν e) ∧
                  (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2 ∧
                  (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                    (fun A₁ => ∃ g : Gauge unknotRepresentative, act g (B false).val = A₁.val)
                    (fun A₁ => ∃ (J : FlatConnection K) (g : Gauge K),
                      (J = B true ∨ J = F₀) ∧ act g J.val = A₁.val) e A₀)
              let G := Good j (k j) R₁;
              (∀ i, t i ∈ Ioc (s i) (s i+1) ∧
                (∀ e, G e (t i) (ht i) (U i e) ∧ ‖U i e‖ < ε e ∧
                  Classified e (t i) (ht i) (U i e) ∧
                  ‖U i e‖^2 ≤ cost (s i) ∧ ‖U i e‖^2 ≤ η) ∧
                (∀ e, act (g i e) (B e).val = (A₀ i e).val ∧
                  Cost e (t i) (ht i) (U i e) (A₀ i e) ∧
                  MemLp (fun y => formRows ν (A₀ i e).val y - formRows ν (B e).val y) 2
                    (endBaseVolume K ν e) ∧
                  (∀ᵐ y ∂endBaseVolume K ν e, a' i e y = rows e (t i) (ht i) (A₀ i e) y) ∧
                  ‖a' i e‖^2 = (∫ y, ‖rows e (t i) (ht i) (A₀ i e) y‖^2 ∂endBaseVolume K ν e) ∧
                  ‖a' i e‖ ≤ 2 * C e * ‖U i e‖ ∧
                  ‖a' i e‖^2 ≤ (2 * C e)^2 * ‖U i e‖^2) ∧
                (∃ J, Label (t i) (ht i) (U i true) (A₀ i true) J (g i true) ∧ J = R ∧
                  act (g i true) R.val = (A₀ i true).val) ∧
                ‖a' i true‖ ≤ Real.sqrt E) ∧
              ∀ e : Bool,
                Summable (fun i => ‖U i e‖^2) ∧
                (∑' i, ‖U i e‖^2) ≤ 2 * L₀ ∧
                Summable (fun i => ‖a' i e‖^2) ∧
                (∑' i, ‖a' i e‖^2) ≤ (2 * C e)^2 * (2 * L₀) ∧
                ∀ n : ℕ,
                  let Lₙ := ∫ q in {q : P | s n ≤ actualCompletedHeight d q.val}, f₀ q ∂S.measure;
                  Summable (fun i => ‖U (n+i) e‖^2) ∧
                  (∑' i, ‖U (n+i) e‖^2) ≤ 2 * Lₙ ∧
                  Summable (fun i => ‖a' (n+i) e‖^2) ∧
                  (∑' i, ‖a' (n+i) e‖^2) ≤ (2 * C e)^2 * (2 * Lₙ) ∧
                  ∀ ξ : ℝ, 0 < ξ → Q ξ ≤ s n →
                    (∑' i, ‖U (n+i) e‖^2) < ξ ∧
                    (∑' i, ‖a' (n+i) e‖^2) < ξ) ∧
            ∀ ξ : ℝ, 0 < ξ → ∃ n : ℕ, ∀ j m : ℕ, n ≤ m → ∀ e : Bool,
              (∑' i, ‖U j (m+i) e‖^2) < ξ ∧
              (∑' i, ‖a' j (m+i) e‖^2) < ξ ∧
              ‖U j m e‖ < ξ ∧ ‖a' j m e‖ < ξ) ∧
          Summable (fun j => dist (sample j) (y₀ j)) ∧
          Summable (fun j => dist (raw (sample j)) (raw (y₀ j))) ∧
          Summable err ∧
          ∀ n : ℕ,
            (∑' i, dist (sample (n+i)) (y₀ (n+i))) ≤ 2 * (1 / 2 : ℝ)^n ∧
            (∑' i, dist (raw (sample (n+i))) (raw (y₀ (n+i)))) ≤ 2 * (1 / 2 : ℝ)^n ∧
            (∑' i, err (n+i)) ≤ 2 * (1 / 2 : ℝ)^n := by
  classical
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro c hc B hB hNormal hFlat hFrames «Π₀» V path γ ε C M L B₁ Ω b
    y₀ a z F W H htrace hH δ density h T ht hsmall htimed
    Restriction Z Good
  have hδ : ∀ j, 0 < δ j := fun j => pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j
  have htδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨k, raw, hmain⟩ :=
    actualTimedLiftSuppliesUniformlyTightClassifiedGaugeRows
      m hm x hx ν ell hν hell R F₀ hR hF S hG c hc B hB hNormal hFlat hFrames
      «Π₀» V path γ ε C M L B₁ Ω b y₀ a z F W H htrace hH δ hδ htδ ht hsmall htimed
  refine ⟨k, raw, ?_⟩
  intro sample f err
  have hrows := hmain.2.2.2.2.2.1
  have bounds (j : ℕ) :
      dist (sample j) (y₀ j) < δ j ∧
      dist (raw (sample j)) (raw (y₀ j)) < δ j ∧ err j < δ j := by
    obtain ⟨_, _, _, _, _, _, _, hd, hr, he, _⟩ := hrows j
    exact ⟨hd, hr, he⟩
  obtain ⟨hd, td⟩ := geometricErrors (fun j => dist (sample j) (y₀ j))
    (fun _ => dist_nonneg) (fun j => (bounds j).1)
  obtain ⟨hr, tr⟩ := geometricErrors (fun j => dist (raw (sample j)) (raw (y₀ j)))
    (fun _ => dist_nonneg) (fun j => (bounds j).2.1)
  have hnonneg (j : ℕ) : 0 ≤ err j :=
    integral_nonneg (fun _ => abs_nonneg _)
  obtain ⟨he, te⟩ := geometricErrors err hnonneg (fun j => (bounds j).2.2)
  exact ⟨hmain, hd, hr, he, fun n => ⟨td n, tr n, te n⟩⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      B true = R →
      ActualFlatNormalConvention S → S.BoundaryIsFlat →
      OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B₁ : Bool → ℝ)
        (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
        (y₀ : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
        (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
        (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
        (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B₁ Ω b
          (y₀ j) (a j) (z j) (F j) (W j)) →
        (∀ j, sameNativeWeakCurvature S (y₀ j) (H j)) →
        let δ := fun j : ℕ => (1 / 2 : ℝ)^j
        let density := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
          ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
        let h := fun q : NativeP S => actualCompletedHeight d q.val
        let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, density (H j) q ∂S.measure
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
        smallSelection γ path ε C M L B₁ →
        (∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
           actualTimedLift S «Π₀» V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
           let β := fun e (q : ℝ × EndBase K e) =>
             if ht : 1 < q.1 then
               formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                 formRows ν (B e).val q.2
             else 0
           let density := fun e (q : ℝ × EndBase K e) =>
             ‖readOriginalFullCurvature S (F j n) (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
           let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
               let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
               let μ := endBaseVolume K ν e;
               ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                     (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                     MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                     MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                     (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                       (2 * C e)^2 * ‖U‖^2 ∧
                     (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                       (fun A₁ =>
                       ∃ g : Gauge unknotRepresentative,
                         act g (B false).val = A₁.val)
                       (fun A₁ =>
                       ∃ (J : FlatConnection K)
                         (g : Gauge K),
                         (J = B true ∨ J = F₀) ∧
                           act g J.val = A₁.val) e A₀)
           let Good := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
               let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
               let μ := endBaseVolume K ν e;
               ∃ (G : Lp Triples 2 μ),
                 sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                 (∀ᵐ y₀ ∂μ,
                   let q := (c e (endTimeCylinder K e (t,y₀))).val;
                   ‖readOriginalFullCurvature S
                     (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                       (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                   ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                     ‖U y₀‖^2 + ‖T‖^2) ∧
                 MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                 (‖U‖ < ε e → Classified e t ht U);
           (∀ e : Bool, MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
             ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
               ∃ U, Good e t ht U) ∧
           (∀ w r : ℝ, 0 ≤ w → 1 ≤ r →
             let D := fun e (s : ℝ) =>
               ∫ y₀, density e (s,y₀) + w * ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
             ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
               ‖U‖^2 + w * (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e) ≤
                 ∫ s in Ioc r (r+1), D false s + D true s) ∧
           let D := fun e (s : ℝ) =>
             ∫ y₀, density e (s,y₀) + ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
           let cost := fun e (t : ℝ) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
             ‖U‖^2 + (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e);
           (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
             IntegrableOn (D e) (Ioi 1) volume ∧
             Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
           Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) ∧
           ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
             ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t,
               ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                 (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                   cost e t (U e) ≤ (∫ s in Ioc r (r+1), D false s + D true s) ∧
                   cost e t (U e) < η) ∧
                 cost false t (U false) + cost true t (U true) < η) →
        let Restriction := fun j n =>
          EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n))
        let Z := fun j n (R₁ : Restriction j n) =>
          actualTimedLift S «Π₀» V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n);
        let Good := (fun j n (R₁ : Restriction j n) =>
          let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
              let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
              let μ := endBaseVolume K ν e;
              ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                    (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                    MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                    MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                    (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                      (2 * C e)^2 * ‖U‖^2 ∧
                    (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                      (fun A₁ =>
                      ∃ g : Gauge unknotRepresentative,
                        act g (B false).val = A₁.val)
                      (fun A₁ =>
                      ∃ (J : FlatConnection K)
                        (g : Gauge K),
                        (J = B true ∨ J = F₀) ∧
                          act g J.val = A₁.val) e A₀);
          fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
              let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
              let μ := endBaseVolume K ν e;
              ∃ (G : Lp Triples 2 μ),
                sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                (∀ᵐ y₀ ∂μ,
                  let q := (c e (endTimeCylinder K e (t,y₀))).val;
                  ‖readOriginalFullCurvature S
                    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                      (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                  ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                    ‖U y₀‖^2 + ‖T‖^2) ∧
                MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                (‖U‖ < ε e → Classified e t ht U));
        ∃ (k : ℕ → ℕ) (raw : S.Configuration → PhysicalBodyRead S),
          let sample := fun j => actualCoreOf S (a j (k j));
          let f := fun j => F j (k j);
          let err := fun j => ∫ q, |density (f j) q - density (H j) q| ∂S.measure;
          (StrictMono k ∧ Continuous raw ∧
          (∀ y U, sameNativeWeakCurvature S y U →
            (fun q => raw y q) =ᵐ[S.measure] readOriginalFullCurvature S U) ∧
          (∀ P : ℕ → ℕ → Prop, (∀ j n, P j n) → ∀ j, P j (k j)) ∧
          (∀ P : ℕ → ℕ → Prop, (∀ᶠ j in atTop, ∀ n ≥ j, P j n) →
            ∀ᶠ j in atTop, P j (k j)) ∧
          (∀ j,
            fullCoreRows S «Π₀» V path γ ε C M L B₁ Ω b
              (a j (k j)) (z j (k j)) (f j) (W j (k j)) ∧
            (∃ A : ASDConfiguration.SmoothSU2Connection S.bundle,
              sameNativeSmoothPrototype S (a j (k j)) A (f j)) ∧
            sameNativeWeakCurvature S (sample j) (f j) ∧
            ((fun q => raw (sample j) q) =ᵐ[S.measure] readOriginalFullCurvature S (f j)) ∧
            ((fun q => raw (y₀ j) q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
            Integrable (density (H j)) S.measure ∧ Integrable (density (f j)) S.measure ∧
            dist (sample j) (y₀ j) < δ j ∧ dist (raw (sample j)) (raw (y₀ j)) < δ j ∧
            err j < δ j ∧
            ∀ D : Set (NativeP S),
              |(∫ q in D, density (f j) q ∂S.measure) -
                (∫ q in D, density (H j) q ∂S.measure)| < δ j) ∧
          (
            Tendsto (fun j => dist (sample j) (y₀ j)) atTop (𝓝 0) ∧
            Tendsto (fun j => dist (raw (sample j)) (raw (y₀ j))) atTop (𝓝 0) ∧
            Tendsto err atTop (𝓝 0) ∧
            ∀ D : ℕ → Set (NativeP S),
              Tendsto (fun j => |(∫ q in D j, density (f j) q ∂S.measure) -
                (∫ q in D j, density (H j) q ∂S.measure)|) atTop (𝓝 0)) ∧
          (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
            (∫ q in {q | t ≤ h q}, density (f j) q ∂S.measure) < η ∧
            ∀ D : Set (NativeP S), D ⊆ {q | t ≤ h q} →
              (∫⁻ q in D, (ENNReal.ofReal ‖readOriginalFullCurvature S (f j) q‖)^2
                ∂S.measure) < ENNReal.ofReal η) ∧
          ∃ E₀ : ℝ, 0 < E₀ ∧
          ∀ E : ℝ, 0 < E → E < E₀ →
          ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
          ∃ r : ℝ, 2 ≤ r ∧
          ∃ Q : ℝ → ℝ, (∀ ξ, 0 < ξ → r ≤ Q ξ) ∧
          let s := fun i : ℕ => r + (i : ℝ);
          ∃ (R₁ : ∀ j, Restriction j (k j))
            (t : ℕ → ℕ → ℝ) (ht : ∀ j i, 1 < t j i)
            (U : ℕ → ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e))
            (A₀ : ℕ → ℕ → ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
            (g : ℕ → ℕ → ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
            (a' : ℕ → ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
            (∀ j, Z j (k j) (R₁ j) ∧
              let R₁ := R₁ j
              let t := t j
              let ht := ht j
              let U := U j;
              let A₀ := A₀ j
              let g := g j
              let a' := a' j
              let f₀ := density (f j)
              let L₀ := ∫ q in {q : P | r ≤ h q}, f₀ q ∂S.measure
              let ρ := fun e (x : ℝ × EndBase K e) => f₀ (c e (endTimeCylinder K e x)).val
              let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
              let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
              let μ := patchedConeMeasure K (ν : ℝ)
              let rows := fun e (t : ℝ) (ht : 1 < t)
                  (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
                fun y => formRows ν (R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
                  formRows ν A₀.val y
              let Cost := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e))
                  (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
                MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
                (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2
              let Label := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
                  (A₀ J : FlatConnection K) (g : Gauge K) =>
                Cost true t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
              let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                  MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
                  MemLp (fun y => formRows ν A₀.val y - formRows ν (B e).val y) 2
                    (endBaseVolume K ν e) ∧
                  (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2 ∧
                  (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                    (fun A₁ => ∃ g : Gauge unknotRepresentative, act g (B false).val = A₁.val)
                    (fun A₁ => ∃ (J : FlatConnection K) (g : Gauge K),
                      (J = B true ∨ J = F₀) ∧ act g J.val = A₁.val) e A₀)
              let G := Good j (k j) R₁;
              (∀ i, t i ∈ Ioc (s i) (s i+1) ∧
                (∀ e, G e (t i) (ht i) (U i e) ∧ ‖U i e‖ < ε e ∧
                  Classified e (t i) (ht i) (U i e) ∧
                  ‖U i e‖^2 ≤ cost (s i) ∧ ‖U i e‖^2 ≤ η) ∧
                (∀ e, act (g i e) (B e).val = (A₀ i e).val ∧
                  Cost e (t i) (ht i) (U i e) (A₀ i e) ∧
                  MemLp (fun y => formRows ν (A₀ i e).val y - formRows ν (B e).val y) 2
                    (endBaseVolume K ν e) ∧
                  (∀ᵐ y ∂endBaseVolume K ν e, a' i e y = rows e (t i) (ht i) (A₀ i e) y) ∧
                  ‖a' i e‖^2 = (∫ y, ‖rows e (t i) (ht i) (A₀ i e) y‖^2 ∂endBaseVolume K ν e) ∧
                  ‖a' i e‖ ≤ 2 * C e * ‖U i e‖ ∧
                  ‖a' i e‖^2 ≤ (2 * C e)^2 * ‖U i e‖^2) ∧
                (∃ J, Label (t i) (ht i) (U i true) (A₀ i true) J (g i true) ∧ J = R ∧
                  act (g i true) R.val = (A₀ i true).val) ∧
                ‖a' i true‖ ≤ Real.sqrt E) ∧
              ∀ e : Bool,
                Summable (fun i => ‖U i e‖^2) ∧
                (∑' i, ‖U i e‖^2) ≤ 2 * L₀ ∧
                Summable (fun i => ‖a' i e‖^2) ∧
                (∑' i, ‖a' i e‖^2) ≤ (2 * C e)^2 * (2 * L₀) ∧
                ∀ n : ℕ,
                  let Lₙ := ∫ q in {q : P | s n ≤ actualCompletedHeight d q.val}, f₀ q ∂S.measure;
                  Summable (fun i => ‖U (n+i) e‖^2) ∧
                  (∑' i, ‖U (n+i) e‖^2) ≤ 2 * Lₙ ∧
                  Summable (fun i => ‖a' (n+i) e‖^2) ∧
                  (∑' i, ‖a' (n+i) e‖^2) ≤ (2 * C e)^2 * (2 * Lₙ) ∧
                  ∀ ξ : ℝ, 0 < ξ → Q ξ ≤ s n →
                    (∑' i, ‖U (n+i) e‖^2) < ξ ∧
                    (∑' i, ‖a' (n+i) e‖^2) < ξ) ∧
            ∀ ξ : ℝ, 0 < ξ → ∃ n : ℕ, ∀ j m : ℕ, n ≤ m → ∀ e : Bool,
              (∑' i, ‖U j (m+i) e‖^2) < ξ ∧
              (∑' i, ‖a' j (m+i) e‖^2) < ξ ∧
              ‖U j m e‖ < ξ ∧ ‖a' j m e‖ < ξ) ∧
          Summable (fun j => dist (sample j) (y₀ j)) ∧
          Summable (fun j => dist (raw (sample j)) (raw (y₀ j))) ∧
          Summable err ∧
          ∀ n : ℕ,
            (∑' i, dist (sample (n+i)) (y₀ (n+i))) ≤ 2 * (1 / 2 : ℝ)^n ∧
            (∑' i, dist (raw (sample (n+i))) (raw (y₀ (n+i)))) ≤ 2 * (1 / 2 : ℝ)^n ∧
            (∑' i, err (n+i)) ≤ 2 * (1 / 2 : ℝ)^n := sameTimedLiftHasSummableDiagonalApproximationErrors.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTimedLiftHasSummableDiagonalApproximationErrors

import KnotHolonomy.ProofExecution20261113.OriginalTheRepeatedActualTimedLiftsHaveOneUniformLastCutOnBothEnds
import KnotHolonomy.ProofExecution20261113.OriginalTheRepeatedSlabIndexKeepsTheSameTerminalHeightAndLateSample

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

open OriginalTheRepeatedActualTimedLiftsHaveOneUniformLastCutOnBothEnds
open private late_repetitions from KnotHolonomy.ProofExecution20261113.OriginalTheRepeatedSlabIndexKeepsTheSameTerminalHeightAndLateSample

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenEndCutsKeepEveryEventuallyPrescribedLongLength

universe u

theorem the_same_chosen_end_cuts_keep_every_eventually_prescribed_long_length :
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
        (∀ e, S.boundary e = (B e).val) →
        ∀ N₀ : ℕ → ℕ, (∀ n, n + 1 ≤ N₀ n) →
        ∃ N J : ℕ → ℕ, (∀ n, N₀ n ≤ N n) ∧
          N =ᶠ[atTop] N₀ ∧ StrictMono J ∧
          (∀ n, ((N n : ℝ) + 2)^4 * (1 / 2 : ℝ)^(J n) ≤ (1 / 2 : ℝ)^n) ∧
          ∃ k : ℕ → ℕ,
            let α := fun n => a n (k n)
            let f := fun n => F n (k n)
            (∀ n, ∃ A, sameNativeSmoothPrototype S (α n) A (f n)) ∧
            (∀ n, dist (actualCoreOf S (α n)) (y₀ n) ≤ δ (J n) ∧
              Integrable (density (f n)) S.measure ∧
              ∀ D : Set P,
                |(∫ q in D, density (f n) q ∂S.measure) -
                  (∫ q in D, density (H n) q ∂S.measure)| ≤ δ (J n)) ∧
            ∃ b' : ℕ → ℝ, ∀ n : ℕ,
              (N n : ℝ) - 1 < b' n ∧ b' n ≤ (N n : ℝ) + 1 ∧
              ∃ s : ℝ, (n : ℝ) ≤ s ∧ b' n ∈ Ioc s (s + 1) ∧ s ≤ (N n : ℝ) ∧
              ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (α n)),
                ∀ e : Bool,
                ∃ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
                  (g₀ : Gauge (ASDGeometry.endKnot (K := K) e)),
                  act g₀ (S.boundary e) = A₀.val ∧
                  ∃ hb₁ : 1 < b' n,
                  let μ := endBaseVolume K ν e
                  let rows := fun y : EndBase K e =>
                    formRows ν (R₁.connection e ⟨b' n, zero_lt_one.trans hb₁⟩ hb₁) y -
                      formRows ν A₀.val y
                  let slice := fun e (s : ℝ) =>
                    ∫ y, density (f n) (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => slice false s + slice true s
                  MemLp rows 2 μ ∧
                  (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * C e) ^ 2 * (∫ t in Ioc s (s + 1), cost t) := by
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro c hc B hB hNormal hFlat hFrames «Π₀» V path γ ε C M L B₁ Ω b
    y₀ a z F W H htrace hH δ density h T ht hsmall htimed hboundary N₀ hN₀
  obtain ⟨r, _, hcuts⟩ :=
    the_repeated_actual_timed_lifts_have_one_uniform_last_cut_on_both_ends
      m hm x hx ν ell hν hell R F₀ hR hF S hG c hc B hB hNormal hFlat hFrames
      «Π₀» V path γ ε C M L B₁ Ω b y₀ a z F W H htrace hH ht hsmall htimed hboundary
  let N := fun n => max (N₀ n) ⌈r⌉₊
  have hlarge (n : ℕ) : ⌈r⌉₊ ≤ N n := le_max_right _ _
  have hle (n : ℕ) : N₀ n ≤ N n := le_max_left _ _
  have hN (n : ℕ) : n + 1 ≤ N n := (hN₀ n).trans (hle n)
  have heq : N =ᶠ[atTop] N₀ := by
    filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
    exact max_eq_left (hn.trans ((Nat.le_succ n).trans (hN₀ n)))
  obtain ⟨J, hmono, hrep⟩ := late_repetitions N
  exact ⟨N, J, hle, heq, hmono, fun n => (hrep n).2,
    hcuts N J hN hlarge (fun n => (hrep n).1)⟩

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
        (∀ e, S.boundary e = (B e).val) →
        ∀ N₀ : ℕ → ℕ, (∀ n, n + 1 ≤ N₀ n) →
        ∃ N J : ℕ → ℕ, (∀ n, N₀ n ≤ N n) ∧
          N =ᶠ[atTop] N₀ ∧ StrictMono J ∧
          (∀ n, ((N n : ℝ) + 2)^4 * (1 / 2 : ℝ)^(J n) ≤ (1 / 2 : ℝ)^n) ∧
          ∃ k : ℕ → ℕ,
            let α := fun n => a n (k n)
            let f := fun n => F n (k n)
            (∀ n, ∃ A, sameNativeSmoothPrototype S (α n) A (f n)) ∧
            (∀ n, dist (actualCoreOf S (α n)) (y₀ n) ≤ δ (J n) ∧
              Integrable (density (f n)) S.measure ∧
              ∀ D : Set P,
                |(∫ q in D, density (f n) q ∂S.measure) -
                  (∫ q in D, density (H n) q ∂S.measure)| ≤ δ (J n)) ∧
            ∃ b' : ℕ → ℝ, ∀ n : ℕ,
              (N n : ℝ) - 1 < b' n ∧ b' n ≤ (N n : ℝ) + 1 ∧
              ∃ s : ℝ, (n : ℝ) ≤ s ∧ b' n ∈ Ioc s (s + 1) ∧ s ≤ (N n : ℝ) ∧
              ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (α n)),
                ∀ e : Bool,
                ∃ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
                  (g₀ : Gauge (ASDGeometry.endKnot (K := K) e)),
                  act g₀ (S.boundary e) = A₀.val ∧
                  ∃ hb₁ : 1 < b' n,
                  let μ := endBaseVolume K ν e
                  let rows := fun y : EndBase K e =>
                    formRows ν (R₁.connection e ⟨b' n, zero_lt_one.trans hb₁⟩ hb₁) y -
                      formRows ν A₀.val y
                  let slice := fun e (s : ℝ) =>
                    ∫ y, density (f n) (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => slice false s + slice true s
                  MemLp rows 2 μ ∧
                  (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * C e) ^ 2 * (∫ t in Ioc s (s + 1), cost t) := the_same_chosen_end_cuts_keep_every_eventually_prescribed_long_length.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenEndCutsKeepEveryEventuallyPrescribedLongLength

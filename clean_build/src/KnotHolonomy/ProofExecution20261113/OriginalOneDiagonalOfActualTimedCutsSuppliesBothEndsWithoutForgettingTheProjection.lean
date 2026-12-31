import KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenEndCutsKeepEveryEventuallyPrescribedLongLength
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTailBudgetPaysOnEveryDiagonalOfTheChosenEnd


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 1100000000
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
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalTheSameChosenEndCutsKeepEveryEventuallyPrescribedLongLength
open OriginalTheSameTailBudgetPaysOnEveryDiagonalOfTheChosenEnd

namespace KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalOfActualTimedCutsSuppliesBothEndsWithoutForgettingTheProjection

universe u

theorem one_diagonal_of_actual_timed_cuts_supplies_both_ends_without_forgetting_the_projection :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 1 < ν → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions → Measured S →
    let P₀ := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P₀ := borel P₀
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      B true = R →
      ActualFlatNormalConvention S → S.BoundaryIsFlat →
      OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
      ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S X value further D Ω →
        ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
          P.CutoffConditions → (∀ e, P.fixed e = 0) →
      ∀ (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (b : Coefficients),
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
      ∀ (y₀ : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
        (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
        (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b
          (y₀ j) (a j) (z j) (F j) (W j)) →
        (∀ j, sameNativeWeakCurvature S (y₀ j) (H j)) →
        let density := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
          ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
        let h := fun q : NativeP S => actualCompletedHeight d q.val
        let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, density (H j) q ∂S.measure
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
        smallSelection γ path ε C M L B₁ →
        (∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
           actualTimedLift S P.family V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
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
        let Bundle₀ := S.bundle
        let J₁ := S.adjoint
        let H₁ := ASDAdjoint.CovariantTensor Bundle₀ 1
        let Phys := fun (x : S.Configuration) (h : H₁) =>
          ASDDomains.PhysicalRealization Bundle₀ J₁ S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
        ∀ A : ℕ → H₁, (∀ n, Phys (y₀ n) (A n)) →
        ∀ N₀ : ℕ → ℕ, (∀ n, n + 1 ≤ N₀ n) →
        ∃ N : ℕ → ℕ, (∀ n, N₀ n ≤ N n) ∧ N =ᶠ[atTop] N₀ ∧
        ∃ b' : ℕ → ℝ, (∀ n, (N n : ℝ) - 1 < b' n ∧ b' n ≤ (N n : ℝ) + 1) ∧
          ∀ (e : Bool) (Q : Type) (_q₀ : Q),
          let Y := EndBase K e
          ∀ θ : NativeP S → ℝ × Y,
          (∀ x, θ (c e x).val = endTimeProduct K e x) →
          ∀ Good : H₁ → ℝ → ℝ → ℝ → (ℝ × Y → Q) → Prop,
           (letI : ∀ q : P₀, NormedAddCommGroup (Bundle₀.Fiber q) :=
              fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
            letI : ∀ q : P₀, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
              fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
            letI : ∀ q : P₀, NormedSpace ℝ (Bundle₀.Fiber q) :=
              fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
            letI : ∀ q : P₀, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
              fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
            letI : ∀ q : P₀, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
              fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
            letI : ∀ q : P₀, CompleteSpace (Bundle₀.Fiber q) :=
              fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
            letI : ∀ q : P₀, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
              fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
            letI : ∀ q : P₀, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
              fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
            letI : ∀ q : P₀, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
              fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
            ∀ (α : CobordismPerturbations.ConnectionCore S)
              (A : ASDConfiguration.SmoothSU2Connection Bundle₀) (F₀ : ASDClosedGraph.TwoForm Bundle₀),
            A.val.val = CobordismPerturbations.coreConnection S α →
            ASDClosedGraph.CurvatureRepresents Bundle₀ A.val.val F₀ →
            let d := fun q : P₀ => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
            Integrable d S.measure →
            let rows := fun e (s : ℝ) =>
              ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
            let cost := fun s => rows false s + rows true s
            let μ := endBaseVolume K ν e
            let U := α.val.val
            CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
            ∀ (a b : ℝ) (ha : 2 < a) (hab : a < b),
            ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
              (CobordismPerturbations.coreConnection S α),
            ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
              (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
            KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val →
            let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
            let rows := fun y : Y =>
              formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
            MemLp rows 2 μ →
            let Z (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (q : P₀) :=
              CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
                (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
                ASDDomains.coefficientBasis (T q)
            ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor Bundle₀ 1),
              ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
            ∀ (y : S.Configuration),
              ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
            ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
            IntegrableOn cost (Ioc a (N + 1)) →
            (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
            (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
            let wt := fun t : ℝ => 1 + t - a
            let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
              ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
              (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
              ∃ v : ℝ × Y → Q, Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) →
          ∃ R : ℕ, ∃ err : ℕ × ℕ → ℝ, ∃ vrow : ℕ × ℕ → ℝ × Y → Q,
            (∀ u n : ℕ, R ≤ u → u ≤ n →
              (N n : ℝ) - 1 < b' n ∧ Good (A n) (u : ℝ) (b' n) (err (u, n)) (vrow (u, n))) ∧
            (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
              Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
            (∃ Emax : ℝ, 0 < Emax ∧ ∀ u n : ℕ, R ≤ u → u ≤ n →
              0 ≤ err (u, n) ∧ err (u, n) ≤ Emax) := by
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG hMeasured P₀
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P₀ := borel P₀
  intro c hc B hB hNormal hFlat hFrames X value further D Ω htable P V hcP hf
    γ ε C M L B₁ b phase hLattice y₀ a z F W H path htrace hH density h T ht
    hsmall htimed hboundary Bundle₀ J₁ H₁ Phys A hPhys N₀ hN₀
  have hνpos : 0 < (ν : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans hν)
  have hε (e : Bool) : 0 < ε e := (hsmall e).1
  have hC (e : Bool) : 0 ≤ C e := (hsmall e).2.1
  have hM (e : Bool) : 0 ≤ M e := (hsmall e).2.2.1
  obtain ⟨N, J, hle, heq, _, hpay, k, hselected⟩ :=
    the_same_chosen_end_cuts_keep_every_eventually_prescribed_long_length
      m hm x hx ν ell hνpos hell R F₀ hR hF S hG c hc B hB hNormal hFlat hFrames
      P.family V path γ ε C M L B₁ Ω b y₀ a z F W H htrace hH ht hsmall htimed hboundary
      N₀ hN₀
  let α := fun n => a n (k n)
  let f := fun n => F n (k n)
  obtain ⟨hprototype, hsample, b', hcuts⟩ := hselected
  have hnN (n : ℕ) : n ≤ N n :=
    (Nat.le_succ n).trans ((hN₀ n).trans (hle n))
  refine ⟨N, hle, heq, b', fun n => ⟨(hcuts n).1, (hcuts n).2.1⟩, ?_⟩
  intro e Q q₀ Y θ hθ Good hsupply
  have hcut (n : ℕ) (_hn : 3 ≤ n) :
      (N n : ℝ) - 1 < b' n ∧
      ∃ s : ℝ, (n : ℝ) ≤ s ∧ b' n ∈ Ioc s (s + 1) ∧ s ≤ (N n : ℝ) ∧
      ∃ R₁ : CobordismPerturbations.EndRestrictionOutput S
        (CobordismPerturbations.coreConnection S (α n)),
      ∃ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val ∧
      ∃ hb₁ : 1 < b' n,
      let μ := endBaseVolume K ν e
      let rows := fun y : Y =>
        formRows ν (R₁.connection e ⟨b' n, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
      let slice := fun e (s : ℝ) =>
        ∫ y, density (f n) (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
      let cost := fun s => slice false s + slice true s
      MemLp rows 2 μ ∧
      (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * C e) ^ 2 * (∫ t in Ioc s (s + 1), cost t) := by
    obtain ⟨hl, _, s, hs, hb, hsN, R₁, hboth⟩ := hcuts n
    exact ⟨hl, s, hs, hb, hsN, R₁, hboth e⟩
  exact the_same_tail_budget_pays_on_every_diagonal_of_the_chosen_end
    S hν hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
    P V hcP hf γ ε C M L B₁ b hε hC hM phase hLattice y₀ a z F W H htrace hH ht
    C N J hnN hpay f α hprototype hsample e Q q₀ θ hθ (hC e) A hPhys b' hcut Good hsupply

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 1 < ν → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions → Measured S →
    let P₀ := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P₀ := borel P₀
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      B true = R →
      ActualFlatNormalConvention S → S.BoundaryIsFlat →
      OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
      ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S X value further D Ω →
        ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
          P.CutoffConditions → (∀ e, P.fixed e = 0) →
      ∀ (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (b : Coefficients),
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
      ∀ (y₀ : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
        (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
        (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b
          (y₀ j) (a j) (z j) (F j) (W j)) →
        (∀ j, sameNativeWeakCurvature S (y₀ j) (H j)) →
        let density := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
          ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
        let h := fun q : NativeP S => actualCompletedHeight d q.val
        let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, density (H j) q ∂S.measure
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
        smallSelection γ path ε C M L B₁ →
        (∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
           actualTimedLift S P.family V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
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
        let Bundle₀ := S.bundle
        let J₁ := S.adjoint
        let H₁ := ASDAdjoint.CovariantTensor Bundle₀ 1
        let Phys := fun (x : S.Configuration) (h : H₁) =>
          ASDDomains.PhysicalRealization Bundle₀ J₁ S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
        ∀ A : ℕ → H₁, (∀ n, Phys (y₀ n) (A n)) →
        ∀ N₀ : ℕ → ℕ, (∀ n, n + 1 ≤ N₀ n) →
        ∃ N : ℕ → ℕ, (∀ n, N₀ n ≤ N n) ∧ N =ᶠ[atTop] N₀ ∧
        ∃ b' : ℕ → ℝ, (∀ n, (N n : ℝ) - 1 < b' n ∧ b' n ≤ (N n : ℝ) + 1) ∧
          ∀ (e : Bool) (Q : Type) (_q₀ : Q),
          let Y := EndBase K e
          ∀ θ : NativeP S → ℝ × Y,
          (∀ x, θ (c e x).val = endTimeProduct K e x) →
          ∀ Good : H₁ → ℝ → ℝ → ℝ → (ℝ × Y → Q) → Prop,
           (letI : ∀ q : P₀, NormedAddCommGroup (Bundle₀.Fiber q) :=
              fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
            letI : ∀ q : P₀, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
              fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
            letI : ∀ q : P₀, NormedSpace ℝ (Bundle₀.Fiber q) :=
              fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
            letI : ∀ q : P₀, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
              fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
            letI : ∀ q : P₀, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
              fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
            letI : ∀ q : P₀, CompleteSpace (Bundle₀.Fiber q) :=
              fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
            letI : ∀ q : P₀, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
              fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
            letI : ∀ q : P₀, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
              fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
            letI : ∀ q : P₀, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
              fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
            ∀ (α : CobordismPerturbations.ConnectionCore S)
              (A : ASDConfiguration.SmoothSU2Connection Bundle₀) (F₀ : ASDClosedGraph.TwoForm Bundle₀),
            A.val.val = CobordismPerturbations.coreConnection S α →
            ASDClosedGraph.CurvatureRepresents Bundle₀ A.val.val F₀ →
            let d := fun q : P₀ => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
            Integrable d S.measure →
            let rows := fun e (s : ℝ) =>
              ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
            let cost := fun s => rows false s + rows true s
            let μ := endBaseVolume K ν e
            let U := α.val.val
            CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
            ∀ (a b : ℝ) (ha : 2 < a) (hab : a < b),
            ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
              (CobordismPerturbations.coreConnection S α),
            ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
              (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
            KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val →
            let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
            let rows := fun y : Y =>
              formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
            MemLp rows 2 μ →
            let Z (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (q : P₀) :=
              CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
                (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
                ASDDomains.coefficientBasis (T q)
            ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor Bundle₀ 1),
              ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
            ∀ (y : S.Configuration),
              ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
            ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
            IntegrableOn cost (Ioc a (N + 1)) →
            (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
            (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
            let wt := fun t : ℝ => 1 + t - a
            let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
              ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
              (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
              ∃ v : ℝ × Y → Q, Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) →
          ∃ R : ℕ, ∃ err : ℕ × ℕ → ℝ, ∃ vrow : ℕ × ℕ → ℝ × Y → Q,
            (∀ u n : ℕ, R ≤ u → u ≤ n →
              (N n : ℝ) - 1 < b' n ∧ Good (A n) (u : ℝ) (b' n) (err (u, n)) (vrow (u, n))) ∧
            (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
              Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
            (∃ Emax : ℝ, 0 < Emax ∧ ∀ u n : ℕ, R ≤ u → u ≤ n →
              0 ≤ err (u, n) ∧ err (u, n) ≤ Emax) := one_diagonal_of_actual_timed_cuts_supplies_both_ends_without_forgetting_the_projection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalOfActualTimedCutsSuppliesBothEndsWithoutForgettingTheProjection

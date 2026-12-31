import KnotHolonomy.ProofExecution20261113.OriginalOneActualSequenceSuppliesTheWholeProtectedRampOnBothEnds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 1510000000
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
open scoped EuclideanSpace Classical
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
local notation "E4" => KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure.AffineSpace4
open KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
open KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalTheOneSignedPhysicalCenterCanBeConsumedOnTheFixedMiddleBand
local notation "Quat" => Quaternion ℝ
local notation "ℍᵣ" => Quaternion ℝ
open OriginalTheSamePhysicalCenterSuppliesEveryLastSignedChart
open Module
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open OriginalChosenInverseScaledFieldsHaveSubcriticalLocalCurvatureReads
open OriginalASDOriginalOrbitsReduceToTheirLiteralGaugeComposition
open OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
open OriginalTheSameSmoothShiftPassesToTheFullPhysicalConnectionWithAllTranslatedJets
open OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature
open OriginalBothRampScalesVanishForEveryChoiceOfTheLateShift
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference
open KnotHolonomy.ProofExecution20261113.OriginalOneChosenCostTableGivesItsBoundedRepresentativeAndRetainsTheMeasuredChart
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignsProtectTheWholeLastRampOfTheActualSequence

open KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameProtectedRampHasArbitrarilySmallWeightedCost

universe u

private theorem uniformError (R : ℕ) (err : ℕ × ℕ → ℝ)
    (hdiag : ∀ a n : ℕ → ℕ, Tendsto a atTop atTop → (∀ i, a i ≤ n i) →
      Tendsto (fun i => err (a i, n i)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A ≥ R, ∀ a ≥ A, ∀ n ≥ a, err (a,n) ≤ δ := by
  by_contra h
  push Not at h
  have bad : ∀ i : ℕ, ∃ a ≥ i, ∃ n ≥ a, δ < err (a,n) := by
    intro i
    obtain ⟨a, ha, n, hn, hbad⟩ := h (max R i) (le_max_left _ _)
    exact ⟨a, (le_max_right _ _).trans ha, n, hn, hbad⟩
  choose a ha n hn hbad using bad
  have ht : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with i hi
    exact hi.trans (ha i)
  obtain ⟨i, hi⟩ := ((hdiag a n ht hn).eventually (gt_mem_nhds hδ)).exists
  exact (not_lt_of_ge (hbad i).le) hi

theorem the_very_same_protected_ramp_has_arbitrarily_small_weighted_cost :
∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 1 < ν → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), ∀ hG : S.GeometryConditions, Measured S →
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
    ∀ (v : ℕ → Lp ActualReadVector 2 S.measure) (Cbound : ℝ),
      (∀ n, ((fun p => v n p) =ᵐ[S.measure] readOriginalFullCurvature S (H n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H' : ASDClosedGraph.TwoForm S.bundle), sameNativeWeakCurvature S (y₀ n) H' →
        ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H') q‖ ≤ Cbound) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)),
    let disk := d
    let a := y₀
    let G := S.completion
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let μ := S.measure
    let H := ASDAdjoint.CovariantTensor E 1
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let trivAt := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    let valid := fun i : I => Sum.elim
      (fun a : P => (extChartAt (𝓡 4) a).target ∩
        ((extChartAt (𝓡 4) a).symm ⁻¹' (trivAt a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i
    let Amb := Completion.Ambient disk
    let X := Model 4;
      let L := fun n : ℕ => n + 1
      let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
      ∃ N : ℕ → ℕ,
        (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) ∧
        (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (a n) p ∂μ)
          ≤ (1/4 : ℝ)^n) ∧
    ∃ b' : ℕ → ℝ,
    let st := fun e (y : EndBase K e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let enc := fun e (p : ℝ × EndBase K e) => J₀.symm (p.1, st e p.2)
    let Result := fun (e : Bool) (raw g : (ℕ × ℕ) → E4 → Quat) =>
      let Y := EndBase K e
      (∀ n : ℕ × ℕ,
          (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
            (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
          ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
            (F Y : E4 → Quat), IsOpen U →
            (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
            (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
            ContinuousOn F U → ContinuousOn Y U →
            (∀ z ∈ U, ‖Y z‖ = 1) →
            (∀ᵐ z ∂volume.restrict U,
              F z = A z (raw n (χ z)) * (Y z)⁻¹) →
            ContinuousOn (g n ∘ χ) U ∧
            ContinuousOn (g n) (χ '' U) ∧
            (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
            ∀ z ∈ U,
              A z (g n (χ z)) = F z * Y z ∧
              ‖g n (χ z)‖ = ‖F z‖ ∧
              (F z ≠ 0 →
                (‖F z‖⁻¹ • F z) * Y z =
                  ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) ∧
      (∃ a₀ : ℕ, 3 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N n →
        ∀ t : ℝ, (j : ℝ) ≤ t → t ≤ (j : ℝ) + 1 → ∀ y : Y,
          1 / 2 ≤ ‖g (a, n) (enc e (t, y))‖ ∧ ‖g (a, n) (enc e (t, y))‖ ≤ 2) ∧
      let ChooseChart := fun (Good : H → ℝ → ℝ → ℝ →
          (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop) =>
        (∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
          ActualUncutEndRead S e c →
          let j := fun x : NativeEndCylinder K e => (c x).val
          let dEnd := endTimeProduct K e
          let Uend := nativeEndRegion S.completion e
          ∃ θ : NativeP S → ℝ × EndBase K e,
            Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
            IsOpen Uend ∧ ContinuousOn θ Uend ∧
          let m := ASDGeometry.openEndMap (d := disk) e
          let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
          let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
          let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
          let Fend : Y₀ → Amb := fun y =>
            m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
          let _u : X₀ → P := fun x =>
            (c (x.2, ⟨x.1.val, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) x.1.property.1⟩)).val
          ∀ p : Y₀, p ∈ closure (Set.range ι) →
            actualCompletedHeight disk (Fend p) ∈ Set.Icc (3 : ℝ) 4 ∧
            Fend p ∈ Set.range m ∧
            ∀ i : I, base i = Fend p →
            ∀ (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
              (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
              0 < R →
              Metric.closedBall (ctr i) R ⊆ valid i →
              0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
              α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
              let charts := fun s => S.atlas.charts s
              let coord := fun a : P => extChartAt (𝓡 4) a
              let c₀ := ctr i
              let Ω := Metric.ball c₀ R
              let _Wphys : Set P := Sum.elim
                (fun a : P => (coord a).source ∩ ((coord a) ⁻¹' Ω))
                (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
                  dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
              let D := Sum.elim (fun a : P => (coord a).target)
                (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
              let _d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
                (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
                  (S.metricData.normalConnections s)) i

              let ord := fun j : P ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
              let above := fun (j : P ⊕ Completion.Surface disk) (z : Model 4) (q : P) =>
                Sum.elim (fun a : P => (coord a).symm z = q)
                  (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                    ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
              (∀ k z, α (integerDeck (ord i) k z) = c₀ + integerDeck (ord i) k (α z - c₀)) →
              let mid := {p : P |
                (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
                  1 < actualCompletedHeight disk p.val) ∧
                5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
              ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
              t < 1 →
            let F := ℝ × Model 3
            let st := fun y : Y =>
              stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
            let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
            ∀ (y : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
              (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
              (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
              (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
            SameFullPhysicalInput S y Fraw hG i R sgn g A D₀ →
              let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
              let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
              Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal T → (∀ z ∈ T, (Glocal z).PosDef) →
                  SameOriginalChartRows S y i R A →
              let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
              ∃ density : E4 → ℝ, density 0 = 1 ∧
                ContDiffOn ℝ ∞ density T ∧ (∀ z ∈ T, 0 < density z) ∧
                ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
                    ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                      let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                      Z = Z₀ ∧ volume Z = 0 ∧
                      ∃ ρ : ℝ, 0 < ρ ∧
                        let U := Metric.ball (0 : X) ρ
                        let V := U \ Z
                        let W := U ∩ α ⁻¹' D
                        U ⊆ T ∧
                        IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                        volume.restrict V = volume.restrict U ∧
                        ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
                        let a := fun n => (t₀ n : ℝ) - 1
                        let b := fun n => (t₀ n : ℝ) + 2
                  let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
                  ∀ f : ℕ → P → P,
                  (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) →
                  (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                    ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                      (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                        ASDGeometry.openEndMap (d := disk) e
                          (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
                  ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
                    (∀ q : Quaternion ℝ,
                      ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                      ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                      ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
                  ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                    (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                      F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
                  let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                    actualCompletedHeight disk p.val < 129 / 32}
                  ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
                    (∀ n, ∀ p ∈ band, B n p =
                      originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (A₁ n) p) →
                    let Aq := fun n j z => ψ (ASDAdjoint.modelMatrix (F₀ n j z))
                    (∀ n i, ContinuousOn (Aq n i) T) →
                    let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                    ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                      (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                      (π₀ : ℕ → E4 → ℝ × Y),
                      let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, st (π₀ n z).2)
                      (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                      (∀ z ∈ T, ∀ j k,
                        dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                      (∀ n, ∀ z ∈ W, ∀ J : E4 ≃L[ℝ] F,
                        ContDiffAt ℝ 1 (J.symm ∘ χ n) z ∧
                          (fderiv ℝ (J.symm ∘ χ n) z).IsInvertible) ∧
                      (∀ x : Quaternion ℝ, ContinuousOn (fun z => frame z x) W) ∧
                      (∀ n, MapsTo (π₀ n) W (Ioo (a n) (b n) ×ˢ univ)) ∧
                      (∀ n, Measurable (π₀ n) ∧
                        Measure.map (π₀ n) (volume.restrict W) ≤
                          C • (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e))) ∧
                        (∀ z ∈ W, frame z 1 = 1) ∧
                        (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                          ∀ x : X₀, ι x ∈ H →
                            ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                              ∀ n, π₀ n z = (x.1.val + s n, x.2)) ∧
                      (∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                        (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                        (∀ z ∈ W, (M z)ᵀ * M z = t ^ 2 • Glocal z) ∧
                        letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
                          fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
                        letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
                          fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
                        letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
                          fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
                        letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
                          fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
                        letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
                          fun q => ASDAdjoint.fiberFiniteDimensional E q
                        letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
                          fun q => ASDAdjoint.fiberCompleteSpace E q
                        letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
                          fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
                        letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
                          fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
                        letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
                          fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
                        let toQ := ψ.comp SU2HilbertTrace.toMatrix
                        let pos (t : ℝ) : Completion.PositiveTime :=
                          ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                        let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
                          actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, pos p.1)
                        let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
                            PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                          WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
                        (∀ᵐ z ∂volume.restrict W, ∀ n j,
                          Aq n j z - Bc j z =
                            ∑ k, M z k j • frame z (Xend (A₁ n) (π₀ n z) k))) ∧
                      ∀ (n : ℕ) (a₀ b₀ err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                        Good (A₁ n) a₀ b₀ err v → a₀ ≤ a n → b n ≤ b₀ →
                        let τ := volume.restrict V
                        let m₀ := ((volume : Measure ℝ).restrict (Icc a₀ b₀)).prod (endBaseVolume K ν e)
                        let Z₁ := Lp ℍᵣ 2 τ
                        (∃ W₁ b' : Z₁, ∃ R : Fin 4 → Z₁,
                        (∀ i, MemLp (⇑(R i)) 2 τ) ∧ MemLp (⇑W₁) 2 τ ∧
                        (⇑W₁ =ᵐ[τ] fun u => frame u ((v (π₀ n u)).1)) ∧
                        (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
                        ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (125 * err) ∧
                        (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                          16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * err) ∧
                        (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
                        (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                          Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(v p).2‖ ^ 2 ∂m₀) ∧
                        ((∀ᵐ z ∂τ, b₀ - 6 ≤ (π₀ n z).1) →
                          (1 + b₀ - a₀) * ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (216 * Real.exp 6 * err)) ∧
                        (∀ n₂ N₂ : ℕ, a₀ ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                          (N₂ : ℝ) - 1 < b₀ → N₂ - (n₂ + 1) - 3 ≤ t₀ n → t₀ n < N₂ - 3 →
                          let L : ℝ := ↑(n₂ + 1 : ℕ)
                          L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                            Real.sqrt (25 * err)) ∧
                        ∀ φ : E4 → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                        let u := fun i z => fderiv ℝ φ z (eᵢ i) + Bc i z * φ z - φ z * Aq n i z
                        let g₁ := fun i j z => density z * (Glocal z)⁻¹ j i
                        (∀ i, MemLp (u i) 2 τ) ∧
                        (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
                        Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
                        (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0))
      ∃ Good, ChooseChart Good ∧
      ∃ (R : ℕ) (err : ℕ × ℕ → ℝ)
        (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
        (Emax : ℝ),
              (∀ u n : ℕ, R ≤ u → u ≤ n →
                (N n : ℝ) - 1 < b' n ∧ Good (A n) (u : ℝ) (b' n) (err (u, n)) (vrow (u, n))) ∧
        (∀ i p, raw i (enc e p) = (vrow i p).1) ∧
              (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
                Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
        0 ≤ Emax ∧ (∀ u n : ℕ, R ≤ u → u ≤ n →
          let m₀ := ((volume : Measure ℝ).restrict (Icc (u : ℝ) (b' n))).prod (endBaseVolume K ν e)
          0 ≤ err (u,n) ∧ err (u,n) ≤ Emax ∧ MemLp (fun p => (vrow (u,n) p).2) 2 m₀ ∧
          (∫ p, (1 + p.1 - (u : ℝ)) * ‖(vrow (u,n) p).2‖ ^ 2 ∂m₀) ≤ 25 * err (u,n)) ∧
        ∀ δ : ℝ, 0 < δ → ∃ A₀ ≥ R, ∀ a ≥ A₀, ∀ n ≥ a,
          let m₀ := ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b' n))).prod (endBaseVolume K ν e)
          err (a,n) ≤ δ ∧
            (∫ p, (1 + p.1 - (a : ℝ)) * ‖(vrow (a,n) p).2‖ ^ 2 ∂m₀) ≤ 25 * δ
    ∃ raw g : Bool → (ℕ × ℕ) → E4 → Quat,
      (∀ e, Result e (raw e) (g e)) ∧
    ∃ A : ℕ, 3 ≤ A ∧ ∀ a ≥ A,
    let k := fun n : ℕ => n + a
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ),
    let φ := fun i => k (σ i)
    let Y := fun e => EndBase K e
    let g' := fun e i (p : ℝ × Y e) => g e (a, φ i) (enc e p)
    StrictMono σ ∧ StrictMono φ ∧ (∀ i, a ≤ φ i) ∧
    (∀ e, ε e = 1 ∨ ε e = -1) ∧
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    (∀ i e, ∀ d : ℕ, d < L (φ i) → ∀ s : ↥(Icc (3 : ℝ) 4), ∀ y : Y e,
      ∀ r ∈ Icc (0 : ℝ) 1,
        let w := g' e i (s.val + ((j₀ (φ i) + d - 3 : ℕ) : ℝ), y)
        let v := (1 - r) • (ε e • w) + r • (1 : Quat)
        5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) ∧
    (∀ i e,
      let n := φ i
      let Q := q n
      let V := fun t y => (1 - Q t) • (ε e • g' e i (t, y)) + Q t • (1 : Quat)
      let p := fun t y => ‖V t y‖⁻¹ • V t y
      ContDiff ℝ ∞ Q ∧
      (∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y e,
        5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
      (∀ t : ℝ, t ≤ (j₀ n : ℝ) + 1 / 8 →
        Q t = 0 ∧ deriv Q t = 0 ∧ ∀ y : Y e,
          p t y = ‖g' e i (t, y)‖⁻¹ • (ε e • g' e i (t, y))) ∧
      (∀ t : ℝ, (N n : ℝ) - 13 / 4 ≤ t →
        Q t = 1 ∧ deriv Q t = 0 ∧ ∀ y : Y e, p t y = 1) ∧
      ∀ (t : ℝ) (y : Y e), Q t = 1 → deriv Q t = 0 →
        ∀ r X : Fin 4 → Quat, (∀ k, (X k).re = 0) →
        let w := ε e • g' e i (t, y)
        let D := fun k => (1 - Q t) • (ε e • r k) - Q t • X k +
          (if k = 0 then deriv Q t else 0) • (1 - w)
        let b := fun k =>
          -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
        p t y = 1 ∧ b = X) ∧
    ∀ i (d : ℕ), d < L (φ i) →
      let n := φ i
      let j := j₀ n + d
      ∀ (O : Set (EuclideanSpace ℝ (Fin 4))) (s : EuclideanSpace ℝ (Fin 4) → ℝ), IsOpen O → ContDiffOn ℝ ∞ s O →
        MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
        let Q := fun z => q n (s z + (j : ℝ) - 3)
        ContDiffOn ℝ ∞ Q O ∧
        ∀ z ∈ O, 0 ≤ Q z ∧ Q z ≤ 1 ∧
          Q z = ((j : ℝ) - (j₀ n : ℝ) + θ (s z)) / (L n : ℝ) ∧
          (L n : ℝ) • fderiv ℝ Q z = fderiv ℝ (θ ∘ s) z := by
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
    hsmall htimed hboundary Bundle₀ J₁ H₁ Phys A hPhys v Cbound hv hPlus ψ hψ J₀
  obtain ⟨N, hN, henergy, b', raw, g, hRes, hramp⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalOneActualSequenceSuppliesTheWholeProtectedRampOnBothEnds.one_actual_sequence_supplies_the_whole_protected_ramp_on_both_ends
      m hm x hx ν ell hν hell R F₀ hR hF S hG hMeasured c hc B hB hNormal hFlat hFrames
      X value further D Ω htable P V hcP hf γ ε C M L B₁ b phase hLattice y₀ a z F W H
      htrace hH ht hsmall htimed hboundary A hPhys v Cbound hv hPlus ψ hψ J₀
  refine ⟨N, hN, henergy, b', raw, g, ?_, hramp⟩
  intro e
  obtain ⟨hrep, hunit, Good, hchart, R₀, err, vrow, Emax, hgood, hraw,
    hdiag, hmax, hbound⟩ := hRes e
  refine ⟨hrep, hunit, Good, hchart, R₀, err, vrow, Emax, hgood, hraw,
    hdiag, hmax, hbound, ?_⟩
  intro δ hδ
  obtain ⟨A₀, hA₀, herr⟩ := uniformError R₀ err hdiag δ hδ
  refine ⟨A₀, hA₀, ?_⟩
  intro u₀ hu n hn
  have hsmall' := herr u₀ hu n hn
  exact ⟨hsmall', (hbound u₀ n (hA₀.trans hu) hn).2.2.2.trans
    (mul_le_mul_of_nonneg_left hsmall' (by norm_num))⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 1 < ν → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), ∀ hG : S.GeometryConditions, Measured S →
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
    ∀ (v : ℕ → Lp ActualReadVector 2 S.measure) (Cbound : ℝ),
      (∀ n, ((fun p => v n p) =ᵐ[S.measure] readOriginalFullCurvature S (H n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H' : ASDClosedGraph.TwoForm S.bundle), sameNativeWeakCurvature S (y₀ n) H' →
        ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H') q‖ ≤ Cbound) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)),
    let disk := d
    let a := y₀
    let G := S.completion
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let μ := S.measure
    let H := ASDAdjoint.CovariantTensor E 1
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let trivAt := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    let valid := fun i : I => Sum.elim
      (fun a : P => (extChartAt (𝓡 4) a).target ∩
        ((extChartAt (𝓡 4) a).symm ⁻¹' (trivAt a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i
    let Amb := Completion.Ambient disk
    let X := Model 4;
      let L := fun n : ℕ => n + 1
      let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
      ∃ N : ℕ → ℕ,
        (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) ∧
        (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (a n) p ∂μ)
          ≤ (1/4 : ℝ)^n) ∧
    ∃ b' : ℕ → ℝ,
    let st := fun e (y : EndBase K e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let enc := fun e (p : ℝ × EndBase K e) => J₀.symm (p.1, st e p.2)
    let Result := fun (e : Bool) (raw g : (ℕ × ℕ) → E4 → Quat) =>
      let Y := EndBase K e
      (∀ n : ℕ × ℕ,
          (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
            (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
          ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
            (F Y : E4 → Quat), IsOpen U →
            (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
            (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
            ContinuousOn F U → ContinuousOn Y U →
            (∀ z ∈ U, ‖Y z‖ = 1) →
            (∀ᵐ z ∂volume.restrict U,
              F z = A z (raw n (χ z)) * (Y z)⁻¹) →
            ContinuousOn (g n ∘ χ) U ∧
            ContinuousOn (g n) (χ '' U) ∧
            (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
            ∀ z ∈ U,
              A z (g n (χ z)) = F z * Y z ∧
              ‖g n (χ z)‖ = ‖F z‖ ∧
              (F z ≠ 0 →
                (‖F z‖⁻¹ • F z) * Y z =
                  ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) ∧
      (∃ a₀ : ℕ, 3 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N n →
        ∀ t : ℝ, (j : ℝ) ≤ t → t ≤ (j : ℝ) + 1 → ∀ y : Y,
          1 / 2 ≤ ‖g (a, n) (enc e (t, y))‖ ∧ ‖g (a, n) (enc e (t, y))‖ ≤ 2) ∧
      let ChooseChart := fun (Good : H → ℝ → ℝ → ℝ →
          (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop) =>
        (∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
          ActualUncutEndRead S e c →
          let j := fun x : NativeEndCylinder K e => (c x).val
          let dEnd := endTimeProduct K e
          let Uend := nativeEndRegion S.completion e
          ∃ θ : NativeP S → ℝ × EndBase K e,
            Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
            IsOpen Uend ∧ ContinuousOn θ Uend ∧
          let m := ASDGeometry.openEndMap (d := disk) e
          let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
          let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
          let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
          let Fend : Y₀ → Amb := fun y =>
            m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
          let _u : X₀ → P := fun x =>
            (c (x.2, ⟨x.1.val, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) x.1.property.1⟩)).val
          ∀ p : Y₀, p ∈ closure (Set.range ι) →
            actualCompletedHeight disk (Fend p) ∈ Set.Icc (3 : ℝ) 4 ∧
            Fend p ∈ Set.range m ∧
            ∀ i : I, base i = Fend p →
            ∀ (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
              (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
              0 < R →
              Metric.closedBall (ctr i) R ⊆ valid i →
              0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
              α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
              let charts := fun s => S.atlas.charts s
              let coord := fun a : P => extChartAt (𝓡 4) a
              let c₀ := ctr i
              let Ω := Metric.ball c₀ R
              let _Wphys : Set P := Sum.elim
                (fun a : P => (coord a).source ∩ ((coord a) ⁻¹' Ω))
                (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
                  dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
              let D := Sum.elim (fun a : P => (coord a).target)
                (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
              let _d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
                (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
                  (S.metricData.normalConnections s)) i

              let ord := fun j : P ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
              let above := fun (j : P ⊕ Completion.Surface disk) (z : Model 4) (q : P) =>
                Sum.elim (fun a : P => (coord a).symm z = q)
                  (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                    ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
              (∀ k z, α (integerDeck (ord i) k z) = c₀ + integerDeck (ord i) k (α z - c₀)) →
              let mid := {p : P |
                (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
                  1 < actualCompletedHeight disk p.val) ∧
                5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
              ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
              t < 1 →
            let F := ℝ × Model 3
            let st := fun y : Y =>
              stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
            let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
            ∀ (y : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
              (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
              (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
              (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
            SameFullPhysicalInput S y Fraw hG i R sgn g A D₀ →
              let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
              let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
              Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal T → (∀ z ∈ T, (Glocal z).PosDef) →
                  SameOriginalChartRows S y i R A →
              let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
              ∃ density : E4 → ℝ, density 0 = 1 ∧
                ContDiffOn ℝ ∞ density T ∧ (∀ z ∈ T, 0 < density z) ∧
                ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
                    ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                      let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                      Z = Z₀ ∧ volume Z = 0 ∧
                      ∃ ρ : ℝ, 0 < ρ ∧
                        let U := Metric.ball (0 : X) ρ
                        let V := U \ Z
                        let W := U ∩ α ⁻¹' D
                        U ⊆ T ∧
                        IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                        volume.restrict V = volume.restrict U ∧
                        ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
                        let a := fun n => (t₀ n : ℝ) - 1
                        let b := fun n => (t₀ n : ℝ) + 2
                  let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
                  ∀ f : ℕ → P → P,
                  (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) →
                  (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                    ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                      (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                        ASDGeometry.openEndMap (d := disk) e
                          (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
                  ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
                    (∀ q : Quaternion ℝ,
                      ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                      ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                      ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
                  ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                    (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                      F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
                  let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                    actualCompletedHeight disk p.val < 129 / 32}
                  ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
                    (∀ n, ∀ p ∈ band, B n p =
                      originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (A₁ n) p) →
                    let Aq := fun n j z => ψ (ASDAdjoint.modelMatrix (F₀ n j z))
                    (∀ n i, ContinuousOn (Aq n i) T) →
                    let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                    ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                      (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                      (π₀ : ℕ → E4 → ℝ × Y),
                      let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, st (π₀ n z).2)
                      (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                      (∀ z ∈ T, ∀ j k,
                        dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                      (∀ n, ∀ z ∈ W, ∀ J : E4 ≃L[ℝ] F,
                        ContDiffAt ℝ 1 (J.symm ∘ χ n) z ∧
                          (fderiv ℝ (J.symm ∘ χ n) z).IsInvertible) ∧
                      (∀ x : Quaternion ℝ, ContinuousOn (fun z => frame z x) W) ∧
                      (∀ n, MapsTo (π₀ n) W (Ioo (a n) (b n) ×ˢ univ)) ∧
                      (∀ n, Measurable (π₀ n) ∧
                        Measure.map (π₀ n) (volume.restrict W) ≤
                          C • (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e))) ∧
                        (∀ z ∈ W, frame z 1 = 1) ∧
                        (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                          ∀ x : X₀, ι x ∈ H →
                            ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                              ∀ n, π₀ n z = (x.1.val + s n, x.2)) ∧
                      (∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                        (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                        (∀ z ∈ W, (M z)ᵀ * M z = t ^ 2 • Glocal z) ∧
                        letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
                          fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
                        letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
                          fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
                        letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
                          fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
                        letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
                          fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
                        letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
                          fun q => ASDAdjoint.fiberFiniteDimensional E q
                        letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
                          fun q => ASDAdjoint.fiberCompleteSpace E q
                        letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
                          fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
                        letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
                          fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
                        letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
                          fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
                        let toQ := ψ.comp SU2HilbertTrace.toMatrix
                        let pos (t : ℝ) : Completion.PositiveTime :=
                          ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                        let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
                          actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, pos p.1)
                        let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
                            PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                          WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
                        (∀ᵐ z ∂volume.restrict W, ∀ n j,
                          Aq n j z - Bc j z =
                            ∑ k, M z k j • frame z (Xend (A₁ n) (π₀ n z) k))) ∧
                      ∀ (n : ℕ) (a₀ b₀ err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                        Good (A₁ n) a₀ b₀ err v → a₀ ≤ a n → b n ≤ b₀ →
                        let τ := volume.restrict V
                        let m₀ := ((volume : Measure ℝ).restrict (Icc a₀ b₀)).prod (endBaseVolume K ν e)
                        let Z₁ := Lp ℍᵣ 2 τ
                        (∃ W₁ b' : Z₁, ∃ R : Fin 4 → Z₁,
                        (∀ i, MemLp (⇑(R i)) 2 τ) ∧ MemLp (⇑W₁) 2 τ ∧
                        (⇑W₁ =ᵐ[τ] fun u => frame u ((v (π₀ n u)).1)) ∧
                        (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
                        ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (125 * err) ∧
                        (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                          16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * err) ∧
                        (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
                        (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                          Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(v p).2‖ ^ 2 ∂m₀) ∧
                        ((∀ᵐ z ∂τ, b₀ - 6 ≤ (π₀ n z).1) →
                          (1 + b₀ - a₀) * ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (216 * Real.exp 6 * err)) ∧
                        (∀ n₂ N₂ : ℕ, a₀ ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                          (N₂ : ℝ) - 1 < b₀ → N₂ - (n₂ + 1) - 3 ≤ t₀ n → t₀ n < N₂ - 3 →
                          let L : ℝ := ↑(n₂ + 1 : ℕ)
                          L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                            Real.sqrt (25 * err)) ∧
                        ∀ φ : E4 → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                        let u := fun i z => fderiv ℝ φ z (eᵢ i) + Bc i z * φ z - φ z * Aq n i z
                        let g₁ := fun i j z => density z * (Glocal z)⁻¹ j i
                        (∀ i, MemLp (u i) 2 τ) ∧
                        (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
                        Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
                        (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0))
      ∃ Good, ChooseChart Good ∧
      ∃ (R : ℕ) (err : ℕ × ℕ → ℝ)
        (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
        (Emax : ℝ),
              (∀ u n : ℕ, R ≤ u → u ≤ n →
                (N n : ℝ) - 1 < b' n ∧ Good (A n) (u : ℝ) (b' n) (err (u, n)) (vrow (u, n))) ∧
        (∀ i p, raw i (enc e p) = (vrow i p).1) ∧
              (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
                Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
        0 ≤ Emax ∧ (∀ u n : ℕ, R ≤ u → u ≤ n →
          let m₀ := ((volume : Measure ℝ).restrict (Icc (u : ℝ) (b' n))).prod (endBaseVolume K ν e)
          0 ≤ err (u,n) ∧ err (u,n) ≤ Emax ∧ MemLp (fun p => (vrow (u,n) p).2) 2 m₀ ∧
          (∫ p, (1 + p.1 - (u : ℝ)) * ‖(vrow (u,n) p).2‖ ^ 2 ∂m₀) ≤ 25 * err (u,n)) ∧
        ∀ δ : ℝ, 0 < δ → ∃ A₀ ≥ R, ∀ a ≥ A₀, ∀ n ≥ a,
          let m₀ := ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b' n))).prod (endBaseVolume K ν e)
          err (a,n) ≤ δ ∧
            (∫ p, (1 + p.1 - (a : ℝ)) * ‖(vrow (a,n) p).2‖ ^ 2 ∂m₀) ≤ 25 * δ
    ∃ raw g : Bool → (ℕ × ℕ) → E4 → Quat,
      (∀ e, Result e (raw e) (g e)) ∧
    ∃ A : ℕ, 3 ≤ A ∧ ∀ a ≥ A,
    let k := fun n : ℕ => n + a
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ),
    let φ := fun i => k (σ i)
    let Y := fun e => EndBase K e
    let g' := fun e i (p : ℝ × Y e) => g e (a, φ i) (enc e p)
    StrictMono σ ∧ StrictMono φ ∧ (∀ i, a ≤ φ i) ∧
    (∀ e, ε e = 1 ∨ ε e = -1) ∧
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    (∀ i e, ∀ d : ℕ, d < L (φ i) → ∀ s : ↥(Icc (3 : ℝ) 4), ∀ y : Y e,
      ∀ r ∈ Icc (0 : ℝ) 1,
        let w := g' e i (s.val + ((j₀ (φ i) + d - 3 : ℕ) : ℝ), y)
        let v := (1 - r) • (ε e • w) + r • (1 : Quat)
        5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) ∧
    (∀ i e,
      let n := φ i
      let Q := q n
      let V := fun t y => (1 - Q t) • (ε e • g' e i (t, y)) + Q t • (1 : Quat)
      let p := fun t y => ‖V t y‖⁻¹ • V t y
      ContDiff ℝ ∞ Q ∧
      (∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y e,
        5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
      (∀ t : ℝ, t ≤ (j₀ n : ℝ) + 1 / 8 →
        Q t = 0 ∧ deriv Q t = 0 ∧ ∀ y : Y e,
          p t y = ‖g' e i (t, y)‖⁻¹ • (ε e • g' e i (t, y))) ∧
      (∀ t : ℝ, (N n : ℝ) - 13 / 4 ≤ t →
        Q t = 1 ∧ deriv Q t = 0 ∧ ∀ y : Y e, p t y = 1) ∧
      ∀ (t : ℝ) (y : Y e), Q t = 1 → deriv Q t = 0 →
        ∀ r X : Fin 4 → Quat, (∀ k, (X k).re = 0) →
        let w := ε e • g' e i (t, y)
        let D := fun k => (1 - Q t) • (ε e • r k) - Q t • X k +
          (if k = 0 then deriv Q t else 0) • (1 - w)
        let b := fun k =>
          -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
        p t y = 1 ∧ b = X) ∧
    ∀ i (d : ℕ), d < L (φ i) →
      let n := φ i
      let j := j₀ n + d
      ∀ (O : Set (EuclideanSpace ℝ (Fin 4))) (s : EuclideanSpace ℝ (Fin 4) → ℝ), IsOpen O → ContDiffOn ℝ ∞ s O →
        MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
        let Q := fun z => q n (s z + (j : ℝ) - 3)
        ContDiffOn ℝ ∞ Q O ∧
        ∀ z ∈ O, 0 ≤ Q z ∧ Q z ≤ 1 ∧
          Q z = ((j : ℝ) - (j₀ n : ℝ) + θ (s z)) / (L n : ℝ) ∧
          (L n : ℝ) • fderiv ℝ Q z = fderiv ℝ (θ ∘ s) z := the_very_same_protected_ramp_has_arbitrarily_small_weighted_cost.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameProtectedRampHasArbitrarilySmallWeightedCost

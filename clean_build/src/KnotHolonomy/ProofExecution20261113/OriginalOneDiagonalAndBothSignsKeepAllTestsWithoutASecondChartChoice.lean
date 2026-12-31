import KnotHolonomy.ProofExecution20261113.OriginalTheBoundedCostTableKeepsEveryTestBeforeSelectingTheTwoSigns
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignsProtectTheWholeLastRampOfTheActualSequence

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
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open scoped ENNReal
open KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
local notation "E4" => KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure.AffineSpace4
open KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalFullPerturbedBodyHasItsActualEnergyControl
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
open scoped Bundle NNReal
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2BoundaryPlane
open SingularAnalysis.FixedCone BoundaryTransport
open KnotHolonomy.FullContracts20261013.FloerPerturbations

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalChosenInverseScaledFieldsHaveSubcriticalLocalCurvatureReads
open OriginalASDOriginalOrbitsReduceToTheirLiteralGaugeComposition
open OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
open OriginalTheSameSmoothShiftPassesToTheFullPhysicalConnectionWithAllTranslatedJets
open OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature
open OriginalBothRampScalesVanishForEveryChoiceOfTheLateShift
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference
open KnotHolonomy.ProofExecution20261113.OriginalTheBoundedCostTableKeepsEveryTestBeforeSelectingTheTwoSigns
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignsProtectTheWholeLastRampOfTheActualSequence

open private universalMovingTest from
  KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest

namespace KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalAndBothSignsKeepAllTestsWithoutASecondChartChoice

universe u

theorem one_diagonal_and_both_signs_keep_all_tests_without_a_second_chart_choice :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let _g := S.metricData.metric
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let _W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let _mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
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
    let TF := ASDClosedGraph.TwoForm E
    let _Tan := TangentSpace (𝓡 4) (M := P)
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    1 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V₁ : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V₁ path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)),
    (∀ N : ℕ → ℕ, (∀ n, n + 1 ≤ N n) →
      ∃ b' : ℕ → ℝ, ∀ e : Bool,
      let Y := EndBase K e
      ∀ θ : NativeP S → ℝ × Y,
      (∀ x, θ (c e x).val = endTimeProduct K e x) →
      ∀ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
      (∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E) (F₀ : ASDClosedGraph.TwoForm E),
      A.val.val = CobordismPerturbations.coreConnection S α →
      ASDClosedGraph.CurvatureRepresents E A.val.val F₀ →
      let d := fun q : P => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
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
      let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)
      ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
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
        ∃ v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ), Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) →
          ∃ R : ℕ, ∃ err : ℕ × ℕ → ℝ, ∃ vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ),
            (∀ u n : ℕ, R ≤ u → u ≤ n →
              (N n : ℝ) - 1 < b' n ∧ Good (A n) (u : ℝ) (b' n) (err (u, n)) (vrow (u, n))) ∧
            (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
              Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
            (∃ Emax : ℝ, 0 < Emax ∧ ∀ u n : ℕ, R ≤ u → u ≤ n →
              0 ≤ err (u, n) ∧ err (u, n) ≤ Emax)) →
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
      ∃ Good : H → ℝ → ℝ → ℝ →
          (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
        universalMovingTest S e ψ Good ∧
      ∃ (R : ℕ) (err : ℕ × ℕ → ℝ)
        (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
        (Emax : ℝ),
              (∀ u n : ℕ, R ≤ u → u ≤ n →
                (N n : ℝ) - 1 < b' n ∧ Good (A n) (u : ℝ) (b' n) (err (u, n)) (vrow (u, n))) ∧
        (∀ i p, raw i (enc e p) = (vrow i p).1) ∧
              (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
                Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
        0 ≤ Emax ∧ ∀ u n : ℕ, R ≤ u → u ≤ n →
          let m₀ := ((volume : Measure ℝ).restrict (Icc (u : ℝ) (b' n))).prod (endBaseVolume K ν e)
          0 ≤ err (u,n) ∧ err (u,n) ≤ Emax ∧ MemLp (fun p => (vrow (u,n) p).2) 2 m₀ ∧
          (∫ p, (1 + p.1 - (u : ℝ)) * ‖(vrow (u,n) p).2‖ ^ 2 ∂m₀) ≤ 25 * err (u,n)
    ∃ raw g : Bool → (ℕ × ℕ) → E4 → Quat,
      (∀ e, Result e (raw e) (g e)) ∧
    ∃ A : ℕ, 3 ≤ A ∧ ∀ a ≥ A,
    let X := fun e => ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
    let Y := fun _ : Bool => ↥(Set.Icc (3 : ℝ) 4) × UnitS3
    let _ι := fun e (x : X e) => ((x.1, x.2.val) : Y e)
    let t := fun n : ℕ => N n - (n + 1) - 3
    let τ := fun e (x : X e) => x.1.val
    let p₀ := fun e (x : X e) => x.2
    let k := fun n : ℕ => n + a
    let L := fun n => k n + 1
    let idx := fun n => (a, k n)
    let pointAt := fun e (n d : ℕ) (x : X e) => enc e (τ e x + ((t (k n) + d - 3 : ℕ) : ℝ), p₀ e x)
    let w := fun e n d x => g e (idx n) (pointAt e n d x)
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      StrictMono (fun i => k (σ i)) ∧ (∀ i, a ≤ k (σ i)) ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys g h Emap W U mid
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro TF Tan plus hν hG hNormal hFlat hFrames hMeasured hk
    a R v Cbound hSource hPlus Z value further BN body htable
    P₁ V₁ hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero A hA
    ψ hψ c hc J₀ hdiag L F
  obtain ⟨N, hN, hTail, signs⟩ :=
    the_two_signs_protect_the_whole_last_ramp_of_the_actual_sequence
      S hν hG hNormal hFlat hFrames hMeasured hk
      a R v Cbound hSource hPlus Z value further BN body htable
      P₁ V₁ hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero A hA
  have hstep : ∀ n, n + 1 ≤ N n := by
    intro n
    exact (Nat.le_add_left (L n) n).trans
      ((Nat.le_add_right _ 12).trans ((Nat.le_add_right _ _).trans (hN n)))
  obtain ⟨b', hb⟩ := hdiag N hstep
  refine ⟨N, hN, hTail, b', ?_⟩
  intro st enc Result
  have both := fun (e : Bool) =>
    the_bounded_cost_table_keeps_every_test_before_selecting_the_two_signs
      S hG hFlat hν e ψ hψ c hc hNormal hFrames hMeasured hk a R v Cbound hSource hPlus
      Z value further BN body htable P₁ V₁ hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero A hA
      J₀ N b' (hb e)
  choose raw g hboth using both
  have hp := fun e => (hboth e).1
  have hunit := fun e => (hboth e).2.1
  refine ⟨raw, g, ?_, signs ψ hψ c hc J₀ raw g hp hunit ?_⟩
  · intro e
    obtain ⟨Good, hStrong, _, table⟩ := (hboth e).2.2
    exact ⟨hp e, hunit e, Good, hStrong, table⟩
  · intro e
    obtain ⟨Good, _, hchoose, R₀, err, vrow, Emax, hgood, hraw, _, hE, hcost⟩ :=
      (hboth e).2.2
    refine ⟨Good, hchoose, R₀, (fun i => b' i.2), err, vrow, Emax, hgood, hraw, hE, ?_⟩
    intro u n hu hn
    exact (hcost u n hu hn).2.1

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let _g := S.metricData.metric
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let _W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let _mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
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
    let TF := ASDClosedGraph.TwoForm E
    let _Tan := TangentSpace (𝓡 4) (M := P)
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    1 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V₁ : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V₁ path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)),
    (∀ N : ℕ → ℕ, (∀ n, n + 1 ≤ N n) →
      ∃ b' : ℕ → ℝ, ∀ e : Bool,
      let Y := EndBase K e
      ∀ θ : NativeP S → ℝ × Y,
      (∀ x, θ (c e x).val = endTimeProduct K e x) →
      ∀ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
      (∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E) (F₀ : ASDClosedGraph.TwoForm E),
      A.val.val = CobordismPerturbations.coreConnection S α →
      ASDClosedGraph.CurvatureRepresents E A.val.val F₀ →
      let d := fun q : P => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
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
      let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)
      ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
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
        ∃ v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ), Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) →
          ∃ R : ℕ, ∃ err : ℕ × ℕ → ℝ, ∃ vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ),
            (∀ u n : ℕ, R ≤ u → u ≤ n →
              (N n : ℝ) - 1 < b' n ∧ Good (A n) (u : ℝ) (b' n) (err (u, n)) (vrow (u, n))) ∧
            (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
              Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
            (∃ Emax : ℝ, 0 < Emax ∧ ∀ u n : ℕ, R ≤ u → u ≤ n →
              0 ≤ err (u, n) ∧ err (u, n) ≤ Emax)) →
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
      ∃ Good : H → ℝ → ℝ → ℝ →
          (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
        universalMovingTest S e ψ Good ∧
      ∃ (R : ℕ) (err : ℕ × ℕ → ℝ)
        (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
        (Emax : ℝ),
              (∀ u n : ℕ, R ≤ u → u ≤ n →
                (N n : ℝ) - 1 < b' n ∧ Good (A n) (u : ℝ) (b' n) (err (u, n)) (vrow (u, n))) ∧
        (∀ i p, raw i (enc e p) = (vrow i p).1) ∧
              (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
                Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
        0 ≤ Emax ∧ ∀ u n : ℕ, R ≤ u → u ≤ n →
          let m₀ := ((volume : Measure ℝ).restrict (Icc (u : ℝ) (b' n))).prod (endBaseVolume K ν e)
          0 ≤ err (u,n) ∧ err (u,n) ≤ Emax ∧ MemLp (fun p => (vrow (u,n) p).2) 2 m₀ ∧
          (∫ p, (1 + p.1 - (u : ℝ)) * ‖(vrow (u,n) p).2‖ ^ 2 ∂m₀) ≤ 25 * err (u,n)
    ∃ raw g : Bool → (ℕ × ℕ) → E4 → Quat,
      (∀ e, Result e (raw e) (g e)) ∧
    ∃ A : ℕ, 3 ≤ A ∧ ∀ a ≥ A,
    let X := fun e => ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
    let Y := fun _ : Bool => ↥(Set.Icc (3 : ℝ) 4) × UnitS3
    let _ι := fun e (x : X e) => ((x.1, x.2.val) : Y e)
    let t := fun n : ℕ => N n - (n + 1) - 3
    let τ := fun e (x : X e) => x.1.val
    let p₀ := fun e (x : X e) => x.2
    let k := fun n : ℕ => n + a
    let L := fun n => k n + 1
    let idx := fun n => (a, k n)
    let pointAt := fun e (n d : ℕ) (x : X e) => enc e (τ e x + ((t (k n) + d - 3 : ℕ) : ℝ), p₀ e x)
    let w := fun e n d x => g e (idx n) (pointAt e n d x)
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      StrictMono (fun i => k (σ i)) ∧ (∀ i, a ≤ k (σ i)) ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := one_diagonal_and_both_signs_keep_all_tests_without_a_second_chart_choice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalAndBothSignsKeepAllTestsWithoutASecondChartChoice

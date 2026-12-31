import KnotHolonomy.ProofExecution20261113.OriginalOneChosenCostTableGivesItsBoundedRepresentativeAndRetainsTheMeasuredChart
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
open KnotHolonomy.ProofExecution20261113.OriginalOneChosenCostTableGivesItsBoundedRepresentativeAndRetainsTheMeasuredChart
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignsProtectTheWholeLastRampOfTheActualSequence

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameDiagonalAndBothSignsGiveActualRepresentativesOnOneWholeRamp

universe u

theorem the_same_diagonal_and_both_signs_give_actual_representatives_on_one_whole_ramp :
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
    1 < ν → ∀ hG : S.GeometryConditions, ActualFlatNormalConvention S →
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
    let X := Model 4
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
    I chartAt base ctr trivAt valid Amb X ψ hψ c hc J₀ hdiag L F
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
  have both : ∀ e, ∃ raw g, Result e raw g := by
    intro e
    exact one_chosen_cost_table_gives_its_bounded_representative_and_retains_the_measured_chart
      S hG hFlat hν e ψ hψ c hc hNormal hFrames hMeasured hk a R v Cbound hSource hPlus
      Z value further BN body htable P₁ V₁ hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero A hA
      J₀ N b' (hb e)
  choose raw g hboth using both
  refine ⟨raw, g, hboth, signs ψ hψ c hc J₀ raw g
    (fun e => (hboth e).1) (fun e => (hboth e).2.1) ?_⟩
  intro e
  obtain ⟨Good, hchoose, R₀, err, vrow, Emax, hgood, hraw, _, hE, hcost⟩ :=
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
    1 < ν → ∀ hG : S.GeometryConditions, ActualFlatNormalConvention S →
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
    let X := Model 4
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
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := the_same_diagonal_and_both_signs_give_actual_representatives_on_one_whole_ramp.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameDiagonalAndBothSignsGiveActualRepresentativesOnOneWholeRamp

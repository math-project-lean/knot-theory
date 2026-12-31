import KnotHolonomy.ProofExecution20261113.OriginalAllReadsOfOneLandingClockExcludeTheActualLateAlternative
import KnotHolonomy.ProofExecution20261113.OriginalASeparateReadingHeightLeavesTheWholeMovingEnergyTableUnchanged

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 195000
set_option maxHeartbeats 1950000000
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
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalTheUnshiftedPhysicalArrowNeedsOnlyTheSingleEndGaugeReading
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalASDEndHigherGraphAndPhysicalDecay
open scoped Bundle ENNReal NNReal
open OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
open OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalEveryAdmittedWeakGaugeActsOnTheTrueZeroTraceAndLeavesOnlyLocalOrTailJetLoss
open OriginalTheChosenPositiveWeakGaugeJetControlsItsActualActedMatrixInEveryTrueFrame
open OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings
open OriginalTheActualEscapingSamplesAndTheirTrueFirstDerivativesReturnThePhysicalCauchySlots
open OriginalTheEntireGlobalContinuousGaugeHasAllActualLocalJetsAndNeedsOnlyItsTwoExteriorBounds
open OriginalEveryOpenAgreementWithAnActualGaugeDeterminesAllItsNativeWeakJetsOnThatSameOpenSet
open KnotHolonomy.Family.KnotComplement
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open OriginalTheActualPhysicalReadingsSupplyOneGlobalGaugeAndItsEscapingSlot
open OriginalTheVerySameEscapingIndicesSelectAllPhysicalResidualsAfterTheThreshold
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2BoundaryPlane
open SingularAnalysis.FixedCone BoundaryTransport
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open private universalMovingTest from
  KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheEarlierBandRemainsEvenAboveTheFixedCorrection

universe u

theorem only_the_earlier_band_remains_even_above_the_fixed_correction :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let H := ASDAdjoint.CovariantTensor E 1
    let k := S.order - 1
    let End := S.endGeometry
    letI := End.fiberBundle
    letI := End.vectorBundle
    letI := End.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let gmet := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas gmet μ S.reference.val.val S.nativeAdjoint
        1 k (fun _ => 1) a A
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let R' := fun e => originalActualAdjointEndCoefficientLinear E e
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase aRead : ℕ) (N Φ : ℕ → ℕ), 1 ≤ aBase → aBase ≤ aRead → (∀ i, aRead ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ (ε : Bool → ℝ) (g' : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (J₀ : Model 4 ≃L[ℝ] (ℝ × Model 3)),
    let w := fun (e : Bool) (i : ℕ) (p : P) =>
      ε e • g' e (aBase, Φ i) (J₀.symm (χend e p))
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (χend e p).1
      let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
      ‖v‖⁻¹ • v
    let Fits := fun (e : Bool) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (δ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (R' e p (δ p)) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (δ p) v)
    (∀ e i, ∀ p ∈ U e, (aRead : ℝ) + 1 ≤ h p →
      ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ x : ℕ → S.Configuration,
      (∀ j, ∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g j p s)) →
    (∀ j : ℕ, ∀ p : P, (aRead : ℝ) + 1 ≤ h p → (p ∈ U true ∨ p ∈ U false) →
          let i : I := .inl p
          ∃ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Y : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ ∧
            IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
            0 < t ∧ (∀ z, α z = L₀ (L₀.symm c + t • z)) ∧
            α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
            (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∀ s, op (Y z) (F s) = F (g j q s)) ∧
            0 ∈ O) →
    let basis₄ := S4StereographicMetric.basis
    (∀ p₀ : M, ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))) →
    StrictMono Φ →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : ℕ → S.Configuration,
      (∀ n, S.Equivalent (x (φ n)) (z n)) → ¬ CauchySeq z) →
    ∀ density : ℕ → P → ℝ,
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
        (∫ p in {p : P | t ≤ h p}, density j p ∂μ) < η) →
    ∀ A : ℕ → H, (∀ n, Phys (x n) (A n)) →
    letI := G.ambientSecondCountable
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
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let energy := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let upper := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    let Uend := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ Uend e ∧ 5/2 < h p ∧ h p < 129/32}
    ∀ (b' : ℕ → ℝ) (E₀ : ℝ), 0 ≤ E₀ →
    ∀ (vrow : ∀ e : Bool, ℕ × ℕ → ℝ × EndBase Knot e → Quaternion ℝ × F₄),
    let m := fun (a n : ℕ) (e : Bool) =>
      ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b' n))).prod (endBaseVolume Knot ν e)
    (∀ (e : Bool) (n : ℕ), aBase ≤ n →
      MemLp (fun p => (vrow e (aBase, n) p).2) 2 (m aBase n e) ∧
      (∫ p, (1 + p.1 - (aBase : ℝ)) * ‖(vrow e (aBase, n) p).2‖ ^ 2 ∂m aBase n e) ≤ 25 * E₀) →
    (∀ n, (∫ p in upper (N n - L n - 4), energy (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
    let TF := ASDClosedGraph.TwoForm E
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    1 < ν → ActualFlatNormalConvention S → S.BoundaryIsFlat → ActualSourceFrameReads S → 0 < k →
    ∀ (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (x n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (x n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data Knot) (Vout : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family Vout path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (x i)) →
    (∀ e, ε e = 1 ∨ ε e = -1) →
    ∀ (raw : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (Good : ∀ e : Bool, H → ℝ → ℝ → ℝ → (ℝ × EndBase Knot e → Quaternion ℝ × F₄) → Prop)
      (err : Bool → ℕ × ℕ → ℝ),
    let enc := fun e (p : ℝ × EndBase Knot e) => J₀.symm (p.1, σ e p.2)
    (∀ e, universalMovingTest S e ψ₀ (Good e)) →
    (∀ e n p, raw e n (enc e p) = (vrow e n p).1) →
            (∀ e, ∀ n : ℕ × ℕ,
                  ∀ (V : Set (Model 4)) (χ : (Model 4) → (Model 4)) (A : (Model 4) → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                    (F Y : (Model 4) → Quaternion ℝ), IsOpen V →
                    (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
                    (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
                    ContinuousOn F V → ContinuousOn Y V →
                    (∀ z ∈ V, ‖Y z‖ = 1) →
                    (∀ᵐ z ∂volume.restrict V,
                      F z = A z (raw e n (χ z)) * (Y z)⁻¹) →
                    ContinuousOn (g' e n ∘ χ) V ∧
                    ContinuousOn (g' e n) (χ '' V) ∧
                    (g' e n =ᵐ[volume.restrict (χ '' V)] raw e n) ∧
                    ∀ z ∈ V,
                      A z (g' e n (χ z)) = F z * Y z ∧
                      ‖g' e n (χ z)‖ = ‖F z‖ ∧
                      (F z ≠ 0 →
                        (‖F z‖⁻¹ • F z) * Y z =
                          ‖A z (g' e n (χ z))‖⁻¹ • A z (g' e n (χ z)))) →
            (∀ e, ∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N m →
              (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
              Good e (A m) (aBase : ℝ) (b' m) (err e (aBase, m)) (vrow e (aBase, m))) →
            (∀ e, ∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
              ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : EndBase Knot e,
                1 / 2 ≤ ‖g' e (aBase, n) (enc e (t, y))‖ ∧ ‖g' e (aBase, n) (enc e (t, y))‖ ≤ 2) →
            (∀ e, ∀ i,
              let Q := q (Φ i)
              let H := fun t y => (1 - Q t) • (ε e • g' e (aBase, Φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
              let p := fun t y => ‖H t y‖⁻¹ • H t y
              ContDiff ℝ ∞ Q ∧
              (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : EndBase Knot e,
                5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
    ∃ (u : ℕ → S.Configuration) (B : ℕ → H) (w₀ : ℕ → S.Gauge),
      (∀ i, weakArrow S (w₀ i) (x (Φ i)) (u i) ∧
        S.Equivalent (x (Φ i)) (u i) ∧ Phys (u i) (B i)) ∧
      ∃ (e : Bool) (x₀ : Completion.Ambient disk),
        x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
        ∀ bLate : ℕ, ∃ (ι d I : ℕ → ℕ) (c' : ℕ → ℝ),
        let len := fun n => d n + 1
        let j₀ := fun n => N (d n) - len n - 3
        let Dend := fun n =>
          ∫ p in {p : ℝ × EndBase Knot e | |p.1 - (I n : ℝ)| ≤ 2},
            ‖(vrow e (aBase, d n) p).2‖ ^ 2 ∂m aBase (d n) e
        d = Φ ∘ ι ∧ StrictMono ι ∧ StrictMono d ∧ (∀ n, 0 < c' n) ∧
        (∀ n, aBase ≤ d n ∧ aBase + 2 ≤ I n ∧ bLate ≤ I n ∧
          I n + 4 ≤ N (d n) ∧ len n + 3 ≤ N (d n)) ∧
        (∀ n, 3 ≤ I n) ∧
        Tendsto len atTop atTop ∧
        Tendsto Dend atTop (𝓝 0) ∧
        Tendsto (fun n => (c' n)^2 * Dend n) atTop (𝓝 0) ∧
        (∀ θ₁ : P → ℝ × EndBase Knot e,
          (∀ z, θ₁ (c e z).val = endTimeProduct Knot e z) →
          let Y := EndBase Knot e
          let F := ℝ × Model 3
          let Fcols : Fin 4 → Y → F :=
            Fin.cons (fun _ => (1, 0)) (fun k y =>
              (0, mfderiv (𝓡 3) (𝓡 3) (σ e) y
                (patchedConeFrame (ASDGeometry.endKnot (K := Knot) e) (ν : ℝ) 1 y k)))
          let C₀ := S.boundary e
          let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := Knot) e) (ν : ℝ) 1 y
          let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
            Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
              (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
          let s := fun n => ((I n - 3 : ℕ) : ℝ)
          let W := {u : P | u ∈ U e ∧ 5/2 < actualCompletedHeight disk u.val ∧
            actualCompletedHeight disk u.val < 129/32}
          let π₀ := fun n (p : P) => ((θ₁ p).1 + s n, (θ₁ p).2)
          let g₁ := fun n => g' e (aBase, d n)
          let Q₁ := fun n => q (d n)
          let V₁ := fun n (p : F) =>
            (1 - Q₁ n p.1) • (ε e • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
          let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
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
          let η := ψ₀.comp SU2HilbertTrace.toMatrix
          let r (t : ℝ) : Completion.PositiveTime :=
            ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
          let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
            actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
          let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
              PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
            WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
          let B' := fun k p => η (b₀ k p)
          let A' := fun (A : ASDAdjoint.CovariantTensor E 1) k p => B' k p + Xend A p k
          let χ₀ := fun n z => ((π₀ n z).1, σ e (π₀ n z).2)
          (∀ n, ∀ᵐ z ∂μ, z ∈ W →
            let p := χ₀ n z
            DifferentiableAt ℝ (G₁ n) p ∧
            (∀ k, fderiv ℝ (G₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
              G₁ n p * A' (A (d n)) k (π₀ n z) + Xend (B (ι n)) (π₀ n z) k * G₁ n p = 0))) ∧
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y' : ℕ → S.Configuration)
          (B' : ℕ → H) (yShift : ℕ → S.Configuration) (Bshift : ℕ → H),
        (∀ n : ℕ,
        let a := ((I n - 3 : ℕ) : ℝ)
        let ha : 0 ≤ a := Nat.cast_nonneg _
        (f n).source = Uend e ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        Phys (y' n) (B' n) ∧
        (∀ p ∈ mid e, B' n p =
          c' n • originalActualAdjointTensorPullback E J e (f n) (B (ι n)) p) ∧
        (∀ F : P → P,
          (∀ z : UnitS3 × Completion.PositiveTime, 1 < z.2.val →
            ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
              (F (ASDGeometry.endPoint G e z hz)).val =
                Emap e (originalCylinderTimeShift a ha z)) →
          ∀ p ∈ mid e, B' n p =
            c' n • originalActualAdjointTensorPullback E J e F (B (ι n)) p)) ∧
        (∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) ∧
        (∀ n, Phys (yShift n) (Bshift n) ∧ ∀ p ∈ mid e,
          Bshift n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
        (∀ n, I n < j₀ n) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P X V H k End
  let _ := End.fiberBundle
  let _ := End.vectorBundle
  let _ := End.smoothBundle
  intro I C χ op Tr obs Frame
  let _ : MeasurableSpace P := borel _
  intro gmet μ ctr M proj valid₀ Phys h U R' hg hmeas hν horder
    c hc θ hθ σ χend aBase aRead N Φ ha hab hΦ hN g ρ₀ hρ ε g' J₀ w L j₀ θcut q Y Fits hread
    ψ₀ hψ x hatlas hord
    basis₄ hlifts hmono hbad density hdensity A hA
    Emap energy upper Uend mid b' E₀ hE₀ vrow m hv hsmall
    TF plus hν₁ hNormal hFlat hFrames hk R v Cbound hSource hPlus
    Z value further BN body htable P₁ Vout hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero
    hε raw Good err enc htest henc hglobal hgood hnorm hsafe
  obtain ⟨u, B, w₀, hseq, e, x₀, hside, hheight, hband⟩ :=
    OriginalASeparateReadingHeightLeavesTheWholeMovingEnergyTableUnchanged.a_separate_reading_height_leaves_the_whole_moving_energy_table_unchanged
      S hg hmeas hν horder c hc θ hθ aBase aRead N Φ ha hab hΦ hN
      g ρ₀ hρ ε g' J₀ hread ψ₀ hψ x hatlas hord hlifts hmono hbad density hdensity A hA
      b' E₀ hE₀ vrow hv hsmall
  refine ⟨u, B, w₀, hseq, e, x₀, hside, hheight, ?_⟩
  intro bLate
  obtain ⟨ι, d, center, c', hrow⟩ := hband bLate
  refine ⟨ι, d, center, c', ?_⟩
  intro len jBand Dend
  obtain ⟨hd, hι, hstrict, hpos, hbounds, hthree, hlen, hcost, hscaled, heq,
    f, y', B', yShift, Bshift, hpull, hescape, hshift, halt⟩ := hrow
  refine ⟨hd, hι, hstrict, hpos, hbounds, hthree, hlen, hcost, hscaled, heq,
    f, y', B', yShift, Bshift, hpull, hescape, hshift, ?_⟩
  rcases halt with early | ⟨_, _, hnd, hlate, hc', _, _⟩
  · exact early
  exfalso
  refine OriginalAllReadsOfOneLandingClockExcludeTheActualLateAlternative.all_reads_of_one_landing_clock_exclude_the_actual_late_alternative
    S hν hg hNormal hFlat hFrames hmeas hk
    x R v Cbound hSource hPlus Z value further BN body htable
    P₁ Vout hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero
    A hA N hN hsmall e d center hnd hlate hν₁ (c e) (hc e)
    x₀ hside hheight aBase c' (congrFun hc') ρ₀ ψ₀ hρ hψ
    (fun n => B (ι n)) B' ?_ J₀ (g' e) (ε e) heq
    (Good e) (htest e) b' (err e) (vrow e) (hgood e) horder
    y' (fun n => (hpull n).2.2.2.1) Φ ι hmono hι (fun i => hab.trans (hΦ i)) hd
    hcost hscaled (hε e) (raw e) (henc e) (hglobal e) (hnorm e) (hsafe e) hescape
  intro n F hF p hp
  apply (hpull n).2.2.2.2.2 F hF p
  obtain ⟨⟨z, _, hz⟩, hlo, hhi⟩ := hp
  exact ⟨⟨⟨z, hz⟩, lt_trans (by norm_num : (1 : ℝ) < 5/2) hlo⟩, hlo, hhi⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let H := ASDAdjoint.CovariantTensor E 1
    let k := S.order - 1
    let End := S.endGeometry
    letI := End.fiberBundle
    letI := End.vectorBundle
    letI := End.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let gmet := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas gmet μ S.reference.val.val S.nativeAdjoint
        1 k (fun _ => 1) a A
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let R' := fun e => originalActualAdjointEndCoefficientLinear E e
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase aRead : ℕ) (N Φ : ℕ → ℕ), 1 ≤ aBase → aBase ≤ aRead → (∀ i, aRead ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ (ε : Bool → ℝ) (g' : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (J₀ : Model 4 ≃L[ℝ] (ℝ × Model 3)),
    let w := fun (e : Bool) (i : ℕ) (p : P) =>
      ε e • g' e (aBase, Φ i) (J₀.symm (χend e p))
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (χend e p).1
      let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
      ‖v‖⁻¹ • v
    let Fits := fun (e : Bool) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (δ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (R' e p (δ p)) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (δ p) v)
    (∀ e i, ∀ p ∈ U e, (aRead : ℝ) + 1 ≤ h p →
      ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ x : ℕ → S.Configuration,
      (∀ j, ∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g j p s)) →
    (∀ j : ℕ, ∀ p : P, (aRead : ℝ) + 1 ≤ h p → (p ∈ U true ∨ p ∈ U false) →
          let i : I := .inl p
          ∃ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Y : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ ∧
            IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
            0 < t ∧ (∀ z, α z = L₀ (L₀.symm c + t • z)) ∧
            α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
            (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∀ s, op (Y z) (F s) = F (g j q s)) ∧
            0 ∈ O) →
    let basis₄ := S4StereographicMetric.basis
    (∀ p₀ : M, ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))) →
    StrictMono Φ →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : ℕ → S.Configuration,
      (∀ n, S.Equivalent (x (φ n)) (z n)) → ¬ CauchySeq z) →
    ∀ density : ℕ → P → ℝ,
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
        (∫ p in {p : P | t ≤ h p}, density j p ∂μ) < η) →
    ∀ A : ℕ → H, (∀ n, Phys (x n) (A n)) →
    letI := G.ambientSecondCountable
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
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let energy := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let upper := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    let Uend := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ Uend e ∧ 5/2 < h p ∧ h p < 129/32}
    ∀ (b' : ℕ → ℝ) (E₀ : ℝ), 0 ≤ E₀ →
    ∀ (vrow : ∀ e : Bool, ℕ × ℕ → ℝ × EndBase Knot e → Quaternion ℝ × F₄),
    let m := fun (a n : ℕ) (e : Bool) =>
      ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b' n))).prod (endBaseVolume Knot ν e)
    (∀ (e : Bool) (n : ℕ), aBase ≤ n →
      MemLp (fun p => (vrow e (aBase, n) p).2) 2 (m aBase n e) ∧
      (∫ p, (1 + p.1 - (aBase : ℝ)) * ‖(vrow e (aBase, n) p).2‖ ^ 2 ∂m aBase n e) ≤ 25 * E₀) →
    (∀ n, (∫ p in upper (N n - L n - 4), energy (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
    let TF := ASDClosedGraph.TwoForm E
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    1 < ν → ActualFlatNormalConvention S → S.BoundaryIsFlat → ActualSourceFrameReads S → 0 < k →
    ∀ (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (x n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (x n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data Knot) (Vout : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family Vout path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (x i)) →
    (∀ e, ε e = 1 ∨ ε e = -1) →
    ∀ (raw : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (Good : ∀ e : Bool, H → ℝ → ℝ → ℝ → (ℝ × EndBase Knot e → Quaternion ℝ × F₄) → Prop)
      (err : Bool → ℕ × ℕ → ℝ),
    let enc := fun e (p : ℝ × EndBase Knot e) => J₀.symm (p.1, σ e p.2)
    (∀ e, universalMovingTest S e ψ₀ (Good e)) →
    (∀ e n p, raw e n (enc e p) = (vrow e n p).1) →
            (∀ e, ∀ n : ℕ × ℕ,
                  ∀ (V : Set (Model 4)) (χ : (Model 4) → (Model 4)) (A : (Model 4) → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                    (F Y : (Model 4) → Quaternion ℝ), IsOpen V →
                    (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
                    (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
                    ContinuousOn F V → ContinuousOn Y V →
                    (∀ z ∈ V, ‖Y z‖ = 1) →
                    (∀ᵐ z ∂volume.restrict V,
                      F z = A z (raw e n (χ z)) * (Y z)⁻¹) →
                    ContinuousOn (g' e n ∘ χ) V ∧
                    ContinuousOn (g' e n) (χ '' V) ∧
                    (g' e n =ᵐ[volume.restrict (χ '' V)] raw e n) ∧
                    ∀ z ∈ V,
                      A z (g' e n (χ z)) = F z * Y z ∧
                      ‖g' e n (χ z)‖ = ‖F z‖ ∧
                      (F z ≠ 0 →
                        (‖F z‖⁻¹ • F z) * Y z =
                          ‖A z (g' e n (χ z))‖⁻¹ • A z (g' e n (χ z)))) →
            (∀ e, ∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N m →
              (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
              Good e (A m) (aBase : ℝ) (b' m) (err e (aBase, m)) (vrow e (aBase, m))) →
            (∀ e, ∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
              ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : EndBase Knot e,
                1 / 2 ≤ ‖g' e (aBase, n) (enc e (t, y))‖ ∧ ‖g' e (aBase, n) (enc e (t, y))‖ ≤ 2) →
            (∀ e, ∀ i,
              let Q := q (Φ i)
              let H := fun t y => (1 - Q t) • (ε e • g' e (aBase, Φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
              let p := fun t y => ‖H t y‖⁻¹ • H t y
              ContDiff ℝ ∞ Q ∧
              (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : EndBase Knot e,
                5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
    ∃ (u : ℕ → S.Configuration) (B : ℕ → H) (w₀ : ℕ → S.Gauge),
      (∀ i, weakArrow S (w₀ i) (x (Φ i)) (u i) ∧
        S.Equivalent (x (Φ i)) (u i) ∧ Phys (u i) (B i)) ∧
      ∃ (e : Bool) (x₀ : Completion.Ambient disk),
        x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
        ∀ bLate : ℕ, ∃ (ι d I : ℕ → ℕ) (c' : ℕ → ℝ),
        let len := fun n => d n + 1
        let j₀ := fun n => N (d n) - len n - 3
        let Dend := fun n =>
          ∫ p in {p : ℝ × EndBase Knot e | |p.1 - (I n : ℝ)| ≤ 2},
            ‖(vrow e (aBase, d n) p).2‖ ^ 2 ∂m aBase (d n) e
        d = Φ ∘ ι ∧ StrictMono ι ∧ StrictMono d ∧ (∀ n, 0 < c' n) ∧
        (∀ n, aBase ≤ d n ∧ aBase + 2 ≤ I n ∧ bLate ≤ I n ∧
          I n + 4 ≤ N (d n) ∧ len n + 3 ≤ N (d n)) ∧
        (∀ n, 3 ≤ I n) ∧
        Tendsto len atTop atTop ∧
        Tendsto Dend atTop (𝓝 0) ∧
        Tendsto (fun n => (c' n)^2 * Dend n) atTop (𝓝 0) ∧
        (∀ θ₁ : P → ℝ × EndBase Knot e,
          (∀ z, θ₁ (c e z).val = endTimeProduct Knot e z) →
          let Y := EndBase Knot e
          let F := ℝ × Model 3
          let Fcols : Fin 4 → Y → F :=
            Fin.cons (fun _ => (1, 0)) (fun k y =>
              (0, mfderiv (𝓡 3) (𝓡 3) (σ e) y
                (patchedConeFrame (ASDGeometry.endKnot (K := Knot) e) (ν : ℝ) 1 y k)))
          let C₀ := S.boundary e
          let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := Knot) e) (ν : ℝ) 1 y
          let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
            Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
              (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
          let s := fun n => ((I n - 3 : ℕ) : ℝ)
          let W := {u : P | u ∈ U e ∧ 5/2 < actualCompletedHeight disk u.val ∧
            actualCompletedHeight disk u.val < 129/32}
          let π₀ := fun n (p : P) => ((θ₁ p).1 + s n, (θ₁ p).2)
          let g₁ := fun n => g' e (aBase, d n)
          let Q₁ := fun n => q (d n)
          let V₁ := fun n (p : F) =>
            (1 - Q₁ n p.1) • (ε e • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
          let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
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
          let η := ψ₀.comp SU2HilbertTrace.toMatrix
          let r (t : ℝ) : Completion.PositiveTime :=
            ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
          let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
            actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
          let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
              PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
            WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
          let B' := fun k p => η (b₀ k p)
          let A' := fun (A : ASDAdjoint.CovariantTensor E 1) k p => B' k p + Xend A p k
          let χ₀ := fun n z => ((π₀ n z).1, σ e (π₀ n z).2)
          (∀ n, ∀ᵐ z ∂μ, z ∈ W →
            let p := χ₀ n z
            DifferentiableAt ℝ (G₁ n) p ∧
            (∀ k, fderiv ℝ (G₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
              G₁ n p * A' (A (d n)) k (π₀ n z) + Xend (B (ι n)) (π₀ n z) k * G₁ n p = 0))) ∧
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y' : ℕ → S.Configuration)
          (B' : ℕ → H) (yShift : ℕ → S.Configuration) (Bshift : ℕ → H),
        (∀ n : ℕ,
        let a := ((I n - 3 : ℕ) : ℝ)
        let ha : 0 ≤ a := Nat.cast_nonneg _
        (f n).source = Uend e ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        Phys (y' n) (B' n) ∧
        (∀ p ∈ mid e, B' n p =
          c' n • originalActualAdjointTensorPullback E J e (f n) (B (ι n)) p) ∧
        (∀ F : P → P,
          (∀ z : UnitS3 × Completion.PositiveTime, 1 < z.2.val →
            ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
              (F (ASDGeometry.endPoint G e z hz)).val =
                Emap e (originalCylinderTimeShift a ha z)) →
          ∀ p ∈ mid e, B' n p =
            c' n • originalActualAdjointTensorPullback E J e F (B (ι n)) p)) ∧
        (∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) ∧
        (∀ n, Phys (yShift n) (Bshift n) ∧ ∀ p ∈ mid e,
          Bshift n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
        (∀ n, I n < j₀ n) := only_the_earlier_band_remains_even_above_the_fixed_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheEarlierBandRemainsEvenAboveTheFixedCorrection

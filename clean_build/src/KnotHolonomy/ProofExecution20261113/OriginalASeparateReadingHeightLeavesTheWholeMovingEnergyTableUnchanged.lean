import KnotHolonomy.ProofExecution20261113.OriginalTheLateCostKeepsItsPhysicalRepresentativeForAnyOfTheChosenShifts
import KnotHolonomy.ProofExecution20261113.OriginalTheStripUsesTheVerySameWeakArrowAfterTheTailChoice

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASeparateReadingHeightLeavesTheWholeMovingEnergyTableUnchanged

universe u

theorem a_separate_reading_height_leaves_the_whole_moving_energy_table_unchanged :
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
        ((∀ n, I n < j₀ n) ∨
          ((∀ n, j₀ n ≤ I n ∧ I n < j₀ n + len n ∧ c' n = (len n : ℝ)) ∧
            Tendsto (fun n => c' n • (yShift n).val) atTop (𝓝 0) ∧
            (∀ n, n ≤ d n) ∧
            (∀ n, j₀ n ≤ I n ∧ I n + 4 ≤ N (d n)) ∧
            c' = (fun n => ((d n + 1 : ℕ) : ℝ)) ∧
            Tendsto (fun n => ((d n + 1 : ℕ) : ℝ)^2 * Dend n) atTop (𝓝 0) ∧
            (∀ F : ℕ → P → P,
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                  (F n (ASDGeometry.endPoint G e z hz)).val =
                    Emap e (originalCylinderTimeShift ((I n - 3 : ℕ) : ℝ)
                      (Nat.cast_nonneg _) z)) →
              ∀ n, ∀ p ∈ mid e, B' n p =
                ((d n + 1 : ℕ) : ℝ) •
                  originalActualAdjointTensorPullback E J e (F n) (B (ι n)) p))) := by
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
  obtain ⟨_, htail, hstrip⟩ :=
    OriginalTheStripUsesTheVerySameWeakArrowAfterTheTailChoice.the_strip_uses_the_very_same_weak_arrow_after_the_tail_choice
      S hg hmeas hν horder c hc θ hθ aRead N Φ (ha.trans hab) hΦ hN
      g ρ₀ hρ ε (fun e n => g' e (aBase, n.2)) J₀ hread ψ₀ hψ x hatlas hord
  obtain ⟨γ, hγ, u, B, w₀, _, hw, _, _, _, _, _, _, _, _, _, _, hnext⟩ :=
    OriginalTheLateCostKeepsItsPhysicalRepresentativeForAnyOfTheChosenShifts.the_late_cost_keeps_its_physical_representative_for_any_of_the_chosen_shifts
      S hg hmeas hν horder x Φ g N hN htail hatlas hlifts hmono hbad density hdensity
  have hmap : ∀ i p, (w₀ i).val.1.map p = g i p := by
    intro i p
    rw [(hw i).1]
    exact hγ i p
  have hseq : ∀ i, weakArrow S (w₀ i) (x (Φ i)) (u i) ∧
      S.Equivalent (x (Φ i)) (u i) ∧ Phys (u i) (B i) :=
    fun i => (hw i).2.2
  have heq := hstrip u B A w₀ hmap (fun i => ⟨(hseq i).1, (hseq i).2.2⟩) hA
  obtain ⟨e, x₀, hside, hheight, htable⟩ :=
    hnext A ψ₀ hψ hA aBase b' E₀ hE₀ (fun e n => vrow e (aBase, n)) hv hsmall
  refine ⟨u, B, w₀, hseq, e, x₀, hside, hheight, ?_⟩
  intro bLate
  obtain ⟨ι, d, center, c', hrow⟩ := htable (max bLate (aRead + 2))
  refine ⟨ι, d, center, c', ?_⟩
  intro len jBand Dend
  obtain ⟨hd, hι, hstrict, hpos, hbounds, hlen, hcost, hscaled, hshift⟩ := hrow
  have hreadCenter : ∀ n, aRead + 2 ≤ center n :=
    fun n => (le_max_right bLate (aRead + 2)).trans (hbounds n).2.2.1
  have hthree : ∀ n, 3 ≤ center n :=
    fun n => le_trans (Nat.add_le_add_right ha 2) (hbounds n).2.1
  refine ⟨hd, hι, hstrict, hpos, ?_, hthree, hlen, hcost, hscaled, ?_, hshift⟩
  · intro n
    exact ⟨(hbounds n).1, (hbounds n).2.1,
      (le_max_left bLate (aRead + 2)).trans (hbounds n).2.2.1, (hbounds n).2.2.2⟩
  have hphys := (heq e ι center hreadCenter).1
  intro θ₁ hθ₁
  have hagree : ∀ p ∈ U e, θ₁ p = θ e p := by
    intro p hp
    obtain ⟨z, hz⟩ := (c e).surjective ⟨p, hp⟩
    have hpoint : (c e z).val = p := congrArg Subtype.val hz
    rw [← hpoint, hθ₁, hθ]
  rw [hd]
  intro Yend F Fcols C₀ v₀ b₀ s W π₀ g₁ Q₁ V₁ G₁ η r row Xend B' A' χ₀ n
  filter_upwards [hphys n] with z hz
  intro hzW
  have hcoord := hagree z hzW.1
  dsimp only [χ₀, π₀]
  rw [hcoord]
  exact hz hzW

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
        ((∀ n, I n < j₀ n) ∨
          ((∀ n, j₀ n ≤ I n ∧ I n < j₀ n + len n ∧ c' n = (len n : ℝ)) ∧
            Tendsto (fun n => c' n • (yShift n).val) atTop (𝓝 0) ∧
            (∀ n, n ≤ d n) ∧
            (∀ n, j₀ n ≤ I n ∧ I n + 4 ≤ N (d n)) ∧
            c' = (fun n => ((d n + 1 : ℕ) : ℝ)) ∧
            Tendsto (fun n => ((d n + 1 : ℕ) : ℝ)^2 * Dend n) atTop (𝓝 0) ∧
            (∀ F : ℕ → P → P,
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                  (F n (ASDGeometry.endPoint G e z hz)).val =
                    Emap e (originalCylinderTimeShift ((I n - 3 : ℕ) : ℝ)
                      (Nat.cast_nonneg _) z)) →
              ∀ n, ∀ p ∈ mid e, B' n p =
                ((d n + 1 : ℕ) : ℝ) •
                  originalActualAdjointTensorPullback E J e (F n) (B (ι n)) p))) := a_separate_reading_height_leaves_the_whole_moving_energy_table_unchanged.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASeparateReadingHeightLeavesTheWholeMovingEnergyTableUnchanged

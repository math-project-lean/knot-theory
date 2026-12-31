import KnotHolonomy.ProofExecution20261113.OriginalEveryHighNormalizedValueUsesOnlyAnInteriorRawGerm
import KnotHolonomy.ProofExecution20261113.OriginalTheActualHeightAloneChoosesTheTwoLowerCompactWindows
import KnotHolonomy.ProofExecution20261113.OriginalEveryLateMovingRowIsSpecialUnitaryOnTheSameBoundedSeam
import KnotHolonomy.ProofExecution20261113.OriginalEveryHighNormalizedBallCarriesTheSameHeightAndItsSmoothCutoff
import KnotHolonomy.ProofExecution20261113.OriginalOneChosenLiftWindowAcceptsEveryLaterStrongCorrectionInItsOwnFrame
import KnotHolonomy.ProofExecution20261113.OriginalEveryIndividualWindowUsesTheBodyOrUncutChartAlreadyChosenAtThatPoint
import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheLocalRawObservationRemainsInEachActualNormalizedWindow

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

open private physical_open_window from
  KnotHolonomy.ProofExecution20261113.OriginalEveryIndividualWindowUsesTheBodyOrUncutChartAlreadyChosenAtThatPoint
open private physical_frames_in_window from
  KnotHolonomy.ProofExecution20261113.OriginalOnlyTheLocalRawObservationRemainsInEachActualNormalizedWindow
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

open private tail_offset from
  KnotHolonomy.ProofExecution20261113.OriginalOneChosenLiftWindowAcceptsEveryLaterStrongCorrectionInItsOwnFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRawRowsAreOnlyNeededStrictlyInsideEachMovingSlab

universe u

theorem the_actual_raw_rows_are_only_needed_strictly_inside_each_moving_slab :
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
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), 1 ≤ aBase → (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (F₀ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p v w, E.Hermitian p (F₀ n p v) (F₀ n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (F₀ n p v) (F₀ n p w) = E.Determinant p v w) →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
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
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ x : ℕ → S.Configuration,
    let basis₄ := S4StereographicMetric.basis
    let W := fun (e : Bool) (i : ℕ) (p : P) => ‖w e i p‖⁻¹ • w e i p
    let Lift := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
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
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    let hAmbient := actualCompletedHeight disk
    let Reads := fun (i : I) (α : X ≃ₜ X) (z : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      proj i (α z) = p.val ∧ Frame i (α z) p F
    let GermRead := fun (i : I) (α : X ≃ₜ X) (O : Set X) =>
      ∀ y ∈ O, ∀ j : ℕ, hAmbient (proj i (α y)) < (N (Φ j) : ℝ) - 3 →
        ∀ ℓ : ℕ, aBase + 2 ≤ ℓ → (ℓ : ℝ) + 4 ≤ (N (Φ j) : ℝ) →
        (ℓ : ℝ) - 1 < hAmbient (proj i (α y)) → hAmbient (proj i (α y)) < (ℓ : ℝ) + 2 →
        ∃ D : Set X, IsOpen D ∧ y ∈ D ∧ D ⊆ O ∧
        ∃ Z₁ : X → Matrix2, (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Z₁)) ∧
        ∀ z ∈ D, (ℓ : ℝ) - 1 < hAmbient (proj i (α z)) →
          hAmbient (proj i (α z)) < (ℓ : ℝ) + 2 → ∀ p F, Reads i α z p F →
          ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
            ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Z₁ z) (F s))) =
              op (ρ₀ (w e j p)) (ASDReference.endCoefficient E e p s)
    let b := aBase + 6
    let _a := fun p : P => tailCutoff ((aBase : ℝ) + 4) (h p)
    (∀ p₀ : M, hAmbient p₀ ≤ (b : ℝ) → Lift Φ F₀ p₀) →
    (∀ p₀ : M, (b : ℝ) < hAmbient p₀ →
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (D : Set M) (O : Set X),
        let b₀ := ctr i
        let Wloc := Metric.ball b₀ R
        p₀ ∈ D ∧ IsOpen D ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Wloc) →
    (∀ i R A, SameOriginalChartRows S x i R A →
      ∀ (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X), 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        ∀ O : Set X, IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ z ∈ O, α z ∈ valid₀ i ∧ (aBase : ℝ) + 1 < hAmbient (proj i (α z))) →
        GermRead i α O) →
    (∀ p₀ : M, (aBase : ℝ) + 2 ≤ hAmbient p₀ → ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X)
        (t : ℝ) (α : X ≃ₜ X) (O : Set X),
        SameOriginalChartRows S x i R Aloc → 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
        ∃ V₁ : Set M, IsOpen V₁ ∧ p₀ ∈ V₁ ∧ V₁ ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
          ∃ k : ℕ, let τ := fun n : ℕ => k + n;
            ∃ (Z : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
              (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
              (∀ z ∈ Ω, ∀ j, StrongReadAt 3 z (c j)) ∧
              (∀ n, ∀ z ∈ Ω, ∀ j, fderiv ℝ (Z n) z (basis₄ j) + c j n z * Z n z =
                Z n z * matrixRead (f n j z)) ∧
              (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
                f n j z = t • ∑ l : Fin 4,
                  (L₀ (basis₄ j)).ofLp l • Aloc (Φ (τ n)) l (α z)) ∧
              (∀ n, ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
                ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
                ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A → ∀ s,
                ASDReference.endCoefficient E e p (A.symm (op (Z n z) (A s))) =
                  op (ρ₀ (W e (τ n) p)) (ASDReference.endCoefficient E e p s))) →
    StrictMono Φ →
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
    let energy := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let upper := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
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
    ∃ (φ : ℕ → ℕ) (z : ℕ → S.Configuration), StrictMono φ ∧
      (∀ n, S.Equivalent (x (φ n)) (z n)) ∧ CauchySeq z := by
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
  intro gmet μ ctr M proj valid₀ Phys h U hg hmeas hν horder
    c hc θ hθ σ χend aBase N Φ ha hΦ hN F₀ hF₁ hF₂ ρ₀ hρ ε g' J₀ w L j₀ θcut q
    ψ₀ hψ x basis₄ W Lift hAmbient Reads GermRead
    b a hLift hgeom
    hraw hseam hmono density hdensity A hA
    energy upper b' E₀ hE₀ vrow bandMeasure hv hsmall
    TF plus hν₁ hNormal hFlat hFrames hk R v Cbound hSource hPlus
    Z value further BN body htable P₁ Vout hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero
    hε raw Good err enc htest henc hglobal hgood hnorm hsafe
  have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hclock : ∀ e, ∀ p ∈ U e, h p = (χend e p).1 := by
    intro e p hp
    have hpoints :=
      (OriginalEveryActualShiftUsesTheSameFourClockDifferentials.every_actual_shift_uses_the_same_four_clock_differentials
        S hνR e (c e) (hc e) (θ e) (hθ e) hg).2.2.2.2.1
    obtain ⟨_, ht, hq, _⟩ := hpoints p hp
    exact (congrArg h hq).trans (actualCompletedHeight_openEnd disk e
      ((θ e p).2.val, ⟨(θ e p).1, ht⟩))

  let Y := fun (e : Bool) (j : ℕ) (p : P) =>
    let t := q (Φ j) (χend e p).1
    let v := (1 - t) • w e j p + t • (1 : Quaternion ℝ)
    ‖v‖⁻¹ • v
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model 4) M
  let Dhigh := {p : M | (aBase : ℝ) + 1 < hAmbient p}
  have hHigh : IsOpen Dhigh := isOpen_lt continuous_const (actualCompletedHeight_continuous disk)
  have window (i : I) (R₀ : ℝ) (A₀ : ℕ → Fin 4 → X → V)
      (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (D : Set M)
      (hr : SameOriginalChartRows S x i R₀ A₀) (ht : 0 < t)
      (hα : ∀ z, α z = L₀ (L₀.symm (ctr i) + t • z))
      (hball : α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R₀)
      (hO : IsOpen O) (hb : O ⊆ Metric.ball (0 : X) (1/8))
      (hD : IsOpen D) (hsub : D ⊆ Dhigh) :
      let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D)
      IsOpen Ω ∧ Ω ⊆ Metric.ball (0 : X) (1/8) ∧
      ∀ j, ∃ Z₁ : X → Matrix2, (∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z₁)) ∧
        (∀ z ∈ Ω, Z₁ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
              ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Z₁ z) (F s))) =
                op (ρ₀ (Y e j p)) (ASDReference.endCoefficient E e p s) := by
    intro Ω
    have ho : IsOpen Ω := hO.inter (physical_open_window S i α D hD)
    have hs : Ω ⊆ Metric.ball (0 : X) (1/8) := fun _ hz => hb hz.1
    have hval : ∀ z ∈ Ω, α z ∈ valid₀ i ∧ (aBase : ℝ) + 1 < hAmbient (proj i (α z)) :=
      fun _ hz => ⟨hz.2.1,hsub hz.2.2⟩
    have height :=
      OriginalEveryHighNormalizedBallCarriesTheSameHeightAndItsSmoothCutoff.every_high_normalized_ball_carries_the_same_height_and_its_smooth_cutoff
        S hg aBase N Φ ha (fun j => (hsafe true j).1) i L₀ t α ht hα Ω ho hval
    have hframes := physical_frames_in_window S hg x i R₀ A₀ hr L₀ t α ht hα hball Ω ho hs
    have hsafePhys : ∀ j e, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        5 / 32 ≤ ‖(1 - q (Φ j) (h p)) • w e j p + q (Φ j) (h p) • (1 : Quaternion ℝ)‖ ^ 2 := by
      intro j e p hp hh
      rw [hclock e p hp]
      exact ((hsafe e j).2 (θ e p).1 (hh.trans_eq (hclock e p hp)) (θ e p).2).1
    have hc := OriginalEveryHighNormalizedValueUsesOnlyAnInteriorRawGerm.every_high_normalized_value_uses_only_an_interior_raw_germ
      S hg ρ₀ hρ ψ₀ hψ Ω ho (hs.trans (Metric.ball_subset_ball (by norm_num)))
      (Reads i α) hframes aBase w N Φ
      (fun z => hAmbient (proj i (α z))) hΦ hN hmono height.1
      (fun _ _ _ _ hf => congrArg hAmbient hf.1) (fun z hz => (hval z hz).2)
      (fun j => (hsafe true j).1)
      hsafePhys
      (hraw i R₀ A₀ hr L₀ t α ht hα hball Ω ho hs hval)
    refine ⟨ho,hs,?_⟩
    intro j
    obtain ⟨Z₁,hZ₁,hSU,hact⟩ := hc j
    refine ⟨Z₁,hZ₁,hSU,?_⟩
    intro z hz p hp F hf
    obtain ⟨e,hu,hh,hs⟩ := hact z hz p F ⟨hp,hf⟩
    refine ⟨e,hu,hh,fun s => ?_⟩
    exact (hs s).trans (congrArg (fun τ : ℝ =>
      let u := (1 - q (Φ j) τ) • w e j p + q (Φ j) τ • (1 : Quaternion ℝ)
      op (ρ₀ (‖u‖⁻¹ • u)) (ASDReference.endCoefficient E e p s)) (hclock e p hu))
  have hordrows (a : P) : ∃ (r : ℝ) (B : ℕ → Fin 4 → X → V),
      SameOriginalChartRows S x (.inl a) r B := by
    let χ₁ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U₁ := χ₁.target ∩ (χ₁.symm ⁻¹' T.baseSet)
    have hU : IsOpen U₁ :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓡 4) a) T.open_baseSet
    have ha : χ₁ a ∈ U₁ := by
      refine ⟨mem_extChartAt_target a, ?_⟩
      change χ₁.symm (χ₁ a) ∈ T.baseSet
      rw [χ₁.left_inv (mem_extChartAt_source a)]
      exact mem_baseSet_trivializationAt V (ASDAdjoint.Fiber E) a
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
    have hclosed : Metric.closedBall (χ₁ a) (R / 2) ⊆ U₁ :=
      fun _ hz => hRU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hR)))
    obtain ⟨r, hs, hc, _⟩ :=
      OriginalOrdinaryFrameRecoversItsActualReferenceOneForm.the_actual_ordinary_reference_has_the_same_coefficients_and_cartan_rows_on_the_whole_chart S a
    let bRef := ASDDomains.coefficientBasis
    let D := fun (n : ℕ) (j : Fin 4) (z : Model 4) => r j z +
      ∑ l, CovariantWeakSobolev.tensorCoefficient V bRef (A n) a ![j] l z • bRef l
    exact ⟨R / 2, D, half_pos hR, hclosed, r, A, hA, hs, hc, rfl⟩
  refine OriginalTheActualHeightAloneChoosesTheTwoLowerCompactWindows.the_actual_height_alone_chooses_the_two_lower_compact_windows
    S hg hmeas hν horder c hc θ hθ aBase N Φ ha hΦ hN F₀ hF₁ hF₂ ρ₀ hρ ε g' J₀
    ψ₀ hψ x hLift ?_ ?_ ?_ ?_ ?_ hmono
    density hdensity A hA b' E₀ hE₀ vrow hv hsmall hν₁ hNormal hFlat hFrames hk
    R v Cbound hSource hPlus Z value further BN body htable P₁ Vout hcut hfixed
    γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero hε raw Good err htest henc hglobal hgood hnorm hsafe
  · intro p₀ hp
    have hhigh : (aBase : ℝ) + 2 ≤ hAmbient p₀ := by
      refine le_trans ?_ hp.le
      rw [show (b : ℝ) = (aBase : ℝ) + 6 by simp [b]]
      gcongr
      norm_num
    obtain ⟨i, R₀, Aloc, L₀, t, α, D, O, hpD, hD, hrows, hcomp, ho, hs, ht, hα, hball⟩ :=
      hgeom p₀ hp
    obtain ⟨V₁, hV₁, hpV, hsub, k₁, Y, c₀, f, hY, hc₀, heq, hf, hread⟩ :=
      hseam p₀ hhigh D hD hpD i R₀ Aloc L₀ t α O hrows ht hα hball ho hs hcomp
    let B := hAmbient p₀ + 1
    let D₁ := {p : M | hAmbient p < B}
    have hD₁ : IsOpen D₁ := isOpen_lt (actualCompletedHeight_continuous disk) continuous_const
    obtain ⟨K, hK, hpK, hKD⟩ :=
      exists_compact_subset (hV₁.inter hD₁) (show p₀ ∈ V₁ ∩ D₁ from ⟨hpV, show hAmbient p₀ < B from lt_add_one (hAmbient p₀)⟩)
    let Uloc := interior K
    have hcl : IsCompact (closure Uloc) :=
      hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK.isClosed)
    have hUV : Uloc ⊆ V₁ := fun _ hy => (hKD (interior_subset hy)).1
    let O' := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Uloc)
    have ho' : IsOpen O' := ho.inter (physical_open_window S i α Uloc isOpen_interior)
    have hs' : O' ⊆ Metric.ball (0 : X) (1/8) := fun _ hz => hs hz.1
    have hwin : O' ⊆ O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁) :=
      fun _ hz => ⟨hz.1, hz.2.1, hUV hz.2.2⟩
    refine ⟨B, lt_add_one _, i, R₀, Aloc, L₀, t, α, Uloc, O', k₁, hpK, isOpen_interior,
      hcl, hrows, ?_, ho', hs', ht, hα, hball, Y, c₀, f, hf,
      (fun n z hz => hY n z (hwin hz)), (fun z hz => hc₀ z (hwin hz)),
      (fun n z hz => heq n z (hwin hz)),
      ?_, ?_⟩
    · intro T hT hTU
      obtain ⟨hcompact, him, hTO⟩ := hcomp T hT (hTU.trans (hUV.trans hsub))
      exact ⟨hcompact, him, fun _ hz => ⟨hTO hz, hz.1, hTU hz.2⟩⟩
    · filter_upwards [physical_frames_in_window S hg x i R₀ Aloc hrows L₀ t α ht hα hball O' ho' hs'] with z hz
      obtain ⟨p,F,hp,hF⟩ := hz
      exact ⟨p,hp,F,hF⟩
    · intro n z hz p hpz
      obtain ⟨e, hu, hh, hr⟩ := hread n z (hwin hz) p hpz
      have hupp : hAmbient (proj i (α z)) < B := (hKD (interior_subset hz.2.2)).2
      rw [show proj i (α z) = p.val from hpz] at hupp
      exact ⟨e, hu, hh, hupp, hr⟩
  · intro j p₀ hp
    have pick :
        ∃ (i : I) (R₀ : ℝ) (A₀ : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X)
          (t : ℝ) (α : X ≃ₜ X) (Uloc : Set M) (O : Set X),
          p₀ ∈ Uloc ∧ IsOpen Uloc ∧ SameOriginalChartRows S x i R₀ A₀ ∧
          (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
            let Y := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
            IsCompact Y ∧ (proj i ∘ α) '' Y = Z ∧ Y ⊆ O) ∧
          IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧ 0 < t ∧
          (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) ∧
          α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R₀ := by
      rcases le_or_gt (hAmbient p₀) (b : ℝ) with hle | hgt
      · obtain ⟨i, r, B, L₀, t, α, D, O, _, hd, ho, _, hr, hc, hu, hs, ht, he, hb, _⟩ :=
          hLift p₀ hle
        exact ⟨i, r, B, L₀, t, α, D, O, hd, ho, hr, hc, hu, hs, ht, he, hb⟩
      · exact hgeom p₀ hgt
    obtain ⟨i, r, B, L₀, t, α, D, O, hd, ho, hr, hc, hu, hs, ht, he, hb⟩ := pick
    obtain ⟨K, hK, hpK, hKD⟩ :=
      exists_compact_subset (ho.inter hHigh) (show p₀ ∈ D ∩ Dhigh from ⟨hd, hp⟩)
    obtain ⟨hk, him, hsub⟩ := hc K hK (fun _ hz => (hKD hz).1)
    obtain ⟨hopen, hsmallO, hread⟩ :=
      window i r B L₀ t α O Dhigh hr ht he hb hu hs hHigh (Subset.refl _)
    obtain ⟨Z₁,hZ,hSU,hr₁⟩ := hread j
    exact ⟨i, r, B, L₀, t, α, K, O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Dhigh), Z₁,
      hpK, hk, him, fun _ hz => ⟨hsub hz, hz.1, (hKD hz.2).2⟩,
      hr, hopen, hsmallO, ht, he, hb, hZ, hSU, hr₁⟩
  · intro j p hp _he
    let i : I := .inl p
    obtain ⟨r, B, hr⟩ := hordrows p
    have hrpos : 0 < r := hr.1
    let t := r / 2
    have ht : 0 < t := half_pos hrpos
    let α : X ≃ₜ X := (Homeomorph.smulOfNeZero t ht.ne' : X ≃ₜ X).trans
      (Homeomorph.addLeft (ctr i))
    let L₀ := ContinuousLinearEquiv.refl ℝ X
    have hα : ∀ z, α z = L₀ (L₀.symm (ctr i) + t • z) := fun _ => rfl
    have hball : α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) r := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖ctr i + t • z - ctr i‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact lt_of_le_of_lt (mul_le_of_le_one_right ht.le hz') (half_lt_self hrpos)
    let O := Metric.ball (0 : X) (1/8)
    obtain ⟨hopen, hsmallO, hread⟩ := window i r B L₀ t α O Dhigh hr ht hα hball
      Metric.isOpen_ball (Subset.refl _) hHigh (Subset.refl _)
    obtain ⟨Z₁,hZ,hSU,hr₁⟩ := hread j
    refine ⟨r, B, L₀, t, α, O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Dhigh), Z₁,
      hr, hopen, hsmallO, ht, hα, hball, hZ, hSU, hr₁, Metric.mem_ball_self (by norm_num), ?_⟩
    have hcenter : α 0 = χ p p := by
      change ctr i + t • (0 : X) = ctr i
      rw [smul_zero, add_zero]
    have hsrc : p ∈ (χ p).source := mem_extChartAt_source p
    constructor
    · change α 0 ∈ (χ p).target
      rw [hcenter]
      exact (χ p).map_source hsrc
    · change ((χ p).symm (α 0)).val ∈ Dhigh
      rw [hcenter, (χ p).left_inv hsrc]
      exact hp
  · intro j p₀ hp D hD hpD i r B L₀ t α O hr ht he hball hu hs _ Rel _
    have hbase : (aBase : ℝ) + 1 < (b : ℝ) := by
      dsimp [b]
      push_cast
      linarith
    refine ⟨D ∩ Dhigh, hD.inter hHigh, ⟨hpD, hbase.trans hp⟩, inter_subset_left, ?_⟩
    exact (window i r B L₀ t α O (D ∩ Dhigh) hr ht he hball hu hs
      (hD.inter hHigh) inter_subset_right).2.2 j
  · intro p₀ hp D hD hpD i R₀ Aloc L₀ t α O hrows ht hα hball ho hs hcomp Rel hrel
    let B := hAmbient p₀ + 1
    let D₁ := D ∩ (Dhigh ∩ {p : M | hAmbient p < B})
    have hD₁ : IsOpen D₁ :=
      hD.inter (hHigh.inter (isOpen_lt (actualCompletedHeight_continuous disk) continuous_const))
    have hpH : p₀ ∈ Dhigh :=
      (show (aBase : ℝ) + 1 < (aBase : ℝ) + 2 by linarith).trans_le hp.1
    obtain ⟨V₁,hV₁,hpV,hsub,k₁,Z₁,c₀,f,hZ,hc₀,heq,hf,hread⟩ :=
      hseam p₀ hp.1 D₁ hD₁ ⟨hpD,hpH,show hAmbient p₀ < B from lt_add_one (hAmbient p₀)⟩ i R₀ Aloc L₀ t α O hrows ht hα hball ho hs
        (fun K hK hKD => hcomp K hK (fun _ hy => (hKD hy).1))
    let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
    have hΩ : IsOpen Ω := ho.inter (physical_open_window S i α V₁ hV₁)
    have hΩO : Ω ⊆ O := inter_subset_left
    have hsize : Ω ⊆ Metric.ball (0 : X) 1 :=
      (hΩO.trans hs).trans (Metric.ball_subset_ball (by norm_num))
    have hvalid : ∀ z ∈ Ω, α z ∈ valid₀ i ∧ (aBase : ℝ) + 1 < hAmbient (proj i (α z)) :=
      fun _ hz => ⟨hz.2.1,(hsub hz.2.2).2.1⟩
    obtain ⟨_,hw,hw₀,_,hmatch,_⟩ :=
      OriginalEveryHighNormalizedBallCarriesTheSameHeightAndItsSmoothCutoff.every_high_normalized_ball_carries_the_same_height_and_its_smooth_cutoff
        S hg aBase N Φ ha (fun j => (hsafe true j).1) i L₀ t α ht hα Ω hΩ hvalid
    have hτ : StrictMono (fun n : ℕ => k₁ + n) := by
      intro i j hij
      change k₁ + i < k₁ + j
      omega
    have hlate := OriginalEveryLateMovingRowIsSpecialUnitaryOnTheSameBoundedSeam.every_late_moving_row_is_special_unitary_on_the_same_bounded_seam
      S hg hν c hc θ hθ aBase N Φ ha hΦ hN hmono ρ₀ hρ ε g' J₀ ψ₀ hψ hsafe Ω hΩ hsize
      Z₁ (fun n => k₁ + n) hτ hZ Rel (ae_restrict_of_ae_restrict_of_subset hΩO hrel) B (by
        intro n z hz p F hF
        obtain ⟨e,hu,hh,hr⟩ := hread n z hz p hF.1
        have hupp : hAmbient (proj i (α z)) < B := (hsub hz.2.2).2.2
        rw [show proj i (α z) = p.val from hF.1] at hupp
        exact ⟨e,hu,hh,hupp,hr F hF.2⟩)
    obtain ⟨d,hd⟩ := eventually_atTop.1 hlate
    refine ⟨V₁,hV₁,hpV,(fun _ hz => (hsub hz).1),
      (fun z => tailCutoff ((aBase : ℝ) + 4) (hAmbient (proj i (α z)))), hw, hw₀,
      (fun z hz p _ hF => (hmatch z hz p hF.1).2), k₁ + d, ?_⟩
    intro τ ht₀ hmin
    let r := fun n => τ n - k₁
    obtain ⟨hr,hseq⟩ := tail_offset k₁ τ ht₀.tendsto_atTop
      (fun n => (Nat.le_add_right k₁ d).trans (hmin n))
    have hrd : ∀ n, d ≤ r n := by
      intro n
      have := hmin n
      dsimp only [r]
      omega
    refine ⟨Z₁ ∘ r, (fun j => c₀ j ∘ r), (fun j n z => matrixRead (f (r n) j z)),
      (fun n => hZ (r n)), (fun z hz j => reindexRead (hc₀ z hz j) r (Or.inr hr)),
      (fun n => heq (r n)), ?_, (fun n => hd (r n) (hrd n)), ?_⟩
    · intro n
      filter_upwards [hf (r n)] with z hz
      intro j
      exact congrArg matrixRead ((hz j).trans (congrArg (fun a₀ : ℕ => t • ∑ l : Fin 4,
        (L₀ (basis₄ j)).ofLp l • Aloc (Φ a₀) l (α z)) (hseq n)))
    · intro n z hz p F hF
      obtain ⟨e,hu,hh,hact⟩ := hread (r n) z hz p hF.1
      refine ⟨e,hu,hh,fun s => ?_⟩
      exact (hact F hF.2 s).trans (congrArg (fun a₀ : ℕ =>
        op (ρ₀ (W e a₀ p)) (ASDReference.endCoefficient E e p s)) (hseq n))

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
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), 1 ≤ aBase → (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (F₀ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p v w, E.Hermitian p (F₀ n p v) (F₀ n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (F₀ n p v) (F₀ n p w) = E.Determinant p v w) →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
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
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ x : ℕ → S.Configuration,
    let basis₄ := S4StereographicMetric.basis
    let W := fun (e : Bool) (i : ℕ) (p : P) => ‖w e i p‖⁻¹ • w e i p
    let Lift := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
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
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    let hAmbient := actualCompletedHeight disk
    let Reads := fun (i : I) (α : X ≃ₜ X) (z : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      proj i (α z) = p.val ∧ Frame i (α z) p F
    let GermRead := fun (i : I) (α : X ≃ₜ X) (O : Set X) =>
      ∀ y ∈ O, ∀ j : ℕ, hAmbient (proj i (α y)) < (N (Φ j) : ℝ) - 3 →
        ∀ ℓ : ℕ, aBase + 2 ≤ ℓ → (ℓ : ℝ) + 4 ≤ (N (Φ j) : ℝ) →
        (ℓ : ℝ) - 1 < hAmbient (proj i (α y)) → hAmbient (proj i (α y)) < (ℓ : ℝ) + 2 →
        ∃ D : Set X, IsOpen D ∧ y ∈ D ∧ D ⊆ O ∧
        ∃ Z₁ : X → Matrix2, (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Z₁)) ∧
        ∀ z ∈ D, (ℓ : ℝ) - 1 < hAmbient (proj i (α z)) →
          hAmbient (proj i (α z)) < (ℓ : ℝ) + 2 → ∀ p F, Reads i α z p F →
          ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
            ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Z₁ z) (F s))) =
              op (ρ₀ (w e j p)) (ASDReference.endCoefficient E e p s)
    let b := aBase + 6
    let _a := fun p : P => tailCutoff ((aBase : ℝ) + 4) (h p)
    (∀ p₀ : M, hAmbient p₀ ≤ (b : ℝ) → Lift Φ F₀ p₀) →
    (∀ p₀ : M, (b : ℝ) < hAmbient p₀ →
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (D : Set M) (O : Set X),
        let b₀ := ctr i
        let Wloc := Metric.ball b₀ R
        p₀ ∈ D ∧ IsOpen D ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Wloc) →
    (∀ i R A, SameOriginalChartRows S x i R A →
      ∀ (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X), 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        ∀ O : Set X, IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ z ∈ O, α z ∈ valid₀ i ∧ (aBase : ℝ) + 1 < hAmbient (proj i (α z))) →
        GermRead i α O) →
    (∀ p₀ : M, (aBase : ℝ) + 2 ≤ hAmbient p₀ → ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X)
        (t : ℝ) (α : X ≃ₜ X) (O : Set X),
        SameOriginalChartRows S x i R Aloc → 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
        ∃ V₁ : Set M, IsOpen V₁ ∧ p₀ ∈ V₁ ∧ V₁ ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
          ∃ k : ℕ, let τ := fun n : ℕ => k + n;
            ∃ (Z : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
              (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
              (∀ z ∈ Ω, ∀ j, StrongReadAt 3 z (c j)) ∧
              (∀ n, ∀ z ∈ Ω, ∀ j, fderiv ℝ (Z n) z (basis₄ j) + c j n z * Z n z =
                Z n z * matrixRead (f n j z)) ∧
              (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
                f n j z = t • ∑ l : Fin 4,
                  (L₀ (basis₄ j)).ofLp l • Aloc (Φ (τ n)) l (α z)) ∧
              (∀ n, ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
                ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
                ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A → ∀ s,
                ASDReference.endCoefficient E e p (A.symm (op (Z n z) (A s))) =
                  op (ρ₀ (W e (τ n) p)) (ASDReference.endCoefficient E e p s))) →
    StrictMono Φ →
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
    let energy := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let upper := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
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
    ∃ (φ : ℕ → ℕ) (z : ℕ → S.Configuration), StrictMono φ ∧
      (∀ n, S.Equivalent (x (φ n)) (z n)) ∧ CauchySeq z := the_actual_raw_rows_are_only_needed_strictly_inside_each_moving_slab.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRawRowsAreOnlyNeededStrictlyInsideEachMovingSlab

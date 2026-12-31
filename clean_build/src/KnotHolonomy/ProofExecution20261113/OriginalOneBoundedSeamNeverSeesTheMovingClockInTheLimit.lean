import KnotHolonomy.ProofExecution20261113.OriginalOnlyEndCoefficientsAreNeededAtEveryPhysicalSeam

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBoundedSeamNeverSeesTheMovingClockInTheLimit

universe u

private theorem cutoffAverageVanishes (L j : ℕ) (t : ℝ)
    (ht : t ≤ (j : ℝ) + 1/8) :
    (∑ i ∈ Finset.range L, tailCutoff (25 / 2)
      (4 * (t - ((j : ℝ) + (i : ℝ)) + 3))) / (L : ℝ) = 0 := by
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  apply tailCutoff_zero
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith only [ht, hi]

theorem one_bounded_seam_never_sees_the_moving_clock_in_the_limit :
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
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (χend e p).1
      let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
      ‖v‖⁻¹ • v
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
    let Uncut := fun p₀ : M => ∃ b : ℝ, hAmbient p₀ < b ∧
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let Wloc := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Wloc ∧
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
            ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧ h p < b ∧
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
                ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Y n z) (F s))) =
                  op (ρ₀ (W e (seq n) p)) (ASDReference.endCoefficient E e p s))
    ∀ a : P → ℝ,
    ∀ b : ℕ, (∀ p : P, (b : ℝ) ≤ actualCompletedHeight disk p.val → a p = 1) →
    ∀ C₀ : Set M, IsCompact C₀ → (∀ p ∈ C₀, Lift Φ F₀ p) →
    (∀ p₀ ∈ C₀, ∃ D : Set M, IsOpen D ∧ p₀ ∈ D ∧ ∀ p : P, p.val ∈ D → a p = 0) →
    ∀ C : Set M, IsCompact C →
    (∀ p : M, actualCompletedHeight disk p ≤ (b : ℝ) → p ∈ C₀ ∪ C) →
    (∀ p₀ ∈ C, Lift Φ F₀ p₀) →
    (∀ p₀ : M, (b : ℝ) < actualCompletedHeight disk p₀ → Uncut p₀) →
      (∀ j, ∀ p₀ : M, (aBase : ℝ) + 1 < actualCompletedHeight disk p₀ →
        ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Z₁ : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z₁)) ∧
        (∀ z ∈ O, Z₁ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
                  ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Z₁ z) (F s))) =
                    op (ρ₀ (Y e j p)) (ASDReference.endCoefficient E e p s)) →
    (∀ j : ℕ, ∀ p : P, (aBase : ℝ) + 1 < h p → (p ∈ U true ∨ p ∈ U false) →
          let i : I := .inl p
          ∃ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Z₁ : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ ∧
            IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
            0 < t ∧ (∀ z, α z = L₀ (L₀.symm c + t • z)) ∧
            α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z₁)) ∧
            (∀ z ∈ O, Z₁ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∃ e, q ∈ U e ∧ (aBase : ℝ) + 1 ≤ h q ∧
                  ∀ s, ASDReference.endCoefficient E e q (F.symm (op (Z₁ z) (F s))) =
                    op (ρ₀ (Y e j q)) (ASDReference.endCoefficient E e q s)) ∧
            0 ∈ O) →
    (∀ j : ℕ, ∀ p₀ : M, (b : ℝ) < actualCompletedHeight disk p₀ →
      ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (O : Set X),
        SameOriginalChartRows S x i R Aloc →
        0 < t → (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
        let Rel := fun (z : X) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
          proj i (α z) = p.val ∧ Frame i (α z) p A
        (∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p A, Rel z p A) →
        ∃ D' : Set M, IsOpen D' ∧ p₀ ∈ D' ∧ D' ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D')
          ∃ Z : X → Matrix2, (∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z)) ∧
            (∀ z ∈ Ω, Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
                ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
                  ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Z z) (F s))) =
                    op (ρ₀ (Y e j p)) (ASDReference.endCoefficient E e p s)) →
    (∀ p₀ ∈ C, ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X)
        (t : ℝ) (α : X ≃ₜ X) (O : Set X),
        SameOriginalChartRows S x i R Aloc → 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
        let Rel := fun (z : X) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
          proj i (α z) = p.val ∧ Frame i (α z) p A
        (∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p A, Rel z p A) →
        ∃ V₁ : Set M, IsOpen V₁ ∧ p₀ ∈ V₁ ∧ V₁ ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
          ∃ w : X → ℝ, ContDiffOn ℝ ∞ w Ω ∧ (∀ z ∈ Ω, w z ∈ Icc (0 : ℝ) 1) ∧
            (∀ z ∈ Ω, ∀ p A, Rel z p A → w z = a p) ∧
            ∃ k : ℕ, ∀ τ : ℕ → ℕ, StrictMono τ → (∀ n, k ≤ τ n) →
              ∃ (Z : ℕ → X → Matrix2) (c g : Fin 4 → ℕ → X → Matrix2),
                (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
                (∀ z ∈ Ω, ∀ j, StrongReadAt 3 z (c j)) ∧
                (∀ n, ∀ z ∈ Ω, ∀ j, fderiv ℝ (Z n) z (basis₄ j) + c j n z * Z n z =
                  Z n z * g j n z) ∧
                (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
                  g j n z = matrixRead (t • ∑ l : Fin 4,
                    (L₀ (basis₄ j)).ofLp l • Aloc (Φ (τ n)) l (α z))) ∧
                (∀ n, ∀ z ∈ Ω, Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                (∀ n, ∀ z ∈ Ω, ∀ p A, Rel z p A → ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
                  ∀ s,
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
    c hc θ hθ σ χend aBase N Φ ha hΦ hN F₀ hF₁ hF₂ ρ₀ hρ ε g' J₀ w L j₀ θcut q Y
    ψ₀ hψ x basis₄ W Lift hAmbient Uncut
    a b hb C₀ hC₀ hLift hnear Cseam hC hcover hbody huncut
    hatlas hord hfrozen hseam hmono density hdensity A hA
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

  have stabilize (Bend : ℝ) : ∀ᶠ r : ℕ in atTop,
      ∀ e, ∀ p ∈ U e, h p ≤ Bend → Y e r p = W e r p := by
    obtain ⟨r₀, hr₀⟩ := exists_nat_gt Bend
    filter_upwards [eventually_ge_atTop r₀] with r hr
    intro e p hp hB
    have hidx : r₀ ≤ j₀ (Φ r) := by
      have hi : r ≤ Φ r := hmono.id_le r
      have hn := hN (Φ r)
      change r₀ ≤ N (Φ r) - (Φ r + 1) - 3
      refine (hr.trans hi).trans ?_
      omega
    have hreal : (r₀ : ℝ) ≤ (j₀ (Φ r) : ℝ) := by exact_mod_cast hidx
    have ht : (χend e p).1 ≤ (j₀ (Φ r) : ℝ) + 1/8 := by
      rw [← hclock e p hp]
      linarith only [hB, hr₀, hreal]
    have hz : q (Φ r) (χend e p).1 = 0 :=
      cutoffAverageVanishes (L (Φ r)) (j₀ (Φ r)) _ ht
    simp only [Y, W, hz, sub_zero, one_smul, zero_smul, add_zero]
  refine OriginalOnlyEndCoefficientsAreNeededAtEveryPhysicalSeam.only_end_coefficients_are_needed_at_every_physical_seam
    S hg hmeas hν horder c hc θ hθ aBase N Φ ha hΦ hN F₀ hF₁ hF₂ ρ₀ hρ ε g' J₀
    ψ₀ hψ x a b hb C₀ hC₀ hLift hnear Cseam hC hcover hbody huncut hatlas hord hfrozen ?_ hmono
    density hdensity A hA b' E₀ hE₀ vrow hv hsmall hν₁ hNormal hFlat hFrames hk
    R v Cbound hSource hPlus Z value further BN body htable P₁ Vout hcut hfixed
    γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero hε raw Good err htest henc hglobal hgood hnorm hsafe
  intro p₀ hp D hD hmem i R₀ Aloc L₀ t α O hrows ht hα hball hO hsize hcomp Rel hrel
  let Bend := hAmbient p₀ + 1
  let D₁ := D ∩ {q : M | hAmbient q < Bend}
  have hsub : D₁ ⊆ D := inter_subset_left
  have hopen : IsOpen D₁ :=
    hD.inter (isOpen_lt (actualCompletedHeight_continuous disk) continuous_const)
  have hmem₁ : p₀ ∈ D₁ := ⟨hmem, lt_add_one (hAmbient p₀)⟩
  obtain ⟨V₁, ho, hm, hs, w₁, hw, hrange, ha₁, k₁, hlate⟩ :=
    hseam p₀ hp D₁ hopen hmem₁ i R₀ Aloc L₀ t α O hrows ht hα hball hO hsize
      (fun K hK hKD => hcomp K hK (hKD.trans hsub)) hrel
  let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
  have bound : ∀ z ∈ Ω, ∀ p F, Rel z p F → h p ≤ Bend := by
    intro z hz p F hF
    have hm₁ : proj i (α z) ∈ V₁ := hz.2.2
    have heq : proj i (α z) = p.val := hF.1
    rw [heq] at hm₁
    have hlt : hAmbient p.val < Bend := (hs hm₁).2
    exact hlt.le
  obtain ⟨k₂, hstable⟩ := eventually_atTop.1 (stabilize Bend)
  refine ⟨V₁, ho, hm, hs.trans hsub, w₁, hw, hrange, ha₁, max k₁ k₂, ?_⟩
  intro τ hτ hk₁
  obtain ⟨T, c₁, g₁, hstrong, hc₁, heq, hg₁, hsu, hT⟩ :=
    hlate τ hτ (fun n => (le_max_left _ _).trans (hk₁ n))
  refine ⟨T, c₁, g₁, hstrong, hc₁, heq, hg₁, hsu, ?_⟩
  intro n z hz p F hF
  obtain ⟨e, he, hlow, hread⟩ := hT n z hz p F hF
  refine ⟨e, he, hlow, ?_⟩
  have hcutoff := hstable (τ n) ((le_max_right _ _).trans (hk₁ n)) e p he (bound z hz p F hF)
  intro s
  exact (hread s).trans (congrArg
    (fun q : Quaternion ℝ => op (ρ₀ q) (ASDReference.endCoefficient E e p s)) hcutoff.symm)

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
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (χend e p).1
      let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
      ‖v‖⁻¹ • v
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
    let Uncut := fun p₀ : M => ∃ b : ℝ, hAmbient p₀ < b ∧
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let Wloc := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Wloc ∧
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
            ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧ h p < b ∧
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
                ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Y n z) (F s))) =
                  op (ρ₀ (W e (seq n) p)) (ASDReference.endCoefficient E e p s))
    ∀ a : P → ℝ,
    ∀ b : ℕ, (∀ p : P, (b : ℝ) ≤ actualCompletedHeight disk p.val → a p = 1) →
    ∀ C₀ : Set M, IsCompact C₀ → (∀ p ∈ C₀, Lift Φ F₀ p) →
    (∀ p₀ ∈ C₀, ∃ D : Set M, IsOpen D ∧ p₀ ∈ D ∧ ∀ p : P, p.val ∈ D → a p = 0) →
    ∀ C : Set M, IsCompact C →
    (∀ p : M, actualCompletedHeight disk p ≤ (b : ℝ) → p ∈ C₀ ∪ C) →
    (∀ p₀ ∈ C, Lift Φ F₀ p₀) →
    (∀ p₀ : M, (b : ℝ) < actualCompletedHeight disk p₀ → Uncut p₀) →
      (∀ j, ∀ p₀ : M, (aBase : ℝ) + 1 < actualCompletedHeight disk p₀ →
        ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Z₁ : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z₁)) ∧
        (∀ z ∈ O, Z₁ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
                  ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Z₁ z) (F s))) =
                    op (ρ₀ (Y e j p)) (ASDReference.endCoefficient E e p s)) →
    (∀ j : ℕ, ∀ p : P, (aBase : ℝ) + 1 < h p → (p ∈ U true ∨ p ∈ U false) →
          let i : I := .inl p
          ∃ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Z₁ : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ ∧
            IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
            0 < t ∧ (∀ z, α z = L₀ (L₀.symm c + t • z)) ∧
            α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z₁)) ∧
            (∀ z ∈ O, Z₁ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∃ e, q ∈ U e ∧ (aBase : ℝ) + 1 ≤ h q ∧
                  ∀ s, ASDReference.endCoefficient E e q (F.symm (op (Z₁ z) (F s))) =
                    op (ρ₀ (Y e j q)) (ASDReference.endCoefficient E e q s)) ∧
            0 ∈ O) →
    (∀ j : ℕ, ∀ p₀ : M, (b : ℝ) < actualCompletedHeight disk p₀ →
      ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (O : Set X),
        SameOriginalChartRows S x i R Aloc →
        0 < t → (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
        let Rel := fun (z : X) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
          proj i (α z) = p.val ∧ Frame i (α z) p A
        (∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p A, Rel z p A) →
        ∃ D' : Set M, IsOpen D' ∧ p₀ ∈ D' ∧ D' ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D')
          ∃ Z : X → Matrix2, (∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z)) ∧
            (∀ z ∈ Ω, Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
                ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
                  ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Z z) (F s))) =
                    op (ρ₀ (Y e j p)) (ASDReference.endCoefficient E e p s)) →
    (∀ p₀ ∈ C, ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X)
        (t : ℝ) (α : X ≃ₜ X) (O : Set X),
        SameOriginalChartRows S x i R Aloc → 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
        let Rel := fun (z : X) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
          proj i (α z) = p.val ∧ Frame i (α z) p A
        (∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p A, Rel z p A) →
        ∃ V₁ : Set M, IsOpen V₁ ∧ p₀ ∈ V₁ ∧ V₁ ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
          ∃ w : X → ℝ, ContDiffOn ℝ ∞ w Ω ∧ (∀ z ∈ Ω, w z ∈ Icc (0 : ℝ) 1) ∧
            (∀ z ∈ Ω, ∀ p A, Rel z p A → w z = a p) ∧
            ∃ k : ℕ, ∀ τ : ℕ → ℕ, StrictMono τ → (∀ n, k ≤ τ n) →
              ∃ (Z : ℕ → X → Matrix2) (c g : Fin 4 → ℕ → X → Matrix2),
                (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
                (∀ z ∈ Ω, ∀ j, StrongReadAt 3 z (c j)) ∧
                (∀ n, ∀ z ∈ Ω, ∀ j, fderiv ℝ (Z n) z (basis₄ j) + c j n z * Z n z =
                  Z n z * g j n z) ∧
                (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
                  g j n z = matrixRead (t • ∑ l : Fin 4,
                    (L₀ (basis₄ j)).ofLp l • Aloc (Φ (τ n)) l (α z))) ∧
                (∀ n, ∀ z ∈ Ω, Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                (∀ n, ∀ z ∈ Ω, ∀ p A, Rel z p A → ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
                  ∀ s,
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
      (∀ n, S.Equivalent (x (φ n)) (z n)) ∧ CauchySeq z := one_bounded_seam_never_sees_the_moving_clock_in_the_limit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBoundedSeamNeverSeesTheMovingClockInTheLimit

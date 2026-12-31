import KnotHolonomy.ProofExecution20261113.OriginalOnlyThePhysicalSlabGermsAndTheMovingLiftsRemain
import KnotHolonomy.ProofExecution20261113.OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits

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

open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

open private countable_subsequence_tails from
  KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalSubsequencesOnThePhysicalSeamShareOneGlobalCauchyTail

universe u

open TopologicalSpace in
/-- The open set and the chart are allowed to depend on the subsequence.
The label records the type of chart at the center. -/
private theorem common_tail_of_local_selections
    (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    (Z : Bool → Set X) (G : Bool → Set X → (ℕ → ℕ) → Prop)
    (hloc : ∀ b, ∀ p ∈ Z b, ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (U : Set X) (q : ℕ → ℕ), IsOpen U ∧ p ∈ U ∧ StrictMono q ∧ G b U (s ∘ q)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ b, ∀ p ∈ Z b,
      ∃ (U : Set X) (t v : ℕ → ℕ) (k : ℕ),
        IsOpen U ∧ p ∈ U ∧ StrictMono t ∧ StrictMono v ∧ G b U t ∧
        ∀ n, r (k + n) = t (v n) := by
  classical
  let _ : Countable ↥(countableBasis X) := (countable_countableBasis X).to_subtype
  let I := Bool × ↥(countableBasis X)
  let H := fun (i : I) (s : ℕ → ℕ) =>
    ∃ (U : Set X) (t z : ℕ → ℕ),
      IsOpen U ∧ i.2.val ⊆ U ∧ StrictMono t ∧ StrictMono z ∧ G i.1 U t ∧
        ∀ n, s n = t (z n)
  let P := fun (i : I) (s : ℕ → ℕ) =>
    StrictMono s ∧ (H i s ∨ ¬ ∃ q : ℕ → ℕ, StrictMono q ∧ H i (s ∘ q))
  have hstep : ∀ i (s : ℕ → ℕ), StrictMono s →
      ∃ q : ℕ → ℕ, StrictMono q ∧ P i (s ∘ q) := by
    intro i s hs
    by_cases h : ∃ q : ℕ → ℕ, StrictMono q ∧ H i (s ∘ q)
    · obtain ⟨q, hq, hH⟩ := h
      exact ⟨q, hq, hs.comp hq, Or.inl hH⟩
    · exact ⟨id, strictMono_id, hs, Or.inr h⟩
  obtain ⟨r, hr, ht⟩ := countable_subsequence_tails I P hstep
  refine ⟨r, hr, ?_⟩
  intro b p hp
  obtain ⟨U₀, τ, hU₀, hp₀, hτ, hG⟩ := hloc b p hp r hr
  obtain ⟨B, hB, hpB, hsub⟩ :=
    (isBasis_countableBasis X).exists_subset_of_mem_open hp₀ hU₀
  let i : I := (b, ⟨B,hB⟩)
  obtain ⟨s, ρ, k, ⟨hs, hP⟩, _, he⟩ := ht i
  have hρ : StrictMono ρ := by
    intro a c hac
    apply hs.lt_iff_lt.mp
    rw [← he a, ← he c]
    exact hr (Nat.add_lt_add_left hac _)
  rcases hP with hH | hn
  · obtain ⟨U, t, z, hU, hBU, ht₀, hz, hg, heq⟩ := hH
    exact ⟨U, t, z ∘ ρ, k, hU, hBU hpB, ht₀, hz.comp hρ, hg,
      fun n => (he n).trans (heq (ρ n))⟩
  · let q := fun n => ρ (τ (k + n) - k)
    have hq (n : ℕ) : s (q n) = r (τ (k + n)) := by
      have hk : k ≤ τ (k + n) := (Nat.le_add_right k n).trans (hτ.id_le (k + n))
      dsimp only [q]
      rw [← he, Nat.add_sub_of_le hk]
    have hmono : StrictMono q := by
      intro a c hac
      apply hs.lt_iff_lt.mp
      rw [hq a, hq c]
      exact hr (hτ (Nat.add_lt_add_left hac _))
    exact (hn ⟨q, hmono, U₀, r ∘ τ, fun n => k+n, hU₀, hsub, hr.comp hτ,
      fun _ _ h => Nat.add_lt_add_left h _, hG, hq⟩).elim

private theorem align_tail (r ξ v : ℕ → ℕ) (k₀ k₁ : ℕ) (hv : StrictMono v)
    (he : ∀ n, r (k₀ + n) = ξ (v n)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ n, ξ (k₁ + d n) = r (k₀ + k₁ + n) := by
  let d := fun n => v (k₁ + n) - k₁
  have hd (n : ℕ) : k₁ + d n = v (k₁ + n) :=
    Nat.add_sub_of_le ((Nat.le_add_right k₁ n).trans (hv.id_le (k₁ + n)))
  refine ⟨d, ?_, ?_⟩
  · intro a b hab
    suffices k₁ + d a < k₁ + d b from Nat.lt_of_add_lt_add_left this
    rw [hd, hd]
    exact hv (Nat.add_lt_add_left hab _)
  · intro n
    rw [hd, Nat.add_assoc k₀, he]

theorem local_subsequences_on_the_physical_seam_share_one_global_cauchy_tail :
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
    S.GeometryConditions → Measured S → S.order = 4 →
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
    (∀ i R A, SameOriginalChartRows S x i R A →
      ∀ (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X), 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        ∀ O : Set X, IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ z ∈ O, α z ∈ valid₀ i ∧ (aBase : ℝ) + 1 < hAmbient (proj i (α z))) →
        GermRead i α O) →
    ∀ color : M → Bool,
    let Seam := fun (label : Bool) (V₀ : Set M) (ξ : ℕ → ℕ) =>
      ∀ p₀ ∈ V₀, (aBase : ℝ) + 2 ≤ hAmbient p₀ → color p₀ = label →
      ∀ D : Set M, IsOpen D → p₀ ∈ D →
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
          ∃ k : ℕ, let τ := fun n : ℕ => ξ (k + n);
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
                  op (ρ₀ (W e (τ n) p)) (ASDReference.endCoefficient E e p s))
    (∀ p₀ : M, (aBase : ℝ) + 2 ≤ hAmbient p₀ → ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (V₀ : Set M) (q₀ : ℕ → ℕ), IsOpen V₀ ∧ p₀ ∈ V₀ ∧ StrictMono q₀ ∧
        Seam (color p₀) V₀ (s ∘ q₀)) →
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
    1 < ν → ActualFlatNormalConvention S → S.BoundaryIsFlat → ActualSourceFrameReads S →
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
  intro gmet μ ctr M proj valid₀ Phys h U hg hmeas horder
    c hc θ hθ σ χend aBase N Φ ha hΦ hN F₀ hF₁ hF₂ ρ₀ hρ ε g' J₀ w L j₀ θcut q
    ψ₀ hψ x basis₄ W Lift hAmbient Reads GermRead
    b a hLift
    hraw color Seam hseam hmono density hdensity A hA
    energy upper b' E₀ hE₀ vrow bandMeasure hv hsmall
    TF plus hν₁ hNormal hFlat hFrames R v Cbound hSource hPlus
    Z value further BN body htable P₁ Vout hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero
    hε raw Good err enc htest henc hglobal hgood hnorm hsafe

  let high : Set M := {p | (aBase : ℝ) + 2 ≤ hAmbient p}
  obtain ⟨r, hr, htail⟩ := common_tail_of_local_selections M
    (fun label => {p | p ∈ high ∧ color p = label}) Seam (by
      intro label p hp
      have hlabel : color p = label := hp.2
      subst label
      exact hseam p hp.1)
  have hbody : ∀ p : M, hAmbient p ≤ (b : ℝ) → Lift (Φ ∘ r) (F₀ ∘ r) p := by
    intro p hp
    exact OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence.every_eventual_physical_lift_is_local_and_survives_the_same_subsequence
      S x Φ F₀ p (hLift p hp) r hr.tendsto_atTop Set.univ isOpen_univ (Set.mem_univ p)
      (F₀ ∘ r) (Eventually.of_forall fun _ _ _ => rfl)
  refine OriginalOnlyThePhysicalSlabGermsAndTheMovingLiftsRemain.only_the_physical_slab_germs_and_the_moving_lifts_remain
    S hg hmeas horder c hc θ hθ aBase N (Φ ∘ r) ha (fun n => hΦ (r n)) hN
    (F₀ ∘ r) (fun n => hF₁ (r n)) (fun n => hF₂ (r n)) ρ₀ hρ ε g' J₀
    ψ₀ hψ x hbody ?_ ?_ (hmono.comp hr)
    density hdensity A hA b' E₀ hE₀ vrow hv hsmall hν₁ hNormal hFlat hFrames
    R v Cbound hSource hPlus Z value further BN body htable P₁ Vout hcut hfixed
    γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero hε raw Good err htest henc hglobal hgood hnorm (fun e j => hsafe e (r j))
  · intro i R₀ Aloc hrows L₀ t α ht hα hball O ho hs hvalid y hy j
    exact hraw i R₀ Aloc hrows L₀ t α ht hα hball O ho hs hvalid y hy (r j)
  intro p₀ hp D hD hpD i R₀ Aloc L₀ t α O hrows ht hα hball ho hs hcomp
  obtain ⟨V₀, ξ, v₀, k₀, _, hpV₀, _, hv₀, hloc, he⟩ := htail (color p₀) p₀ ⟨hp, rfl⟩
  obtain ⟨V₁, hV₁, hpV, hsub, k₁, Y, c₀, f, hY, hc₀, heq, hf, hread⟩ :=
    hloc p₀ hpV₀ hp rfl D hD hpD i R₀ Aloc L₀ t α O hrows ht hα hball ho hs hcomp
  obtain ⟨d, hd, hseq⟩ := align_tail r ξ v₀ k₀ k₁ hv₀ he
  refine ⟨V₁, hV₁, hpV, hsub, k₀ + k₁, Y ∘ d, (fun j => c₀ j ∘ d), f ∘ d,
    (fun n => hY (d n)), (fun z hz j => reindexRead (hc₀ z hz j) d (Or.inr hd.tendsto_atTop)),
    (fun n => heq (d n)), ?_, ?_⟩
  · intro n
    filter_upwards [hf (d n)] with z hz
    intro j
    exact (hz j).trans (congrArg (fun a₀ : ℕ => t • ∑ l : Fin 4,
      (L₀ (basis₄ j)).ofLp l • Aloc (Φ a₀) l (α z)) (hseq n))
  · intro n z hz p hpz
    obtain ⟨e, heU, hheight, hF⟩ := hread (d n) z hz p hpz
    refine ⟨e, heU, hheight, fun F hFrame s => ?_⟩
    exact (hF F hFrame s).trans (congrArg (fun a₀ : ℕ =>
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
    S.GeometryConditions → Measured S → S.order = 4 →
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
    (∀ i R A, SameOriginalChartRows S x i R A →
      ∀ (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X), 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        ∀ O : Set X, IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ z ∈ O, α z ∈ valid₀ i ∧ (aBase : ℝ) + 1 < hAmbient (proj i (α z))) →
        GermRead i α O) →
    ∀ color : M → Bool,
    let Seam := fun (label : Bool) (V₀ : Set M) (ξ : ℕ → ℕ) =>
      ∀ p₀ ∈ V₀, (aBase : ℝ) + 2 ≤ hAmbient p₀ → color p₀ = label →
      ∀ D : Set M, IsOpen D → p₀ ∈ D →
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
          ∃ k : ℕ, let τ := fun n : ℕ => ξ (k + n);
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
                  op (ρ₀ (W e (τ n) p)) (ASDReference.endCoefficient E e p s))
    (∀ p₀ : M, (aBase : ℝ) + 2 ≤ hAmbient p₀ → ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (V₀ : Set M) (q₀ : ℕ → ℕ), IsOpen V₀ ∧ p₀ ∈ V₀ ∧ StrictMono q₀ ∧
        Seam (color p₀) V₀ (s ∘ q₀)) →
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
    1 < ν → ActualFlatNormalConvention S → S.BoundaryIsFlat → ActualSourceFrameReads S →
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
      (∀ n, S.Equivalent (x (φ n)) (z n)) ∧ CauchySeq z := local_subsequences_on_the_physical_seam_share_one_global_cauchy_tail.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLocalSubsequencesOnThePhysicalSeamShareOneGlobalCauchyTail

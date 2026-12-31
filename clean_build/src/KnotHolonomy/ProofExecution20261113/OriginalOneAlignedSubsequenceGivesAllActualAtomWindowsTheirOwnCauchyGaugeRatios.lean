import KnotHolonomy.ProofExecution20261113.OriginalACommonSubsequenceForAllLocalGaugeRatiosWithTheirActualDifferentStartingTimes
import KnotHolonomy.ProofExecution20261113.OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000
open OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
set_option maxHeartbeats 110000000
open OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame OriginalInverseSectionChangeOnAnOrdinaryWindowCarriesTheSamePhysicalAction
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
set_option maxHeartbeats 117000000
set_option maxRecDepth 52000
open OriginalPointwisePhysicalLiftsGiveASingleContinuousActionOnTheWholeOpenCore OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle
set_option maxHeartbeats 140000000
open OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood
set_option maxHeartbeats 145000000
open OriginalOneDiagonalSubsequenceCarriesSummableComparisonsOnEveryPrescribedCompactCore OriginalEveryPhysicalLiftHasItsActualUniformLimitInTheSameOrderedFiberProducts OriginalUniformMatrixConvergenceLiftsToTheSameActualAdjointCoefficients
set_option maxHeartbeats 166000000
open OriginalSameOrderedProductsGiveUniformActualAdjointLimitsAlongOneStrictSubsequence
set_option maxRecDepth 64000
open OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits OriginalAllClassicalGaugeRatiosAndTheirFirstRowsConvergeOnOneRefinement
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open scoped BoundedContinuousFunction Classical
set_option maxHeartbeats 195000000
open OriginalACommonSubsequenceForAllLocalGaugeRatiosWithTheirActualDifferentStartingTimes OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits
open private readOnBall readOnBall_eq readOnBall_continuous shiftedReadings from KnotHolonomy.ProofExecution20261113.OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits
def KnotHolonomy.ProofExecution20261113.OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios.SameActualCauchyWindows.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (ϕ : ℕ → ℕ) (u₀ : ↥D₀ → ℕ → E4 → SU2)
    (Z : Set (Completion.Ambient disk)) : Prop :=
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let V₀ := fun i => α i ⁻¹' valid i
    let q := fun i => proj i ∘ α i
    let e := S4StereographicMetric.basis
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let X₀ := ASDWeightedGauge.OriginalTotal E
    let Good := fun (U : Set P) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) =>
      let Z₀ := (fun z : X₀ => z.proj) ⁻¹' U
      (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
      (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
      ContinuousOn (fun z : X₀ => (⟨z.proj, g z.proj z.snd⟩ : X₀)) Z₀ ∧
      ContinuousOn (fun z : X₀ => (⟨z.proj, (g z.proj).symm z.snd⟩ : X₀)) Z₀
    ∃ d : ℕ,
      let idx := fun n => ψ (d + n)
      ∃ (C₀ : Finset (Set M)) (τ : ↥C₀ → ↥D₀),
        (∀ p ∈ Z, ∃ W : ↥C₀, p ∈ W.val) ∧
        (∀ W : ↥C₀,
          let i := (τ W).val
          let X := V₀ i ∩ q i ⁻¹' W.val
          IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ O i ∧
            IsOpen X ∧ X ⊆ B₂) ∧
        let U := {p : P | ∃ W : ↥C₀, p.val ∈ W.val}
        IsOpen U ∧ (∀ p : P, p.val ∈ Z → p ∈ U) ∧
        ∃ (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
          (Q : ↥C₀ → ℕ → E4 → Matrix2) (B : ↥C₀ → ℕ → Fin 4 → E4 → V)
          (C₁ : ↥C₀ → Fin 4 → E4 → V),
          (∀ n, Good U (f n)) ∧
          ∀ W : ↥C₀,
            let i := (τ W).val
            let X := V₀ i ∩ q i ⁻¹' W.val
            (∀ᵐ z ∂(volume : Measure E4).restrict X,
              ∃ p : P, q i z = p.val ∧ ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
            (∀ n, ContDiffOn ℝ 1 (Q W n) X ∧
              ∀ z ∈ X, Q W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                ∀ p : P, q i z = p.val → ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
                  Frame i (α i z) p A → ∀ v, op (Q W n z) (A v) = A (f n p v)) ∧
            (∀ n j, ContinuousOn (B W n j) X ∧
              ∀ z ∈ X, fderiv ℝ (Q W n) z (e j) + matrixRead (B W n j z) * Q W n z =
                Q W n z * matrixRead (F (τ W) (idx n) j z)) ∧
            (∀ j, ContinuousOn (C₁ W j) X ∧
              TendstoUniformlyOn (fun n => B W n j) (C₁ W j) atTop X) ∧
            ∀ z ∈ X, CauchySeq (fun n =>
              (u₀ (τ W) (ϕ (d + n)) z : Matrix2) * star (Q W n z))

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios

universe u

private theorem first_gauge_on_an_actual_window
    (X : Set E4) (hX : X ⊆ Metric.ball (0 : E4) (1 / 8))
    (F : ℕ → Fin 4 → E4 → V)
    (u₀ : ℕ → E4 → SU2)
    (A : ℕ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V))
    (ψ ϕ : ℕ → ℕ) (d : ℕ)
    (hu : ∀ n, ContDiffOn ℝ 1 (fun z => (u₀ (ϕ n) z : Matrix2))
        (Metric.ball (0 : E4) (1/8)) ∧
      ∀ z, ∀ hz : z ∈ Metric.ball (0 : E4) (1/8), ∀ j,
        fderiv ℝ (fun y => (u₀ (ϕ n) y : Matrix2)) z (S4StereographicMetric.basis j) =
          (u₀ (ϕ n) z : Matrix2) * matrixRead (F (ψ n) j z) -
          matrixRead (A (ϕ n) j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ (ϕ n) z : Matrix2)) :
    let U := fun n z => (u₀ (ϕ (d + n)) z : Matrix2)
    let R := fun n j => readOnBall (A (ϕ (d + n)) j)
    ∀ n, ContDiffOn ℝ 1 (U n) X ∧
      ∀ j z, z ∈ X →
        fderiv ℝ (U n) z (S4StereographicMetric.basis j) =
          U n z * matrixRead (F (ψ (d + n)) j z) - matrixRead (R n j z) * U n z := by
  intro U R n
  refine ⟨(hu (d + n)).1.mono hX, ?_⟩
  intro j z hz
  have hread : R n j z =
      A (ϕ (d + n)) j ⟨z,Metric.ball_subset_closedBall (hX hz)⟩ :=
    readOnBall_eq _ (hX hz)
  rw [hread]
  exact (hu (d + n)).2 z (hX hz) j

private theorem transport_second_gauge_rows
    (X : Set E4) (F : ℕ → Fin 4 → E4 → V)
    (B : ℕ → Fin 4 → E4 → V) (Q : ℕ → E4 → Matrix2)
    (ψ r ρ : ℕ → ℕ) (d : ℕ) (s : ℕ → ℕ)
    (htime : ∀ n, d + s n = r (ρ (d + n)))
    (hrow : ∀ n j, ContinuousOn (B n j) X ∧
      ∀ z ∈ X, fderiv ℝ (Q n) z (S4StereographicMetric.basis j) +
        matrixRead (B n j z) * Q n z = Q n z * matrixRead (F (ψ (d + n)) j z)) :
    ∀ n j, ContinuousOn (B (s n) j) X ∧
      ∀ z ∈ X, fderiv ℝ (Q (s n)) z (S4StereographicMetric.basis j) +
        matrixRead (B (s n) j z) * Q (s n) z =
          Q (s n) z * matrixRead (F ((ψ ∘ r ∘ ρ) (d + n)) j z) := by
  intro n j
  obtain ⟨hcontinuous, heq⟩ := hrow (s n) j
  refine ⟨hcontinuous, ?_⟩
  intro z hz
  have he := heq z hz
  rw [htime n] at he
  exact he

private theorem transport_actual_cauchy_ratios
    (X : Set E4) (u₀ : ℕ → E4 → SU2) (Q : ℕ → E4 → Matrix2)
    (ϕ r ρ : ℕ → ℕ) (d : ℕ) (s : ℕ → ℕ)
    (htime : ∀ n, d + s n = r (ρ (d + n)))
    (hc : ∀ z ∈ X, CauchySeq (fun n =>
      (u₀ (ϕ (d + s n)) z : Matrix2) * star (Q (s n) z))) :
    ∀ z ∈ X, CauchySeq (fun n =>
      (u₀ ((ϕ ∘ r ∘ ρ) (d + n)) z : Matrix2) * star (Q (s n) z)) := by
  intro z hz
  have heq :
      (fun n => (u₀ ((ϕ ∘ r ∘ ρ) (d + n)) z : Matrix2) * star (Q (s n) z)) =
      (fun n => (u₀ (ϕ (d + s n)) z : Matrix2) * star (Q (s n) z)) := by
    funext n
    change (u₀ (ϕ (r (ρ (d + n)))) z : Matrix2) * star (Q (s n) z) = _
    rw [htime n]
  rw [heq]
  exact hc z hz

theorem all_countably_many_compact_cores_have_compatible_physical_gauges_along_a_single_retained_sequence :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (ϕ : ℕ → ℕ) (u₀ : ↥D₀ → ℕ → E4 → SU2)
    (A : ↥D₀ → ℕ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V))
    (a : ↥D₀ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)),
    let B₀ := Metric.ball (0 : E4) (1 / 8)
    let e := S4StereographicMetric.basis
    StrictMono ψ → StrictMono ϕ →
    (∀ i j, Tendsto (fun n => A i n j) atTop (𝓝 (a i j))) →
    (∀ i n, ContDiffOn ℝ 1 (fun z => (u₀ i (ϕ n) z : Matrix2)) B₀ ∧
      ∀ z, ∀ hz : z ∈ B₀, ∀ j,
        fderiv ℝ (fun y => (u₀ i (ϕ n) y : Matrix2)) z (e j) =
          (u₀ i (ϕ n) z : Matrix2) * matrixRead (F i (ψ n) j z) -
          matrixRead (A i (ϕ n) j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ i (ϕ n) z : Matrix2)) →
    SameClassicalRatioLimits S D₀ α O ψ F ϕ u₀ A a →
    ∀ Z : ℕ → Set (Completion.Ambient disk), (∀ k, IsCompact (Z k)) →
      ∃ r : ℕ → ℕ, StrictMono r ∧
        ∀ ρ : ℕ → ℕ, StrictMono ρ →
          StrictMono (ψ ∘ r ∘ ρ) ∧ StrictMono (ϕ ∘ r ∘ ρ) ∧
          ∀ k, SameActualCauchyWindows S D₀ α O (ψ ∘ r ∘ ρ) F (ϕ ∘ r ∘ ρ) u₀ (Z k) := by
  intro Knot disk ν omega S D₀ α O ψ F ϕ u₀ A a B₀ basis hψ hϕ ha hu hlim Z hZ
  let G := S.completion
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let P := ASDGeometry.Complement G
  let : MeasurableSpace P := borel _
  let I := P ⊕ Completion.Surface disk
  let C := fun s => S.atlas.charts s
  let χ := fun a : P => extChartAt (𝓡 4) a
  let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
  let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
    (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
  let obs := fun i : I => Sum.elim
    (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
      (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
    (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
      if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
        (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
  let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
    (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
  let M := Completion.Ambient disk
  let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
  let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
    ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
      ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
        A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
  let V₀ := fun i => α i ⁻¹' valid i
  let q := fun i => proj i ∘ α i
  let e := basis
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  let X₀ := ASDWeightedGauge.OriginalTotal E
  let Good := fun (U : Set P) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) =>
    let Z₀ := (fun z : X₀ => z.proj) ⁻¹' U
    (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
    (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
    ContinuousOn (fun z : X₀ => (⟨z.proj, g z.proj z.snd⟩ : X₀)) Z₀ ∧
    ContinuousOn (fun z : X₀ => (⟨z.proj, (g z.proj).symm z.snd⟩ : X₀)) Z₀
  -- Keep each window family together with the original physical action.
  have core : ∀ k : ℕ,
      ∃ (d : ℕ) (C₀ : Finset (Set M)) (τ : ↥C₀ → ↥D₀)
          (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
          (Q : ↥C₀ → ℕ → E4 → Matrix2) (B : ↥C₀ → ℕ → Fin 4 → E4 → V)
          (C₁ : ↥C₀ → Fin 4 → E4 → V),
        let idx := fun n => ψ (d + n)
        (∀ p ∈ Z k, ∃ W : ↥C₀, p ∈ W.val) ∧
        (∀ W : ↥C₀,
          let i := (τ W).val
          let X := V₀ i ∩ q i ⁻¹' W.val
          IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ O i ∧
            IsOpen X ∧ X ⊆ B₂) ∧
        let U := {p : P | ∃ W : ↥C₀, p.val ∈ W.val}
        IsOpen U ∧ (∀ p : P, p.val ∈ Z k → p ∈ U) ∧
          (∀ n, Good U (f n)) ∧
          ∀ W : ↥C₀,
            let i := (τ W).val
            let X := V₀ i ∩ q i ⁻¹' W.val
            (∀ᵐ z ∂(volume : Measure E4).restrict X,
              ∃ p : P, q i z = p.val ∧ ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
            (∀ n, ContDiffOn ℝ 1 (Q W n) X ∧
              ∀ z ∈ X, Q W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                ∀ p : P, q i z = p.val → ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
                  Frame i (α i z) p A → ∀ v, op (Q W n z) (A v) = A (f n p v)) ∧
            (∀ n j, ContinuousOn (B W n j) X ∧
              ∀ z ∈ X, fderiv ℝ (Q W n) z (e j) + matrixRead (B W n j z) * Q W n z =
                Q W n z * matrixRead (F (τ W) (idx n) j z)) ∧
            (∀ j, ContinuousOn (C₁ W j) X ∧
              TendstoUniformlyOn (fun n => B W n j) (C₁ W j) atTop X) := by
    intro k
    obtain ⟨d, C₀, τ, hcover, hgeom, hopen, hinside, f, Q, B, C₁,
      _, hgood, hcoord, _⟩ := hlim (Z k) (hZ k)
    refine ⟨d, C₀, τ, f, Q, B, C₁, hcover, hgeom, hopen, hinside, hgood, ?_⟩
    intro W i X
    obtain ⟨hframe, _, hQ, hB, hC⟩ := hcoord W
    exact ⟨hframe, hQ, hB, hC⟩
  choose d C₀ τ f Q B C₁ hcore using core
  let L := Σ k : ℕ, ↥(C₀ k)
  let t := fun W : L => τ W.1 W.2
  let D := fun W : L => d W.1
  let X := fun W : L =>
    V₀ (t W).val ∩ q (t W).val ⁻¹' W.2.val
  let Y := fun (W : L) (n : ℕ) => F (t W) (ψ (D W + n))
  let R := fun (W : L) (n : ℕ) (j : Fin 4) =>
    readOnBall (A (t W) (ϕ (D W + n)) j)
  let p := fun (W : L) (j : Fin 4) => readOnBall (a (t W) j)
  let U := fun (W : L) (n : ℕ) (z : E4) =>
    (u₀ (t W) (ϕ (D W + n)) z : Matrix2)
  let Q' := fun W : L => Q W.1 W.2
  let B' := fun W : L => B W.1 W.2
  let C' := fun W : L => C₁ W.1 W.2
  have hgeom := fun W : L => (hcore W.1).2.1 W.2
  have hcoord := fun W : L => (hcore W.1).2.2.2.2.2 W.2
  have hx : ∀ W, IsOpen (X W) := fun W => (hgeom W).2.2.2.1
  have hs : ∀ W, X W ⊆ B₀ := fun W => (hgeom W).2.2.2.2
  have hlocal := fun W : L =>
    first_gauge_on_an_actual_window (X W) (hs W)
      (F (t W)) (u₀ (t W)) (A (t W)) ψ ϕ (D W) (hu (t W))
  have hd : ∀ W n, ContDiffOn ℝ 1 (U W n) (X W) ∧
      ContDiffOn ℝ 1 (Q' W n) (X W) := by
    intro W n
    exact ⟨(hlocal W n).1, ((hcoord W).2.1 n).1⟩
  have hg : ∀ W n z, z ∈ X W →
      U W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Q' W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro W n z hz
    exact ⟨(u₀ (t W) (ϕ (D W + n)) z).property,
      (((hcoord W).2.1 n).2 z hz).1⟩
  have hfirst : ∀ W n j z, z ∈ X W →
      fderiv ℝ (U W n) z (e j) =
        U W n z * matrixRead (Y W n j z) -
          matrixRead (R W n j z) * U W n z := by
    intro W n
    exact (hlocal W n).2
  have hsecond : ∀ W n j z, z ∈ X W →
      fderiv ℝ (Q' W n) z (e j) + matrixRead (B' W n j z) * Q' W n z =
        Q' W n z * matrixRead (Y W n j z) := by
    intro W n j
    exact ((hcoord W).2.2.1 n j).2
  have hc : ∀ W n j,
      ContinuousOn (R W n j) (X W) ∧ ContinuousOn (B' W n j) (X W) := by
    intro W n j
    exact ⟨readOnBall_continuous (A (t W) (ϕ (D W + n)) j) (hs W),
      ((hcoord W).2.2.1 n j).1⟩
  have hl : ∀ W j,
      ContinuousOn (p W j) (X W) ∧ ContinuousOn (C' W j) (X W) ∧
      TendstoUniformlyOn (fun n => R W n j) (p W j) atTop (X W) ∧
      TendstoUniformlyOn (fun n => B' W n j) (C' W j) atTop (X W) := by
    intro W j
    obtain ⟨hp, hR⟩ :=
      shiftedReadings (A (t W)) (a (t W)) (ha (t W)) ϕ (D W) hϕ (hs W) j
    obtain ⟨hC, hB⟩ := (hcoord W).2.2.2 j
    exact ⟨hp, hC, hR, hB⟩
  obtain ⟨r, hr, hall⟩ :=
    all_countably_many_shifted_physical_gauge_ratios_converge_on_the_same_subsequence_with_their_own_offsets
      X D Y R B' U Q' p C' hx hd hg hfirst hsecond hc hl
  refine ⟨r, hr, ?_⟩
  intro ρ hρ
  obtain ⟨hmono, hratios⟩ := hall ρ hρ
  refine ⟨hψ.comp hmono, hϕ.comp hmono, ?_⟩
  intro k
  obtain ⟨hcover, hgeometry, hopen, hinside, hgood, hcharts⟩ := hcore k
  let s := fun n => r (ρ (d k + n)) - d k
  let fₖ := fun n => f k (s n)
  let Qₖ := fun (W : ↥(C₀ k)) n => Q k W (s n)
  let Bₖ := fun (W : ↥(C₀ k)) n => B k W (s n)
  unfold SameActualCauchyWindows
  refine ⟨d k, C₀ k, τ k, hcover, hgeometry, hopen, hinside,
    fₖ, Qₖ, Bₖ, C₁ k, fun n => hgood (s n), ?_⟩
  intro W i XW
  obtain ⟨hframe, hQ, hB, hC⟩ := hcharts W
  obtain ⟨_, htime, hrows, _, hcauchy, _⟩ := hratios ⟨k, W⟩
  refine ⟨hframe, fun n => hQ (s n), ?_, ?_, ?_⟩
  · exact transport_second_gauge_rows XW (F (τ k W)) (B k W) (Q k W)
      ψ r ρ (d k) s htime hB
  · intro j
    exact ⟨(hC j).1, hrows j⟩
  · exact transport_actual_cauchy_ratios XW (u₀ (τ k W)) (Q k W)
      ϕ r ρ (d k) s htime hcauchy

end KnotHolonomy.ProofExecution20261113.OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios

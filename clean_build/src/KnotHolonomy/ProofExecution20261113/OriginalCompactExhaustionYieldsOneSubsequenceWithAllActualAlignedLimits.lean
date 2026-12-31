import KnotHolonomy.ProofExecution20261113.OriginalSameOrderedProductsGiveUniformActualAdjointLimitsAlongOneStrictSubsequence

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
def KnotHolonomy.ProofExecution20261113.OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits.SameAlignedPhysicalLimits.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V) : Prop :=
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
    ∀ Z : Set M, IsCompact Z → ∃ d : ℕ,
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
          (∀ p v, f 0 p v = v) ∧ (∀ n, Good U (f n)) ∧
          ∀ W : ↥C₀,
            let i := (τ W).val
            let X := V₀ i ∩ q i ⁻¹' W.val
            (∀ᵐ z ∂(volume : Measure E4).restrict X,
              ∃ p : P, q i z = p.val ∧ ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
            (∀ z, Q W 0 z = 1) ∧
            (∀ n, ContDiffOn ℝ 1 (Q W n) X ∧
              ∀ z ∈ X, Q W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                ∀ p : P, q i z = p.val → ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
                  Frame i (α i z) p A → ∀ v, op (Q W n z) (A v) = A (f n p v)) ∧
            (∀ n j, ContinuousOn (B W n j) X ∧
              ∀ z ∈ X, fderiv ℝ (Q W n) z (e j) + matrixRead (B W n j z) * Q W n z =
                Q W n z * matrixRead (F (τ W) (idx n) j z)) ∧
            ∀ j, ContinuousOn (C₁ W j) X ∧
              TendstoUniformlyOn (fun n => B W n j) (C₁ W j) atTop X

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits

universe u

/-- Choose the countable family before choosing any particular compact body.
The only topological inputs here are those of the supplied completion. -/
private theorem ambientCompactFamily
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    ∃ K : ℕ → Set (Completion.Ambient disk),
      (∀ d : ℕ, IsCompact (K d)) ∧
      ∀ Z : Set (Completion.Ambient disk), IsCompact Z → ∃ d : ℕ, Z ⊆ K d := by
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient disk) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient disk)
  let K := CompactExhaustion.choice (Completion.Ambient disk)
  refine ⟨fun d => K d, ?_, ?_⟩
  · intro d
    exact K.isCompact d
  · intro Z hZ
    exact K.exists_superset_of_isCompact hZ

/-- Both uses of the body are contravariant. The family of windows and
the open subset of the complement are fixed in this implication. -/
private theorem keepWindowsAndNeighborhood
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    {Z L : Set (Completion.Ambient disk)}
    (hZ : Z ⊆ L)
    (C₀ : Finset (Set (Completion.Ambient disk)))
    (U : Set (ASDGeometry.Complement S.completion))
    (hCover : ∀ x ∈ L, ∃ W : ↥C₀, x ∈ W.val)
    (hInside : ∀ p : ASDGeometry.Complement S.completion, p.val ∈ L → p ∈ U) :
    (∀ x ∈ Z, ∃ W : ↥C₀, x ∈ W.val) ∧
    (∀ p : ASDGeometry.Complement S.completion, p.val ∈ Z → p ∈ U) := by
  constructor
  · intro x hx
    exact hCover x (hZ hx)
  · intro p hp
    exact hInside p (hZ hp)

/-- Pass from an alignment on each member of a cofinal family to an
alignment for each compact body, with the same shifted indices. -/
private theorem cofinalAlignments
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (K : ℕ → Set (Completion.Ambient disk))
    (hCofinal : ∀ Z : Set (Completion.Ambient disk), IsCompact Z → ∃ d : ℕ, Z ⊆ K d)
    (hFamily :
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
      ∀ d : ℕ,
        let Z := K d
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
            (∀ p v, f 0 p v = v) ∧ (∀ n, Good U (f n)) ∧
            ∀ W : ↥C₀,
              let i := (τ W).val
              let X := V₀ i ∩ q i ⁻¹' W.val
              (∀ᵐ z ∂(volume : Measure E4).restrict X,
                ∃ p : P, q i z = p.val ∧ ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
              (∀ z, Q W 0 z = 1) ∧
              (∀ n, ContDiffOn ℝ 1 (Q W n) X ∧
                ∀ z ∈ X, Q W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                  ∀ p : P, q i z = p.val → ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
                    Frame i (α i z) p A → ∀ v, op (Q W n z) (A v) = A (f n p v)) ∧
              (∀ n j, ContinuousOn (B W n j) X ∧
                ∀ z ∈ X, fderiv ℝ (Q W n) z (e j) + matrixRead (B W n j z) * Q W n z =
                  Q W n z * matrixRead (F (τ W) (idx n) j z)) ∧
              ∀ j, ContinuousOn (C₁ W j) X ∧
                TendstoUniformlyOn (fun n => B W n j) (C₁ W j) atTop X) :
    SameAlignedPhysicalLimits S D₀ α O ψ F := by
  unfold SameAlignedPhysicalLimits
  -- Only now does the body enter the choice of the starting index.
  refine fun Z hZ => ?_
  obtain ⟨d, hZd⟩ := hCofinal Z hZ
  obtain ⟨C₀, τ, hCover, hWindows, hOpen, hInside, hActions⟩ := hFamily d
  let U := {p : ASDGeometry.Complement S.completion | ∃ W : ↥C₀, p.val ∈ W.val}
  obtain ⟨hCoverZ, hInsideZ⟩ :=
    keepWindowsAndNeighborhood S hZd C₀ U hCover hInside
  refine ⟨d, C₀, τ, hCoverZ, hWindows, hOpen, hInsideZ, ?_⟩
  -- In particular, the initial identity and the uniform limits are
  -- asserted on the original domains, with no new choice of frames.
  exact hActions

theorem a_single_strict_subsequence_aligns_the_actual_connections_on_every_compact_body_in_the_original_completion :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V),
    let B₀ := Metric.ball (0 : E4) (1 / 8)
    StrictMono ψ → (∀ i n j, ContinuousOn (F i n j) B₀) →
    SameContinuousPhysicalErrors S D₀ α O ψ F →
    ∃ r : ℕ → ℕ, StrictMono r ∧ StrictMono (ψ ∘ r) ∧
      SameAlignedPhysicalLimits S D₀ α O (ψ ∘ r) F := by
  intro Knot disk ν omega S D₀ α O ψ F
  intro B₀ hψ hF hErrors
  obtain ⟨K, hCompact, hCofinal⟩ := ambientCompactFamily S
  obtain ⟨r, hr, hψr, _, hFamily⟩ :=
    the_same_physical_indices_admit_one_continuous_alignment_per_core_with_uniform_actual_adjoint_limits_on_all_its_lifts
      S D₀ α O ψ F K hCompact hψ hF hErrors
  refine ⟨r, hr, hψr, ?_⟩
  exact cofinalAlignments S D₀ α O (ψ ∘ r) F K hCofinal hFamily

end KnotHolonomy.ProofExecution20261113.OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits

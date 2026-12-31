import KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalSubsequenceCarriesSummableComparisonsOnEveryPrescribedCompactCore
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLiftHasItsActualUniformLimitInTheSameOrderedFiberProducts
import KnotHolonomy.ProofExecution20261113.OriginalUniformMatrixConvergenceLiftsToTheSameActualAdjointCoefficients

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSameOrderedProductsGiveUniformActualAdjointLimitsAlongOneStrictSubsequence

universe u

private theorem dyadic_error_budget :
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) ∧
    ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := by
  have hbase : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsmall : (1 / 2 : ℝ) < 1 := by norm_num
  constructor
  · exact summable_geometric_of_lt_one hbase hsmall
  · intro n
    exact pow_nonneg hbase n

/- Restrict the original coefficients without changing the time labels.
There is no need to extend a coefficient beyond the given ball. -/
private theorem continuous_sampled_rows
    {ι : Type} {κ : Type*}
    (D : ι → Set E4)
    (τ : ι → κ)
    (F : κ → ℕ → Fin 4 → E4 → V)
    (idx : ℕ → ℕ)
    (hsmall : ∀ W, D W ⊆ Metric.ball (0 : E4) (1 / 8))
    (hF : ∀ i n j, ContinuousOn (F i n j) (Metric.ball (0 : E4) (1 / 8))) :
    ∀ W n j, ContinuousOn (F (τ W) (idx n) j) (D W) := by
  intro W n j
  have hbase := hF (τ W) (idx n) j
  exact hbase.mono (hsmall W)

/- Read the coefficients on the entire family of windows, keeping the
matrix products fixed. The identity for B is obtained pointwise from
the same witness that gives uniform convergence in the adjoint space. -/
private theorem actual_coefficients_on_the_fixed_products
    {ι : Type}
    (D : ι → Set E4)
    (A : ι → ℕ → Fin 4 → E4 → V)
    (Q : ι → ℕ → E4 → Matrix2)
    (L : ι → Fin 4 → E4 → Matrix2)
    (hopen : ∀ W, IsOpen (D W))
    (hA : ∀ W n j, ContinuousOn (A W n j) (D W))
    (hQ : ∀ W n, ContDiffOn ℝ 1 (Q W n) (D W) ∧
      ∀ z ∈ D W, Q W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let e := S4StereographicMetric.basis
    let row := fun (W : ι) (n : ℕ) (j : Fin 4) (z : E4) =>
      (Q W n z * matrixRead (A W n j z) -
        fderiv ℝ (Q W n) z (e j)) * star (Q W n z)
    (∀ W j, ContinuousOn (L W j) (D W) ∧
      TendstoUniformlyOn (fun n => row W n j) (L W j) atTop (D W)) →
    ∃ (B : ι → ℕ → Fin 4 → E4 → V)
      (C₁ : ι → Fin 4 → E4 → V),
      ∀ W,
        (∀ n j, ContinuousOn (B W n j) (D W) ∧
          ∀ z ∈ D W, fderiv ℝ (Q W n) z (e j) +
            matrixRead (B W n j z) * Q W n z =
              Q W n z * matrixRead (A W n j z)) ∧
        ∀ j, ContinuousOn (C₁ W j) (D W) ∧
          TendstoUniformlyOn (fun n => B W n j) (C₁ W j) atTop (D W) := by
  intro e row hL
  have hread (W : ι) :=
    the_transformed_connection_rows_and_their_uniform_limit_take_values_in_the_original_adjoint_space
      (D W) (A W) (Q W) (L W) (hopen W) (hA W) (hQ W) (hL W)
  choose B C₁ hBC using hread
  refine ⟨B, C₁, ?_⟩
  intro W
  have hB := (hBC W).1
  have hC := (hBC W).2
  constructor
  · intro n j
    have hnj := hB n j
    refine ⟨hnj.1, ?_⟩
    intro z hz
    exact (hnj.2 z hz).2
  · intro j
    have hj := hC j
    exact ⟨hj.1, hj.2.2⟩

theorem the_same_physical_indices_admit_one_continuous_alignment_per_core_with_uniform_actual_adjoint_limits_on_all_its_lifts :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (K : ℕ → Set (Completion.Ambient disk)),
    let B₀ := Metric.ball (0 : E4) (1 / 8)
    (∀ d, IsCompact (K d)) → StrictMono ψ →
    (∀ i n j, ContinuousOn (F i n j) B₀) →
    SameContinuousPhysicalErrors S D₀ α O ψ F →
    ∃ r : ℕ → ℕ, StrictMono r ∧ StrictMono (ψ ∘ r) ∧
      SameSummablePhysicalSteps S D₀ α O (ψ ∘ r) F K ∧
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
        let idx := fun n => ψ (r (d + n))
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
                TendstoUniformlyOn (fun n => B W n j) (C₁ W j) atTop X := by
  intro Knot disk ν omega S D₀ α O ψ F K B₀ hK hψ hF herrors
  obtain ⟨r, hr, hψr, hsteps⟩ :=
    one_strict_diagonal_choice_supplies_the_same_comparison_steps_on_each_compact_core_from_its_own_index_on
      S D₀ α O ψ F K hK hψ herrors
  refine ⟨r, hr, hψr, hsteps, ?_⟩
  -- Introduce the geometric data of the conclusion before opening
  -- any of the fixed-cover witnesses.
  intro G E J P I C χ T proj obs valid M B₂
  intro Frame V₀ q e op X₀ Good d
  obtain ⟨C₀, τ, hcover, hgeom, hopen, hinside, g, Y, hg, hY⟩ := hsteps d
  refine ⟨C₀, τ, hcover, hgeom, hopen, hinside, ?_⟩
  let U := {p : P | ∃ W : ↥C₀, p.val ∈ W.val}
  let idx := fun n : ℕ => ψ (r (d + n))
  let D := fun W : ↥C₀ =>
    let i := (τ W).val
    V₀ i ∩ q i ⁻¹' W.val
  let A := fun (W : ↥C₀) (n : ℕ) => F (τ W) (idx n)
  let δ := fun n : ℕ => (1 / 2 : ℝ) ^ n
  let R := fun (W : ↥C₀) (z : E4) (p : P)
      (B : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
    let i := (τ W).val
    q i z = p.val ∧ Frame i (α i z) p B

  have hD (W : ↥C₀) : IsOpen (D W) :=
    (hgeom W).2.2.2.1
  have hsmall (W : ↥C₀) : D W ⊆ B₀ :=
    (hgeom W).2.2.2.2
  have hA : ∀ W n j, ContinuousOn (A W n j) (D W) :=
    continuous_sampled_rows D τ F idx hsmall hF
  have hsum : Summable δ := dyadic_error_budget.1
  have hnonneg : ∀ n, 0 ≤ δ n := dyadic_error_budget.2

  -- The relation contains both the actual point and the frame. A
  -- comparison can therefore be applied on every lift satisfying R,
  -- independently of the exceptional set of the existence assertion.
  have hstep (W : ↥C₀) (n : ℕ) :
      ContDiffOn ℝ 1 (Y W n) (D W) ∧
      ∀ z ∈ D W, Y W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        (∀ j, ‖fderiv ℝ (Y W n) z (e j) +
          matrixRead (A W n j z) * Y W n z -
          Y W n z * matrixRead (A W (n+1) j z)‖ ≤ δ n) ∧
        ∀ p B, R W z p B → ∀ v,
          op (Y W n z) (B v) = B (g n p v) := by
    have h := (hY W).2 n
    refine ⟨h.1, ?_⟩
    intro z hz
    have hzY := h.2 z hz
    refine ⟨hzY.1, hzY.2.1, ?_⟩
    intro p B hR v
    exact hzY.2.2 p hR.1 B hR.2 v

  obtain ⟨f, Q, L, hfzero, _hfnext, hfgood, hproducts⟩ :=
    one_sequence_of_actual_fiber_actions_realizes_the_uniformly_aligned_rows_on_every_prescribed_lift
      S U g D A Y δ R hg hsum hnonneg hD hA hstep

  have hQ (W : ↥C₀) (n : ℕ) :
      ContDiffOn ℝ 1 (Q W n) (D W) ∧
      ∀ z ∈ D W, Q W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    have hprod := (hproducts W).2.2.1 n
    refine ⟨hprod.1, ?_⟩
    intro z hz
    exact (hprod.2 z hz).1
  let row := fun (W : ↥C₀) (n : ℕ) (j : Fin 4) (z : E4) =>
    (Q W n z * matrixRead (A W n j z) -
      fderiv ℝ (Q W n) z (e j)) * star (Q W n z)
  have hL (W : ↥C₀) (j : Fin 4) :
      ContinuousOn (L W j) (D W) ∧
      TendstoUniformlyOn (fun n => row W n j) (L W j) atTop (D W) :=
    (hproducts W).2.2.2.2 j
  obtain ⟨B, C₁, hcoeff⟩ :=
    actual_coefficients_on_the_fixed_products D A Q L hD hA hQ hL

  refine ⟨f, Q, B, C₁, hfzero, hfgood, ?_⟩
  intro W
  have hae := (hY W).1
  have hzero : ∀ z, Q W 0 z = 1 :=
    (hproducts W).1
  have hstrong :
      ∀ n j, ContinuousOn (B W n j) (D W) ∧
        ∀ z ∈ D W, fderiv ℝ (Q W n) z (e j) +
          matrixRead (B W n j z) * Q W n z =
            Q W n z * matrixRead (F (τ W) (idx n) j z) :=
    (hcoeff W).1
  have huniform :
      ∀ j, ContinuousOn (C₁ W j) (D W) ∧
        TendstoUniformlyOn (fun n => B W n j) (C₁ W j) atTop (D W) :=
    (hcoeff W).2
  refine ⟨hae, hzero, ?_, hstrong, huniform⟩
  intro n
  have hprod := (hproducts W).2.2.1 n
  refine ⟨hprod.1, ?_⟩
  intro z hz
  have hzQ := hprod.2 z hz
  refine ⟨hzQ.1, ?_⟩
  intro p hp T₀ hT v
  have hR : R W z p T₀ := ⟨hp, hT⟩
  exact hzQ.2 p T₀ hR v

end KnotHolonomy.ProofExecution20261113.OriginalSameOrderedProductsGiveUniformActualAdjointLimitsAlongOneStrictSubsequence

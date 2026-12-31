import KnotHolonomy.ProofExecution20261113.OriginalPointwisePhysicalLiftsGiveASingleContinuousActionOnTheWholeOpenCore
import KnotHolonomy.ProofExecution20261113.OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle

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
def KnotHolonomy.ProofExecution20261113.OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood.SameContinuousPhysicalErrors.{u}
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
    ∀ Z : Set M, IsCompact Z →
      ∃ (C₀ : Finset (Set M)) (τ : ↥C₀ → ↥D₀),
        (∀ p ∈ Z, ∃ W : ↥C₀, p ∈ W.val) ∧
        (∀ W : ↥C₀,
          let i := (τ W).val
          let X := V₀ i ∩ q i ⁻¹' W.val
          IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ O i ∧
            IsOpen X ∧ X ⊆ B₂) ∧
        let U := {p : P | ∃ W : ↥C₀, p.val ∈ W.val}
        let X₀ := ASDWeightedGauge.OriginalTotal E
        let Z₀ := (fun z : X₀ => z.proj) ⁻¹' U
        IsOpen U ∧ (∀ p : P, p.val ∈ Z → p ∈ U) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀,
          ∃ g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
            (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
            (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
            ContinuousOn (fun z : X₀ => (⟨z.proj, g z.proj z.snd⟩ : X₀)) Z₀ ∧
            ContinuousOn (fun z : X₀ => (⟨z.proj, (g z.proj).symm z.snd⟩ : X₀)) Z₀ ∧
            ∀ W : ↥C₀,
              let i := (τ W).val
              let X := V₀ i ∩ q i ⁻¹' W.val
              ∃ Y : E4 → Matrix2,
                ContDiffOn ℝ 1 Y X ∧
                (∀ z ∈ X, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                  ∀ k, ‖fderiv ℝ Y z (e k) + matrixRead (F (τ W) (ψ m) k z) * Y z -
                    Y z * matrixRead (F (τ W) (ψ n) k z)‖ < ε) ∧
                (∀ᵐ z ∂(volume : Measure E4).restrict X,
                  ∃ p : P, q i z = p.val ∧ ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
                ∀ z ∈ X, ∀ p : P, q i z = p.val →
                  ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A →
                    ∀ v, op (Y z) (A v) = A (g p v)

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood

universe u

private theorem open_neighborhood_of_covered_points
    {M P ι : Type} [TopologicalSpace M] [TopologicalSpace P]
    (v : P → M) (hv : Continuous v)
    (Z : Set M) (W : ι → Set M)
    (hcover : ∀ x ∈ Z, ∃ i, x ∈ W i)
    (hopen : ∀ i, IsOpen (W i)) :
    IsOpen {p : P | ∃ i, v p ∈ W i} ∧
      ∀ p : P, v p ∈ Z → p ∈ {p : P | ∃ i, v p ∈ W i} := by
  have hpre : ∀ i, IsOpen (v ⁻¹' W i) := by
    intro i
    exact (hopen i).preimage hv
  have heq : {p : P | ∃ i, v p ∈ W i} = ⋃ i, v ⁻¹' W i := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rw [heq]
    exact isOpen_iUnion hpre
  · intro p hp
    exact hcover (v p) hp

private theorem selected_windows_fit_the_descent
    {M ι : Type} [TopologicalSpace M]
    (W O : ι → Set M) (X : ι → Set E4) (B : Set E4)
    (hw : ∀ k, IsOpen (W k) ∧ IsCompact (closure (W k)) ∧
      closure (W k) ⊆ O k ∧ IsOpen (X k) ∧ X k ⊆ B) :
    ∀ k, W k ⊆ closure (O k) ∧ IsOpen (X k) ∧ X k ⊆ B := by
  intro k
  have hbuffer := (hw k).2.2.1
  have hinside : W k ⊆ O k := by
    intro p hp
    exact hbuffer (subset_closure hp)
  exact ⟨hinside.trans subset_closure, (hw k).2.2.2⟩

-- Keep the witness of a frame, even though the descent consumes only
-- the universal reading. Neither assertion requires a common null set
-- across windows.
private theorem separate_frame_and_reading
    {P : Type} (A : P → Type u)
    (X : Set E4)
    (overPoint : E4 → P → Prop)
    (frame read : E4 → ∀ p, A p → Prop)
    (h : ∀ᵐ z ∂(volume : Measure E4).restrict X,
      ∃ p : P, overPoint z p ∧
        (∃ a, frame z p a) ∧
        ∀ a, frame z p a → read z p a) :
    (∀ᵐ z ∂(volume : Measure E4).restrict X,
      ∃ p : P, overPoint z p ∧ ∃ a, frame z p a) ∧
    (∀ᵐ z ∂(volume : Measure E4).restrict X,
      ∃ p : P, overPoint z p ∧
        ∀ a, frame z p a → read z p a) := by
  constructor
  · filter_upwards [h] with z hz
    obtain ⟨p, hp, ha, _⟩ := hz
    exact ⟨p, hp, ha⟩
  · filter_upwards [h] with z hz
    obtain ⟨p, hp, _, hr⟩ := hz
    exact ⟨p, hp, hr⟩

private theorem keep_the_chosen_classical_matrix
    (X : Set E4) (Y : E4 → Matrix2)
    (e : Fin 4 → E4) (F G : Fin 4 → E4 → V) (ε : ℝ)
    (hY : ContDiffOn ℝ 1 Y X)
    (hdefect : ∀ z ∈ X, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ k, ‖fderiv ℝ Y z (e k) + matrixRead (F k z) * Y z -
        Y z * matrixRead (G k z)‖ < ε) :
    (ContDiffOn ℝ 1 Y X ∧
      ∀ z ∈ X, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ z ∈ X, ∀ k, ‖fderiv ℝ Y z (e k) + matrixRead (F k z) * Y z -
      Y z * matrixRead (G k z)‖ < ε) := by
  constructor
  · refine ⟨hY, ?_⟩
    intro z hz
    exact (hdefect z hz).1
  · intro z hz
    exact (hdefect z hz).2

theorem the_same_actual_pointwise_defect_is_realized_by_one_continuous_comparison_on_a_whole_neighborhood_of_each_compact_core :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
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
    let B₂ := Metric.ball (0 : E4) (1 / 8)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → E4 → V)
      (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ) (α : I → E4 ≃ₜ E4) (O : I → Set M),
      let q := fun i => proj i ∘ α i
      let lifts := fun (i : I) (K : Set M) => (α i ⁻¹' valid i) ∩ q i ⁻¹' K
      (∀ i, SameOriginalChartRows S x i (R i) (A₀ i)) →
      (∀ i, 0 < t i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i)) →
      (∀ i K, IsCompact K → K ⊆ closure (O i) →
        lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      ∀ (D₀ : Set I) (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V),
        SameClassicalPhysicalErrors S D₀ α O ψ F →
        SameContinuousPhysicalErrors S D₀ α O ψ F := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M B₂ hG
  intro x R A₀ L t α O q lifts hrows hscale hlifts
  intro D₀ ψ F hclassical
  unfold SameContinuousPhysicalErrors
  intro G' E' J' P'
  intro I' C' χ' T' proj' obs' valid' M' B' Frame V₀ q' e op
  intro Z hZ
  obtain ⟨C₀, τ, hcover, hwindows, hlate⟩ := hclassical Z hZ
  refine ⟨C₀, τ, hcover, hwindows, ?_⟩
  intro U X₀ Z₀
  let j := fun W : ↥C₀ => (τ W).val
  let windows := fun W : ↥C₀ => W.val
  let X := fun W : ↥C₀ => lifts (j W) (windows W)
  have hval : Continuous (fun p : P => p.val) :=
    continuous_subtype_val
  have hopen : ∀ W : ↥C₀, IsOpen (windows W) := by
    intro W
    exact (hwindows W).1
  obtain ⟨hU, hZU⟩ :=
    open_neighborhood_of_covered_points
      (fun p : P => p.val) hval Z windows hcover hopen
  refine ⟨hU, hZU, ?_⟩
  have hfit : ∀ W : ↥C₀,
      windows W ⊆ closure (O (j W)) ∧ IsOpen (X W) ∧ X W ⊆ B₂ :=
    selected_windows_fit_the_descent windows
      (fun W => O (j W)) X B₂ hwindows

  intro ε hε
  obtain ⟨N₀, hN⟩ := hlate ε hε
  refine ⟨N₀, ?_⟩
  intro m hm n hn
  obtain ⟨g, _, _, hlocal⟩ := hN m hm n hn
  -- Choose once for this ordered pair, before passing to any lift.
  let Y := fun W : ↥C₀ => Classical.choose (hlocal W)
  have hY := fun W : ↥C₀ => Classical.choose_spec (hlocal W)
  let A := fun p : P => E.Fiber p ≃ₗᵢ[ℂ] SU2Model
  let overPoint := fun (W : ↥C₀) (z : E4) (p : P) =>
    q (j W) z = p.val
  let frame := fun (W : ↥C₀) (z : E4) =>
    Frame (j W) (α (j W) z)
  let read := fun (W : ↥C₀) (z : E4) (p : P) (a : A p) =>
    ∀ v, op (Y W z) (a v) = a (g p v)
  have hsplit := fun W : ↥C₀ =>
    separate_frame_and_reading A (X W)
      (overPoint W) (frame W) (read W) (hY W).2.2
  have hmatrix := fun W : ↥C₀ =>
    keep_the_chosen_classical_matrix
      (X W) (Y W) e (F (τ W) (ψ m)) (F (τ W) (ψ n)) ε
      (hY W).1 (hY W).2.1
  have hdescent : ∀ W : ↥C₀,
      ContDiffOn ℝ 1 (Y W) (X W) ∧
      (∀ z ∈ X W, Y W z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ᵐ z ∂(volume : Measure E4).restrict (X W),
        ∃ p : P, overPoint W z p ∧
          ∀ a : A p, frame W z p a → read W z p a := by
    intro W
    exact ⟨(hmatrix W).1.1, (hmatrix W).1.2, (hsplit W).2⟩
  obtain ⟨f, hHerm, hDet, _, hforward, hinverse, hall⟩ :=
    one_comparison_on_the_actual_open_core_reads_every_lift_exactly_and_has_both_continuous_total_actions
      S hG x R A₀ L t α O hrows hscale hlifts
      (ι := ↥C₀) j windows Y g hfit hdescent
  refine ⟨f, hHerm, hDet, hforward, hinverse, ?_⟩
  intro W
  refine ⟨Y W, (hmatrix W).1.1, ?_, (hsplit W).1, ?_⟩
  · intro z hz
    exact ⟨(hmatrix W).1.2 z hz, (hmatrix W).2 z hz⟩
  · intro z hz p hp a ha
    exact hall W z hz p hp a ha

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood

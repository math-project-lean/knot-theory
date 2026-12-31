import KnotHolonomy.ProofExecution20261113.OriginalThreePhysicalPairTypesHaveTheirActualCountableNormalizedLimitsInput
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMatrixTransportReadsAllTheFramesAndEveryCommutator
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothOverlapTransportsEveryMatrixRowAndTheSameCoefficientSequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open scoped Matrix Matrix.Norms.Elementwise Classical
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalThreePhysicalPairTypesHaveTheirActualCountableNormalizedLimitsInput
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
open OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
open OriginalOneSmoothMatrixTransportReadsAllTheFramesAndEveryCommutator
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open KnotHolonomy.Dots.Development.SingularAnalysis

open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalOneSmoothOverlapTransportsEveryMatrixRowAndTheSameCoefficientSequence

private abbrev transportedMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] transportedMatrixOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalOverlapPullsBackEveryStrongGaugeRow

universe u

private theorem actual_sum (s : Fin 4 → ℝ) (v : Fin 4 → V) :
    matrixRead (∑ j, s j • v j) = ∑ j, s j • matrixRead (v j) := by
  obtain ⟨read, _, hread, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  rw [← hread, map_sum]
  simp_rw [map_smul, hread]

private theorem actual_read_continuous {f : Model 4 → V} {D : Set (Model 4)}
    (h : ContinuousOn f D) : ContinuousOn (fun z => matrixRead (f z)) D := by
  obtain ⟨read, _, hread, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hrd : (fun z => matrixRead (f z)) = read ∘ f := funext fun z => (hread _).symm
  rw [hrd]
  exact read.continuous.comp_continuousOn h

private theorem actual_read_smooth {f : Model 4 → V} {D : Set (Model 4)}
    (h : ContDiffOn ℝ ∞ f D) : ContDiffOn ℝ ∞ (fun z => matrixRead (f z)) D := by
  obtain ⟨read, _, hread, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hrd : (fun z => matrixRead (f z)) = read ∘ f := funext fun z => (hread _).symm
  rw [hrd]
  exact read.contDiff.comp_contDiffOn h

/-- There is no compact set to prescribe when one only wants unitary
frames on the given normalized lifts. -/
private theorem frames_of_a_normalized_chart :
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
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4),
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ z ∈ B₂, ∀ p : P, proj i (α z) = p.val →
        ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
      ∀ O : Set (Model 4), IsOpen O → O ⊆ B₂ →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
          ∃ p : P, proj i (α z) = p.val ∧
            ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs B₂ Frame
    hG x i R A L t α hrows ht hα hball
  obtain ⟨hpt, _, hae⟩ :=
    actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point
      S hG x i R A L t α ∅ hrows ht hα hball (by
        intro K _ hk
        have he : K = ∅ := Set.eq_empty_of_subset_empty (by simpa only [closure_empty] using hk)
        subst K
        simp)
  exact ⟨hpt, hae⟩

/-- The affine rows and the universal frame action use the same T.
The statement returns the three almost-everywhere identities used by the
matrix pullback, without imposing any pointwise condition on the axis. -/
private theorem one_actual_overlap_with_frames_and_rows :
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
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
      (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    let A₀ := fun (n : ℕ) (i : Fin 4) z => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α z)
    let B₀ := fun (n : ℕ) (i : Fin 4) z => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β z)
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ f g : ℕ → Fin 4 → Model 4 → V,
      (∀ n, (∀ k, ContinuousOn (f n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, f n k z = A₀ n k z) →
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, g n k z = B₀ n k z) →
    ∀ z₀ ∈ B₂, ∀ y₀ ∈ B₂, proj i (α z₀) = proj j (β y₀) →
      ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4)) (O : Set (Model 4))
        (W : Model 4 → Matrix2 →L[ℝ] Matrix2) (b : Fin 4 → Model 4 → Matrix2),
        let JF := fun (i j : Fin 4) z => (fderiv ℝ (fun w => F w) z (e i)).ofLp j
        let η := (volume : Measure (Model 4)).restrict O
        F z₀ = y₀ ∧ z₀ ∈ O ∧ IsOpen O ∧ O ⊆ B₂ ∧ O ⊆ F.source ∧ F '' O ⊆ B₂ ∧
        ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
        ContDiffOn ℝ ∞ W F.source ∧ (∀ k, ContDiffOn ℝ ∞ (b k) F.source) ∧
        (∀ n k, ContinuousOn (fun z => matrixRead (f n k z)) O) ∧
        (∀ n k, ContinuousOn (fun y => matrixRead (g n k y)) (F '' O)) ∧
        (∀ᵐ z ∂η, ∀ M N, W z (M*N) = W z M * W z N) ∧
        (∀ᵐ z ∂η, ∀ k M, fderiv ℝ W z (e k) M = W z M * b k z - b k z * W z M) ∧
        (∀ n, ∀ᵐ z ∂η, ∀ k,
          matrixRead (f n k z) = W z (∑ l, JF k l z • matrixRead (g n l (F z))) + b k z) ∧
        (∀ z ∈ O, proj i (α z) = proj j (β (F z))) ∧
        (∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∃ C : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame j (β (F z)) p C ∧
            ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D →
              ∀ M s, D.symm (op (W z M) (D s)) = C.symm (op M (C s))) ∧
        ∀ U : Set (Model 4), IsOpen U → U ⊆ B₂ →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
            ∃ p : P, proj i (α z) = p.val ∧
              ∃ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs B₂ Frame
    op Q e hG x i j R R' A B ha hb hor L L' t t' α β A₀ B₀ ht ht' hα hβ hball hball'
    f g hf hg z₀ hz₀ y₀ hy₀ he
  have hsB : B₂ ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hsQ : B₂ ⊆ Q :=
    (Metric.ball_subset_ball (show (1/8 : ℝ) ≤ 1/4 by norm_num)).trans Metric.ball_subset_closedBall
  have hsD : B₂ ⊆ ClosedBall := hsB.trans Metric.ball_subset_closedBall
  obtain ⟨_, hai⟩ := frames_of_a_normalized_chart S hG x i R A L t α ha ht hα hball
  obtain ⟨hpt, _⟩ := frames_of_a_normalized_chart S hG x j R' B L' t' β hb ht' hβ hball'
  have honto :=
    (the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
      S hG x j R' B hb L' t' β ht' hβ hball').1
  obtain ⟨labels, _, hgood, hpair, _⟩ :=
    every_three_way_physical_pair_has_a_countable_normalized_family_with_all_section_values_and_affine_rows
      S hG x i j R R' A B ha hb hor L L' t t' α β ht ht' hα hβ
        ((Set.image_mono hsD).trans hball) ((Set.image_mono hsD).trans hball')
  obtain ⟨u, hu, hzu, heq⟩ := hpair z₀ hz₀ y₀ hy₀ he
  let F := u.1.1
  let σ := u.1.2.1
  let r := u.1.2.2
  let O := Metric.ball u.2.1 (2 * u.2.2)
  obtain ⟨hcut, _, ho, _, hk, hclos, hmap, hphys⟩ := hgood u hu
  obtain ⟨hF, hi, hσ, hr, hobs, hrows⟩ := hcut
  have hos : O ⊆ F.source := fun _ hz => (hclos (subset_closure hz)).2
  have hob : O ⊆ B₂ := fun _ hz => (hclos (subset_closure hz)).1
  have hFO : F '' O ⊆ B₂ := (Set.image_mono subset_closure).trans hmap
  have hFo : closure O ⊆ F.source := fun _ hz => (hclos hz).2
  obtain ⟨_, hdσ, hAB⟩ := hrows O ho hclos hmap
  obtain ⟨W, hW, hread, hact, hder, _⟩ :=
    one_smooth_matrix_transport_reads_all_the_frames_and_every_commutator.{u,u}
      F.source σ F.open_source hσ
  let b := fun k z => matrixRead (r k z)
  let JF := fun (k l : Fin 4) z => (fderiv ℝ (fun w => F w) z (e k)).ofLp l
  have hreg : ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
      ∃ C : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame j (β (F z)) p C ∧
        ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D →
          (∀ M N, W z (M*N) = W z M * W z N) ∧
          ∀ M s, D.symm (op (W z M) (D s)) = C.symm (op M (C s)) := by
    intro z hz p hp
    have hz' := hos hz
    have hy : F z ∈ B₂ := hFO ⟨z,hz,rfl⟩
    have hpb : proj j (β (F z)) = p.val := (hphys z hz').symm.trans hp
    obtain ⟨C₀, hC⟩ := hpt (F z) hy p hpb
    have hoff : proj j (β (F z)) ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hpb]
      exact p.property
    have hsur := honto (β (F z)) (hball' ⟨F z, hsD hy, rfl⟩) hoff
    refine ⟨C₀, hC, ?_⟩
    intro D hD
    have hm := hact z hz' C₀ D (fun v => obs j v (β (F z))) (fun v => obs i v (α z))
      (fun γ : ASDAdjoint.Section E => ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p))
      hsur (hobs z hz') hC hD
    refine ⟨hm.2.1, ?_⟩
    intro M s
    rw [hm.2.2.2 M s, D.symm_apply_apply]
  refine ⟨F, O, W, b, heq, hk (interior_subset hzu), ho, hob, hos, hFO, hF, hi, hW,
    (fun k => actual_read_smooth (hr k)),
    (fun n k => actual_read_continuous (((hf n).1 k).mono (hob.trans hsQ))),
    (fun n k => actual_read_continuous (((hg n).1 k).mono (hFO.trans hsQ))),
    ?_, ?_, ?_, fun z hz => hphys z (hos hz), ?_, hai⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet, hai O ho hob] with z hz hu
    obtain ⟨p, hp, D, hD⟩ := hu
    obtain ⟨_, _, hmul⟩ := hreg z hz p hp
    exact (hmul D hD).1
  · filter_upwards [ae_restrict_mem ho.measurableSet, hdσ] with z hz hdz
    intro k
    apply hder z (hos hz) (e k) (b k z)
    intro v
    rw [hdz k v]
    exact the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.1 _ _
  · obtain ⟨_, _, _, hpull, _⟩ :=
      one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
        F O hF hi ho (hob.trans hsB) hFo
    intro n
    have hf' := ae_mono (Measure.restrict_mono (hob.trans hsQ) le_rfl) (hf n).2
    have hg' := hpull (fun y => ∀ k, g n k y = B₀ n k y)
      (ae_mono (Measure.restrict_mono (hmap.trans hsQ) le_rfl) (hg n).2)
    filter_upwards [hf', hg', hAB n] with z hzf hzg hraw
    intro k
    have hr₀ : A₀ n k z = σ z (∑ l, JF k l z • B₀ n l (F z)) + r k z := hraw k
    rw [hzf k, hr₀, the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1, ← hread,
      actual_sum (fun l => JF k l z) (fun l => B₀ n l (F z))]
    simp only [hzg, b, JF]
  · intro z hz p hp
    obtain ⟨C₀, hC, hrest⟩ := hreg z hz p hp
    exact ⟨C₀, hC, fun D hD => (hrest D hD).2⟩

theorem the_same_physical_overlap_pulls_back_every_strong_gauge_row :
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
    let τ := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (τ a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
      (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    let A₀ := fun (n : ℕ) (i : Fin 4) z => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α z)
    let B₀ := fun (n : ℕ) (i : Fin 4) z => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β z)
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ f g : ℕ → Fin 4 → Model 4 → V,
      (∀ n, (∀ k, ContinuousOn (f n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, f n k z = A₀ n k z) →
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, g n k z = B₀ n k z) →
    ∀ z₀ ∈ B₂, ∀ y₀ ∈ B₂, proj i (α z₀) = proj j (β y₀) →
    ∀ T : Set (Model 4), IsOpen T → y₀ ∈ T →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
      ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4)) (O : Set (Model 4))
        (W : Model 4 → Matrix2 →L[ℝ] Matrix2) (b : Fin 4 → Model 4 → Matrix2),
        let Z := fun n z => W z (Y n (F z))
        F z₀ = y₀ ∧ z₀ ∈ O ∧ IsOpen O ∧ O ⊆ B₂ ∩ F.source ∧ F '' O ⊆ T ∩ B₂ ∧
        (∀ z ∈ O, proj i (α z) = proj j (β (F z))) ∧
        (∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∃ C : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame j (β (F z)) p C ∧
            ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D →
              ∀ M s, D.symm (op (W z M) (D s)) = C.symm (op M (C s))) ∧
        (∀ U : Set (Model 4), IsOpen U → U ⊆ B₂ →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
            ∃ p : P, proj i (α z) = p.val ∧
              ∃ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D) ∧
        ∃ d : Fin 4 → ℕ → Model 4 → Matrix2,
          d = (fun (k : Fin 4) n z => W z (∑ l : Fin 4,
            (fderiv ℝ (fun v => F v) z (EuclideanSpace.single k (1 : ℝ))).ofLp l •
              c l n (F z)) + b k z) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ z ∈ O, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ O, ∀ k, fderiv ℝ (Z n) z (EuclideanSpace.single k (1 : ℝ)) +
            d k n z * Z n z = Z n z * matrixRead (f n k z)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ τ ctr proj obs B₂ Frame
    op Q e hG x i j R R' A B ha hb hor L L' t t' α β A₀ B₀ ht ht' hα hβ hball hball'
    f g hf hg z₀ hz₀ y₀ hy₀ he
    T hT hyT Y c hY hc hEq
  obtain ⟨F, O, W, b, hF₀, hzO, ho, hob, hos, hFo, hF, hi, hW, hb',
      hA, hB, hmul, hder, hrows, hproj, hframe, hae⟩ :=
    one_actual_overlap_with_frames_and_rows
      S hG x i j R R' A B ha hb hor L L' t t' α β ht ht' hα hβ hball hball'
        f g hf hg z₀ hz₀ y₀ hy₀ he
  let D := O ∩ F ⁻¹' T
  have hD : IsOpen D := (F.continuousOn.mono hos).isOpen_inter_preimage ho hT
  have hzD : z₀ ∈ D := ⟨hzO, show F z₀ ∈ T from hF₀.symm ▸ hyT⟩
  have hDO : D ⊆ O := inter_subset_left
  have hDT : F '' D ⊆ T := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hDs : D ⊆ F.source := hDO.trans hos
  have hDb : D ⊆ B₂ := hDO.trans hob
  have hDb' : D ⊆ Metric.ball (0 : Model 4) 1 :=
    hDb.trans (Metric.ball_subset_ball (by norm_num))
  have hIm : F '' D ⊆ F '' O := Set.image_mono hDO
  have hμ : (volume : Measure (Model 4)).restrict D ≤ volume.restrict O :=
    Measure.restrict_mono hDO le_rfl
  have hpull := one_smooth_overlap_transports_every_matrix_row_and_the_same_coefficient_sequence
    F hF hi W hW D hD hDs hDb' b hb' Y
    (fun l n y => matrixRead (g n l y)) (fun k n z => matrixRead (f n k z)) c
    (fun n k => (hA n k).mono hDO) (fun n l => (hB n l).mono hIm)
    (ae_mono hμ hmul) (ae_mono hμ hder) (fun n => ae_mono hμ (hrows n))
    (fun n y hy => hY n y (hDT hy)) (fun n y hy => hEq n y (hDT hy))
    (fun y hy => hc y (hDT hy))
  exact ⟨F, D, W, b, hF₀, hzD, hD, subset_inter hDb hDs, subset_inter hDT (hIm.trans hFo),
    (fun z hz => hproj z (hDO hz)), (fun z hz => hframe z (hDO hz)), hae, _, rfl, hpull⟩

private theorem checkedExpected :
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
    let τ := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (τ a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
      (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    let A₀ := fun (n : ℕ) (i : Fin 4) z => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α z)
    let B₀ := fun (n : ℕ) (i : Fin 4) z => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β z)
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ f g : ℕ → Fin 4 → Model 4 → V,
      (∀ n, (∀ k, ContinuousOn (f n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, f n k z = A₀ n k z) →
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, g n k z = B₀ n k z) →
    ∀ z₀ ∈ B₂, ∀ y₀ ∈ B₂, proj i (α z₀) = proj j (β y₀) →
    ∀ T : Set (Model 4), IsOpen T → y₀ ∈ T →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
      ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4)) (O : Set (Model 4))
        (W : Model 4 → Matrix2 →L[ℝ] Matrix2) (b : Fin 4 → Model 4 → Matrix2),
        let Z := fun n z => W z (Y n (F z))
        F z₀ = y₀ ∧ z₀ ∈ O ∧ IsOpen O ∧ O ⊆ B₂ ∩ F.source ∧ F '' O ⊆ T ∩ B₂ ∧
        (∀ z ∈ O, proj i (α z) = proj j (β (F z))) ∧
        (∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∃ C : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame j (β (F z)) p C ∧
            ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D →
              ∀ M s, D.symm (op (W z M) (D s)) = C.symm (op M (C s))) ∧
        (∀ U : Set (Model 4), IsOpen U → U ⊆ B₂ →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
            ∃ p : P, proj i (α z) = p.val ∧
              ∃ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D) ∧
        ∃ d : Fin 4 → ℕ → Model 4 → Matrix2,
          d = (fun (k : Fin 4) n z => W z (∑ l : Fin 4,
            (fderiv ℝ (fun v => F v) z (EuclideanSpace.single k (1 : ℝ))).ofLp l •
              c l n (F z)) + b k z) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ z ∈ O, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ O, ∀ k, fderiv ℝ (Z n) z (EuclideanSpace.single k (1 : ℝ)) +
            d k n z * Z n z = Z n z * matrixRead (f n k z)) := the_same_physical_overlap_pulls_back_every_strong_gauge_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalOverlapPullsBackEveryStrongGaugeRow

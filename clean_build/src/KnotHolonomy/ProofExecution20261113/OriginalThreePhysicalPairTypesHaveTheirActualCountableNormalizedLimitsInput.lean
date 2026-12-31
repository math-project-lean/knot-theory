import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedAffineChangesGiveEveryActualPairACountableBufferedFamily

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues OriginalNormalizedAffineChangesGiveEveryActualPairACountableBufferedFamily

namespace KnotHolonomy.ProofExecution20261113.OriginalThreePhysicalPairTypesHaveTheirActualCountableNormalizedLimitsInput

universe u

private theorem original_rows_define_valid_coordinates :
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
    let valid := fun j : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) j
    ∀ (x : ℕ → S.Configuration) (j : I) (R : ℝ) (B : ℕ → Fin 4 → E4 → V),
      SameOriginalChartRows S x j R B →
      Metric.closedBall (ctr j) R ⊆ valid j := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr valid x j R B hB
  cases j with
  | inl a =>
    obtain ⟨_, hchart, _⟩ := hB
    intro y hy
    exact (hchart hy).1
  | inr s =>
    obtain ⟨_, _, hsource, _⟩ := hB
    exact hsource

private theorem matched_normalized_points_admit_a_physical_change :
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i₀ j₀ : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      let Ω := Metric.ball (ctr i₀) R
      let Ω' := Metric.ball (ctr j₀) R'
      SameOriginalChartRows S x i₀ R A → SameOriginalChartRows S x j₀ R' B →
      (∀ a : P, i₀ = .inl a → ∃ b : P, j₀ = .inl b) →
    let p := proj i₀
    let a := obs i₀
    let b := obs j₀
    ∀ (α β : E4 ≃ₜ E4) (D : Set E4),
      α '' D ⊆ Ω → β '' D ⊆ Ω' →
      ∀ y ∈ D, ∀ z ∈ D, p (α y) = proj j₀ (β z) →
        ∃ (F : OpenPartialHomeomorph E4 E4)
          (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V),
          α y ∈ F.source ∧ F (α y) = β z ∧
          SamePhysicalOverlap p (proj j₀) a b Ω Ω' A B F τ r := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x i₀ j₀ R R' A B Ω Ω'
  intro hA hB horient p a b α β D hα hβ y hy z hz hmatch
  have hleft : α y ∈ Ω := hα ⟨y, hy, rfl⟩
  have hright : β z ∈ Ω' := hβ ⟨z, hz, rfl⟩
  exact the_three_original_chart_pairs_have_their_actual_physical_germ_and_transport_every_adjoint_section
    S hG x i₀ j₀ R R' A B hA hB horient (α y) hleft (β z) hright hmatch

theorem every_three_way_physical_pair_has_a_countable_normalized_family_with_all_section_values_and_affine_rows :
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i₀ j₀ : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      let Ω := Metric.ball (ctr i₀) R
      let Ω' := Metric.ball (ctr j₀) R'
      SameOriginalChartRows S x i₀ R A → SameOriginalChartRows S x j₀ R' B →
      (∀ a : P, i₀ = .inl a → ∃ b : P, j₀ = .inl b) →
    let p := proj i₀
    let a := obs i₀
    let b := obs j₀
    let c := ctr i₀
    let c' := ctr j₀
    ∀ (L L' : E4 ≃L[ℝ] E4) (t t' : ℝ) (α β : E4 ≃ₜ E4),
    let D : Set E4 := Metric.ball 0 (1 / 8 : ℝ)
    let e := S4StereographicMetric.basis
    let A₀ := fun (n : ℕ) (i : Fin 4) x => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α x)
    let B₀ := fun (n : ℕ) (i : Fin 4) x => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β x)
    0 < t → 0 < t' →
    (∀ x, α x = L (L.symm c + t • x)) → (∀ y, β y = L' (L'.symm c' + t' • y)) →
    α '' D ⊆ Ω → β '' D ⊆ Ω' →
    let Label := (OpenPartialHomeomorph E4 E4) × (E4 → V ≃ₗᵢ[ℝ] V) × (Fin 4 → E4 → V)
    let F := fun a : Label => a.1
    let good := fun l : Label =>
        let H := l.1
        let σ := l.2.1
        let R := l.2.2
        let T := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
        let P := fun (i j : Fin 4) z => (fderiv ℝ (fun y => H y) z (e i)).ofLp j
        ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
        ContDiffOn ℝ ∞ T H.source ∧ (∀ i, ContDiffOn ℝ ∞ (R i) H.source) ∧
        (∀ z ∈ H.source, ∀ v, a v (α z) = σ z (b v (β (H z)))) ∧
        ∀ O : Set E4, IsOpen O → closure O ⊆ D ∩ H.source → H '' closure O ⊆ D →
          let η := (volume : Measure E4).restrict O
          (∀ᵐ z ∂η, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
            ∀ v : V, matrixRead (σ z v) = M * matrixRead v * star M) ∧
          (∀ᵐ z ∂η, ∀ i v, (fderiv ℝ T z (e i)) v = bracket (σ z v) (R i z)) ∧
          ∀ n, ∀ᵐ z ∂η, ∀ i, A₀ n i z =
            σ z (∑ j, P i j z • B₀ n j (H z)) + R i z
    let O := fun i : Label × E4 × ℝ => Metric.ball i.2.1 (2 * i.2.2)
    let K := fun i : Label × E4 × ℝ => Metric.closedBall i.2.1 i.2.2
    ∃ E : Set (Label × E4 × ℝ), E.Countable ∧
      (∀ i ∈ E, good i.1 ∧ 0 < i.2.2 ∧ IsOpen (O i) ∧ IsCompact (K i) ∧ K i ⊆ O i ∧
        closure (O i) ⊆ D ∩ (F i.1).source ∧ F i.1 '' closure (O i) ⊆ D ∧
        ∀ z ∈ (F i.1).source, p (α z) = proj j₀ (β (F i.1 z))) ∧
      (∀ x ∈ D, ∀ y ∈ D, p (α x) = proj j₀ (β y) →
        ∃ i ∈ E, x ∈ interior (K i) ∧ F i.1 x = y) ∧
      ∀ Z : Set E4, IsCompact Z → Z ⊆ D → (∀ x ∈ Z, ∃ y ∈ D, p (α x) = proj j₀ (β y)) →
        ∃ J : Finset (Label × E4 × ℝ), (↑J : Set (Label × E4 × ℝ)) ⊆ E ∧
          ∀ x ∈ Z, ∃ i ∈ J, x ∈ interior (K i) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x i₀ j₀ R R' A B Ω Ω'
  intro hA hB horient p a b c c' L L' t t' α β D e A₀ B₀
  intro ht ht' hα hβ hαΩ hβΩ
  have hclosed : β '' D ⊆ Metric.closedBall c' R' :=
    hβΩ.trans Metric.ball_subset_closedBall
  have hvalid := hclosed.trans (original_rows_define_valid_coordinates S x j₀ R' B hB)
  have hpair := matched_normalized_points_admit_a_physical_change
    S hG x i₀ j₀ R R' A B hA hB horient α β D hαΩ hβΩ
  exact all_the_prescribed_lift_pairs_retain_countably_many_affine_frame_equations_on_the_actual_buffers
    S j₀ p a b Ω Ω' A B L L' c c' t t' α β ht ht' hα hβ hαΩ hβΩ hvalid hpair

end KnotHolonomy.ProofExecution20261113.OriginalThreePhysicalPairTypesHaveTheirActualCountableNormalizedLimitsInput

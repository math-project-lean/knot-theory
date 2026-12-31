import KnotHolonomy.ProofExecution20261113.OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndAxisTargetsKeepCountablyManyActualChangesAtAllLifts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale OriginalRegularAndAxisTargetsKeepCountablyManyActualChangesAtAllLifts
set_option maxRecDepth 17000
set_option maxHeartbeats 28000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedAffineChangesGiveEveryActualPairACountableBufferedFamily

universe u v

theorem all_the_prescribed_lift_pairs_retain_countably_many_affine_frame_equations_on_the_actual_buffers :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    ∀ {Γ : Type v} (j : I) (p : E4 → Completion.Ambient disk)
    (a b : Γ → E4 → V) (Ω Ω' : Set E4) (A B : ℕ → Fin 4 → E4 → V)
    (L L' : E4 ≃L[ℝ] E4) (c c' : E4) (t t' : ℝ) (α β : E4 ≃ₜ E4),
    let D : Set E4 := Metric.ball 0 (1 / 8 : ℝ)
    let e := S4StereographicMetric.basis
    let A₀ := fun (n : ℕ) (i : Fin 4) x => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α x)
    let B₀ := fun (n : ℕ) (i : Fin 4) x => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β x)
    0 < t → 0 < t' →
    (∀ x, α x = L (L.symm c + t • x)) → (∀ y, β y = L' (L'.symm c' + t' • y)) →
    α '' D ⊆ Ω → β '' D ⊆ Ω' →
    β '' D ⊆ valid j →
    (∀ x ∈ D, ∀ y ∈ D, p (α x) = proj j (β y) →
      ∃ (F : OpenPartialHomeomorph E4 E4) (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V),
        α x ∈ F.source ∧ F (α x) = β y ∧ SamePhysicalOverlap p (proj j) a b Ω Ω' A B F τ r) →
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
        ∀ z ∈ (F i.1).source, p (α z) = proj j (β (F i.1 z))) ∧
      (∀ x ∈ D, ∀ y ∈ D, p (α x) = proj j (β y) →
        ∃ i ∈ E, x ∈ interior (K i) ∧ F i.1 x = y) ∧
      ∀ Z : Set E4, IsCompact Z → Z ⊆ D → (∀ x ∈ Z, ∃ y ∈ D, p (α x) = proj j (β y)) →
        ∃ J : Finset (Label × E4 × ℝ), (↑J : Set (Label × E4 × ℝ)) ⊆ E ∧
          ∀ x ∈ Z, ∃ i ∈ J, x ∈ interior (K i) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C valid proj Γ j p a b Ω Ω' A B L L' c c' t t' α β
  intro D e A₀ B₀ ht ht' hα hβ hΩ hΩ' hvalid hpairs
  intro Label F good O K
  let p₀ : E4 → Completion.Ambient disk := p ∘ α
  let q₀ : E4 → Completion.Ambient disk := proj j ∘ β
  have hchanges :
      ∀ x ∈ D, ∀ y ∈ D, p₀ x = q₀ y →
        ∃ l : Label, good l ∧ x ∈ (F l).source ∧ F l x = y ∧
          ∀ z ∈ (F l).source, p₀ z = q₀ (F l z) := by
    intro x hx y hy hxy
    obtain ⟨f, τ, r, hsource, hmatch, hoverlap⟩ :=
      hpairs x hx y hy hxy
    obtain ⟨H, σ, R, hs, _, hf, _, hbase, hgood⟩ :=
      the_same_physical_pair_normalizes_with_its_full_observed_frame_and_all_affine_equalities_on_every_buffer
        p (proj j) a b Ω Ω' A B L L' c c' t t' α β
        ht ht' hα hβ hΩ hΩ' f τ r hoverlap
    have hxH : x ∈ H.source := by
      rw [hs]
      exact hsource
    have hyH : H x = y :=
      β.injective ((hf x).trans hmatch)
    let l : Label := (H, σ, R)
    have hl : good l := hgood
    exact ⟨l, hl, hxH, hyH, hbase⟩
  exact every_actual_regular_or_axis_target_keeps_the_full_countable_family_of_matching_lifts
    S j β p₀ F good hvalid hchanges

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedAffineChangesGiveEveryActualPairACountableBufferedFamily

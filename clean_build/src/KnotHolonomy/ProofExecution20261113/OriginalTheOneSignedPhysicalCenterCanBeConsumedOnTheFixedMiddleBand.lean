import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCenterSuppliesAllTheSignedQuaternionInputsForTheRightGauge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball ClosedBall MetricField)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open Set Filter Function MeasureTheory Manifold Bundle
open Module hiding Flat
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover)
open scoped Classical
set_option maxHeartbeats 1510000000
set_option linter.style.haveILetI false
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open OriginalOnePhysicalCenterSuppliesAllTheSignedQuaternionInputsForTheRightGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneSignedPhysicalCenterCanBeConsumedOnTheFixedMiddleBand

universe u

theorem the_one_signed_physical_center_can_be_consumed_on_the_fixed_middle_band :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (hG : S.GeometryConditions), 0 < ν →
    ∀ (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let m := ASDGeometry.openEndMap (d := disk) e
    let Ω := {q : Completion.Ambient disk | q ∈ Set.range m ∧
      5 / 2 < actualCompletedHeight disk q ∧ actualCompletedHeight disk q < 129 / 32}
    IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      let I₀ := P ⊕ Completion.Surface disk
      let charts := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
        (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I₀ => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let ord := fun i : I₀ => Sum.elim (fun _ => 1) (fun _ => ν) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let above := fun (i : I₀) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
      let mid := {q : P |
        (q.val ∈ Set.range m ∧ 1 < actualCompletedHeight disk q.val) ∧
        5 / 2 < actualCompletedHeight disk q.val ∧
        actualCompletedHeight disk q.val < 129 / 32}
      let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∀ s : ℕ → ℕ, StrictMono s →
      ∃ i : I₀, base i = p ∧
        ∃ (L : E4 ≃L[ℝ] E4) (t R : ℝ) (α : E4 ≃ₜ E4),
          (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
          0 < R ∧ Metric.closedBall (ctr i) R ⊆ valid i ∧
          0 < t ∧ (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ Metric.ball (ctr i) R ∧
          (∀ k z, α (integerDeck (ord i) k z) =
            ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ mid) ∧
          ∃ T : Set E4, IsOpen T ∧ 0 ∈ T ∧
            T ⊆ Metric.closedBall 0 (1 / 4) ∧ t < 1 ∧
          ∃ (sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
            (D₀ : ℕ → Fin 4 → Fin 4 → E4 → V),
            SameFullPhysicalInput S x F hG i R sgn g A D₀ ∧
            let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
            let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
            Glocal 0 = 1 ∧ ContDiffOn ℝ ∞ Glocal T ∧ (∀ z ∈ T, (Glocal z).PosDef) ∧
            SameOriginalChartRows S x i R A ∧
            ∃ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (F₀ : ℕ → Fin 4 → E4 → V),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) ∧
                (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) ∧
              let Aq := fun n j z => ψ (ASDAdjoint.modelMatrix (F₀ n j z))
              (∀ n j, ContinuousOn (Aq n j) T) ∧
              ∃ σ : ℕ → ℕ, StrictMono σ ∧ T ⊆ Ball ∧
              ∃ R₀ : ℝ, 0 < R₀ ∧
                Metric.closedBall (0 : E4) R₀ ⊆
                  {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
              ∃ ε : ℝ, |ε| = 1 ∧
              ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
                let A' := fun n => Aq ((s ∘ σ) n)
                (∀ j, StrongReadAt 3 0 (C j)) ∧
                (∀ n j, ContinuousOn (A' n j) T ∧ ContinuousOn (C j n) T ∧
                  ∀ z ∈ T, (C j n z).re = 0) ∧
                (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
                  ‖Y n z‖ = 1 ∧ ∀ j, fderiv ℝ (Y n) z (eᵢ j) +
                    C j n z * Y n z = Y n z * A' n j z) ∧
                ∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
                  let R := fun z i j =>
                    a i j z - a j i z + A' n i z * A' n j z - A' n j z * A' n i z
                  (∀ O : Set E4, IsOpen O → O ⊆ T →
                    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                      weakSixLocalDirection O (A' n j) (a i j) i) ∧
                  (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
                    R z (pairFirst p) (pairSecond p) +
                      ε • (∑ q : Fin 6, physicalHodgeCoefficient (Glocal z) p q •
                        R z (pairFirst q) (pairSecond q)) = 0) := by
  intro Knot disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J V
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro P μ₀ plus hG hν e ψ hψ m Ω hΩ Ω₀ x F f E₀ hE hsmall hx hf hmass hself hweighted
    I₀ charts χ triv ctr valid ord base above mid eᵢ p hp s hs
  obtain ⟨i, hi, haxis, R, sgn, g, A, D₀, L, t, α, _ρ, _vs, _Us, r, σ, W, _w,
      hinput, hrows, hR, hvalid, _, ht, ht₁, _, hα, _, hU, habove, _, _, hdeck,
      _, _, hr, hr8, _, _, _, hσ, _, _, F₀, u₀, hF₀, _, ε, hε,
      hball, hbox, hzero, _, hsmooth, _, hpos, ρ₀, φ, hρ₀, hφ, _, _, _, _, hread⟩ :=
    one_physical_center_supplies_all_the_signed_quaternion_inputs_for_the_right_gauge
      S hG hν Ω hΩ x F f E₀ hE hsmall hx hf hmass hself hweighted p hp s hs
  -- The range condition and the strict lower height are both needed on the complement.
  have hmid : ∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ mid := by
    intro z hz q hq
    have h : q.val ∈ Ω := habove z hz q hq
    exact ⟨⟨h.1, lt_trans (by norm_num : (1 : ℝ) < 5 / 2) h.2.1⟩, h.2⟩
  let T := Metric.ball (0 : E4) (r / 4)
  have hrad : 0 < r / 4 := div_pos hr (by norm_num)
  have hTQ : T ⊆ Metric.closedBall (0 : E4) (1 / 4) :=
    Set.Subset.trans (Metric.ball_subset_ball (by linarith : r / 4 ≤ 1 / 4))
      Metric.ball_subset_closedBall
  refine ⟨i, hi, L, t, R, α, haxis, hR, hvalid, ht, hα, hU, hdeck, hmid,
    T, Metric.isOpen_ball, Metric.mem_ball_self hrad, hTQ, ht₁, sgn, g, A, D₀, hinput, ?_⟩
  intro P₀ Glocal
  refine ⟨hzero, hsmooth, fun z hz => (hpos z hz).1, hrows, ρ₀, F₀, hρ₀,
    fun n => (hF₀ n).2, ?_⟩
  intro Aq
  -- Continuity at all indices is required before the moving test is specialized.
  have hAq : ∀ n j, ContinuousOn (Aq n j) T := by
    obtain ⟨M, _, hM, _⟩ :=
      OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
    intro n j
    have hc : ContinuousOn (fun z => ψ (M (F₀ n j z))) T :=
      ψ.continuous.comp_continuousOn
        (M.continuous.comp_continuousOn (((hF₀ n).1 j).mono hTQ))
    simpa only [hM] using hc
  have heq : φ = ψ := by
    apply ContinuousLinearMap.ext
    intro D
    exact (hφ D).trans (hψ D).symm
  subst φ
  let K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
  let Z := fun j n (z : E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
  let C := fun j n z => ψ (ASDAdjoint.modelMatrix (Z j n z))
  let Y := fun n z => ψ (u₀ n z : Matrix2)
  refine ⟨hAq, σ, hσ, hball, r / 4, hrad, hbox, ε, hε, C, Y, ?_⟩
  intro A'
  obtain ⟨hstrong, _, hcont, hgauge, hasd⟩ := hread
  refine ⟨hstrong, ?_, ?_, hasd⟩
  · intro n j
    obtain ⟨ha, hc, him⟩ := hcont n j
    exact ⟨ha, hc, fun z hz => (him z hz).2⟩
  · intro n
    refine ⟨(hgauge n).1, ?_⟩
    intro z hz
    obtain ⟨hnorm, _, hd⟩ := (hgauge n).2 z hz
    exact ⟨hnorm, fun j => (hd j).1⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (hG : S.GeometryConditions), 0 < ν →
    ∀ (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let m := ASDGeometry.openEndMap (d := disk) e
    let Ω := {q : Completion.Ambient disk | q ∈ Set.range m ∧
      5 / 2 < actualCompletedHeight disk q ∧ actualCompletedHeight disk q < 129 / 32}
    IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      let I₀ := P ⊕ Completion.Surface disk
      let charts := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
        (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I₀ => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let ord := fun i : I₀ => Sum.elim (fun _ => 1) (fun _ => ν) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let above := fun (i : I₀) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
      let mid := {q : P |
        (q.val ∈ Set.range m ∧ 1 < actualCompletedHeight disk q.val) ∧
        5 / 2 < actualCompletedHeight disk q.val ∧
        actualCompletedHeight disk q.val < 129 / 32}
      let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∀ s : ℕ → ℕ, StrictMono s →
      ∃ i : I₀, base i = p ∧
        ∃ (L : E4 ≃L[ℝ] E4) (t R : ℝ) (α : E4 ≃ₜ E4),
          (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
          0 < R ∧ Metric.closedBall (ctr i) R ⊆ valid i ∧
          0 < t ∧ (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ Metric.ball (ctr i) R ∧
          (∀ k z, α (integerDeck (ord i) k z) =
            ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ mid) ∧
          ∃ T : Set E4, IsOpen T ∧ 0 ∈ T ∧
            T ⊆ Metric.closedBall 0 (1 / 4) ∧ t < 1 ∧
          ∃ (sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
            (D₀ : ℕ → Fin 4 → Fin 4 → E4 → V),
            SameFullPhysicalInput S x F hG i R sgn g A D₀ ∧
            let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
            let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
            Glocal 0 = 1 ∧ ContDiffOn ℝ ∞ Glocal T ∧ (∀ z ∈ T, (Glocal z).PosDef) ∧
            SameOriginalChartRows S x i R A ∧
            ∃ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (F₀ : ℕ → Fin 4 → E4 → V),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) ∧
                (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) ∧
              let Aq := fun n j z => ψ (ASDAdjoint.modelMatrix (F₀ n j z))
              (∀ n j, ContinuousOn (Aq n j) T) ∧
              ∃ σ : ℕ → ℕ, StrictMono σ ∧ T ⊆ Ball ∧
              ∃ R₀ : ℝ, 0 < R₀ ∧
                Metric.closedBall (0 : E4) R₀ ⊆
                  {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
              ∃ ε : ℝ, |ε| = 1 ∧
              ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
                let A' := fun n => Aq ((s ∘ σ) n)
                (∀ j, StrongReadAt 3 0 (C j)) ∧
                (∀ n j, ContinuousOn (A' n j) T ∧ ContinuousOn (C j n) T ∧
                  ∀ z ∈ T, (C j n z).re = 0) ∧
                (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
                  ‖Y n z‖ = 1 ∧ ∀ j, fderiv ℝ (Y n) z (eᵢ j) +
                    C j n z * Y n z = Y n z * A' n j z) ∧
                ∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
                  let R := fun z i j =>
                    a i j z - a j i z + A' n i z * A' n j z - A' n j z * A' n i z
                  (∀ O : Set E4, IsOpen O → O ⊆ T →
                    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                      weakSixLocalDirection O (A' n j) (a i j) i) ∧
                  (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
                    R z (pairFirst p) (pairSecond p) +
                      ε • (∑ q : Fin 6, physicalHodgeCoefficient (Glocal z) p q •
                        R z (pairFirst q) (pairSecond q)) = 0) := the_one_signed_physical_center_can_be_consumed_on_the_fixed_middle_band.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneSignedPhysicalCenterCanBeConsumedOnTheFixedMiddleBand

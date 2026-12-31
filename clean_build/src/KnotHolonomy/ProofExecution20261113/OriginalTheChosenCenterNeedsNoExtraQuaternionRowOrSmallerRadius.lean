import KnotHolonomy.ProofExecution20261113.OriginalTheSingleChosenCenterControlsTheWholeInnerMetricAndAllItsRows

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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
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
open scoped Classical BoundedContinuousFunction
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets Flat)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
set_option maxHeartbeats 1510000000
set_option linter.style.haveILetI false
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet weakJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open KnotHolonomy.ProofExecution20261113.OriginalTheSingleChosenCenterControlsTheWholeInnerMetricAndAllItsRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenCenterNeedsNoExtraQuaternionRowOrSmallerRadius

universe u

private def modelRead : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 where
  toFun := ASDAdjoint.modelMatrix
  map_add' x y := by
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]
  map_smul' s x := by
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]

theorem the_chosen_center_needs_no_extra_quaternion_row_or_smaller_radius :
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
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      let b₀ := stdOrthonormalBasis ℝ V
      let hdim : Module.finrank ℝ V = 3 := by
        change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
        rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
        rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
        simp [Module.finrank_prod, Complex.finrank_real_complex]
      let b := b₀.reindex (finCongr hdim)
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
      let _ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let inside := fun (i : I₀) (r : ℝ) => Sum.elim
        (fun a : P => MapsTo (χ a).symm (Metric.closedBall (χ a a) r) Ω₀)
        (fun s : Completion.Surface disk =>
          let ψ := (charts s).chart.chart
          let c := ψ.symm (Completion.surfaceMap disk s)
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ r = ρ / 2 ∧
            Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (charts s).chart ∧
            {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) i
      let above := fun (i : I₀) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
      let e₄ := S4StereographicMetric.basis
      let _K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let _O := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let Q₀ := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
      let _U₀ := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
        (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∃ i : I₀, base i = p ∧
        (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
        ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → V) (L : E4 ≃L[ℝ] E4) (t : ℝ)
          (α : E4 ≃ₜ E4),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)
          SameFullPhysicalInput S x F hG i R sgn g A D₀ ∧
          SameOriginalChartRows S x i R A ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∃ ε : ℝ, |ε| = 1 ∧
            ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
              (∀ j, weakJet (J n j)) ∧
              (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] A₀ n j) ∧
              ∀ᵐ z ∂μ,
                let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                  (fun i j => (J n j).2 i z))
                ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                  physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
          H 0 = 1 ∧ ContDiffOn ℝ ∞ H Q₀ ∧
          (∀ z ∈ Q₀, (H z).PosDef) ∧
          ∃ F₀ : ℕ → Fin 4 → E4 → V,
            (∀ n j, ContinuousOn (F₀ n j) Q₀) ∧
            (∀ n, ∀ᵐ z ∂volume.restrict Q₀, ∀ j, F₀ n j z = A₀ n j z) ∧
            ∀ (Wout : Type) [NormedAddCommGroup Wout] [NormedSpace ℝ Wout],
            ∀ (φ : Matrix2 →L[ℝ] Wout) (O : Set E4), O ⊆ Q₀ →
              ContDiffOn ℝ ∞ H O ∧ (∀ z ∈ O, (H z).PosDef) ∧
              ∀ n j, ContinuousOn (fun z => φ (ASDAdjoint.modelMatrix (F₀ n j z))) O := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro P μ₀ plus hG hν Ω hΩ Ω₀ x F f E₀ hE hsmall hx hf hmass hself hweighted
    b₀ hdim b I₀ charts χ T ctr valid ord ell base inside above
    e₄ K₀ O Q₀ U₀ encode p hp
  obtain ⟨i, hi, haxis, R, sgn, g, A, D₀, L, t, α, hpatch⟩ :=
    the_single_chosen_center_controls_the_whole_inner_metric_and_all_its_rows
      S hG hν Ω hΩ x F f E₀ hE hsmall hx hf hmass hself hweighted p hp
  refine ⟨i, hi, haxis, R, sgn, g, A, D₀, L, t, α, ?_⟩
  intro K U P₄ H A₀
  obtain ⟨hinput, hrows, hR, hvalid, hin, ht₀, ht₁, hctr, hα, hvalid', hU, habove,
    hdeck, hsigned, hzero, hH, hpH, F₀, hc, hae⟩ := hpatch
  refine ⟨hinput, hrows, hR, hvalid, hin, ht₀, ht₁, hctr, hα, hvalid', hU, habove,
    hdeck, hsigned, hzero, hH, hpH, F₀, hc, hae, ?_⟩
  intro Wout _ _ φ D hD
  refine ⟨hH.mono hD, fun z hz => hpH z (hD hz), ?_⟩
  intro n j
  have hread : Continuous ASDAdjoint.modelMatrix := modelRead.continuous_of_finiteDimensional
  exact (φ.continuous.comp hread).comp_continuousOn ((hc n j).mono hD)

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
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      let b₀ := stdOrthonormalBasis ℝ V
      let hdim : Module.finrank ℝ V = 3 := by
        change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
        rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
        rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
        simp [Module.finrank_prod, Complex.finrank_real_complex]
      let b := b₀.reindex (finCongr hdim)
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
      let _ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let inside := fun (i : I₀) (r : ℝ) => Sum.elim
        (fun a : P => MapsTo (χ a).symm (Metric.closedBall (χ a a) r) Ω₀)
        (fun s : Completion.Surface disk =>
          let ψ := (charts s).chart.chart
          let c := ψ.symm (Completion.surfaceMap disk s)
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ r = ρ / 2 ∧
            Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (charts s).chart ∧
            {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) i
      let above := fun (i : I₀) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
      let e₄ := S4StereographicMetric.basis
      let _K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let _O := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let Q₀ := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
      let _U₀ := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
        (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∃ i : I₀, base i = p ∧
        (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
        ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → V) (L : E4 ≃L[ℝ] E4) (t : ℝ)
          (α : E4 ≃ₜ E4),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)
          SameFullPhysicalInput S x F hG i R sgn g A D₀ ∧
          SameOriginalChartRows S x i R A ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∃ ε : ℝ, |ε| = 1 ∧
            ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
              (∀ j, weakJet (J n j)) ∧
              (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] A₀ n j) ∧
              ∀ᵐ z ∂μ,
                let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                  (fun i j => (J n j).2 i z))
                ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                  physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
          H 0 = 1 ∧ ContDiffOn ℝ ∞ H Q₀ ∧
          (∀ z ∈ Q₀, (H z).PosDef) ∧
          ∃ F₀ : ℕ → Fin 4 → E4 → V,
            (∀ n j, ContinuousOn (F₀ n j) Q₀) ∧
            (∀ n, ∀ᵐ z ∂volume.restrict Q₀, ∀ j, F₀ n j z = A₀ n j z) ∧
            ∀ (Wout : Type) [NormedAddCommGroup Wout] [NormedSpace ℝ Wout],
            ∀ (φ : Matrix2 →L[ℝ] Wout) (O : Set E4), O ⊆ Q₀ →
              ContDiffOn ℝ ∞ H O ∧ (∀ z ∈ O, (H z).PosDef) ∧
              ∀ n j, ContinuousOn (fun z => φ (ASDAdjoint.modelMatrix (F₀ n j z))) O := the_chosen_center_needs_no_extra_quaternion_row_or_smaller_radius.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenCenterNeedsNoExtraQuaternionRowOrSmallerRadius
